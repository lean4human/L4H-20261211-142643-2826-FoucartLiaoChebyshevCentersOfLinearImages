import Target

private lemma euclidean_norm_sq_two (v : EuclideanSpace ℝ (Fin 2)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 + (v 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

private lemma euclidean_norm_sq_one (v : EuclideanSpace ℝ (Fin 1)) :
    ‖v‖ ^ 2 = (v 0) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp

private noncomputable def mk2 (a b : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  (EuclideanSpace.equiv (Fin 2) ℝ).symm ![a, b]

private noncomputable def mk1 (a : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm ![a]

private lemma mk2_apply_0 (a b : ℝ) : mk2 a b 0 = a := rfl
private lemma mk2_apply_1 (a b : ℝ) : mk2 a b 1 = b := rfl
private lemma mk1_apply_0 (a : ℝ) : mk1 a 0 = a := rfl

private noncomputable def id2 : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.id

private noncomputable def lamMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun v := mk1 (2 * v 0)
  map_add' u v := by
    ext i
    fin_cases i
    simp [mk1_apply_0]
    ring
  map_smul' r v := by
    ext i
    fin_cases i
    simp [mk1_apply_0]
    ring

private noncomputable def qMap : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 1) where
  toFun v := mk1 (v 0 + v 1)
  map_add' u v := by
    ext i
    fin_cases i
    simp [mk1_apply_0]
    ring
  map_smul' r v := by
    ext i
    fin_cases i
    simp [mk1_apply_0]
    ring

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  have hspec := h 2 1 1 id2 lamMap qMap (mk1 1) 1
  have hneq : ∀ heq : (2 : ℕ) = 1,
      qMap ≠ cast (congrArg (fun j : ℕ => EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin j)) heq)
        (LinearMap.id : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := by
    intro heq
    omega
  have hker : ∀ u : EuclideanSpace ℝ (Fin 2), id2 u = 0 → lamMap u = 0 → u = 0 := by
    intro u hu _
    exact hu
  have hnonempty : ({f : EuclideanSpace ℝ (Fin 2) | ‖id2 f‖ ≤ (1 : ℝ) ∧ ‖mk1 1 - lamMap f‖ ≤ 1}).Nonempty := by
    refine ⟨mk2 (1 / 2) 0, ?_, ?_⟩
    · have hsq : ‖mk2 (1 / 2) 0‖ ^ 2 ≤ 1 ^ 2 := by
        rw [euclidean_norm_sq_two]
        simp [mk2_apply_0, mk2_apply_1]
        norm_num
      change ‖mk2 (1 / 2) 0‖ ≤ 1
      nlinarith [norm_nonneg (mk2 (1 / 2) 0)]
    · have hzero : mk1 1 - lamMap (mk2 (1 / 2) 0) = 0 := by
        ext i
        fin_cases i
        simp [lamMap, mk2_apply_0]
      rw [hzero, norm_zero]
      norm_num
  have hfeas : (0 : ℝ) ≤ 3 / 2 ∧ (0 : ℝ) ≤ 3 / 8 ∧
      (∀ v : EuclideanSpace ℝ (Fin 2),
        ‖qMap v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖id2 v‖ ^ 2 + (3 / 8 : ℝ) * ‖lamMap v‖ ^ 2) ∧
      (∀ (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
        0 ≤ (3 / 2 : ℝ) * ‖id2 v‖ ^ 2 + (3 / 8 : ℝ) * ‖lamMap v + s • mk1 1‖ ^ 2 +
          ((3 / 16 : ℝ) - (3 / 8 : ℝ) * ‖mk1 1‖ ^ 2) * s ^ 2) := by
    refine ⟨by norm_num, by norm_num, ?_, ?_⟩
    · intro v
      change ‖qMap v‖ ^ 2 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 + (3 / 8 : ℝ) * ‖lamMap v‖ ^ 2
      rw [euclidean_norm_sq_one, euclidean_norm_sq_two, euclidean_norm_sq_one]
      simp [qMap, lamMap, mk1_apply_0]
      nlinarith [sq_nonneg (2 * v 0 - v 1)]
    · intro v s
      change 0 ≤ (3 / 2 : ℝ) * ‖v‖ ^ 2 + (3 / 8 : ℝ) * ‖lamMap v + s • mk1 1‖ ^ 2 +
        ((3 / 16 : ℝ) - (3 / 8 : ℝ) * ‖mk1 1‖ ^ 2) * s ^ 2
      rw [euclidean_norm_sq_two, euclidean_norm_sq_one, euclidean_norm_sq_one]
      simp [lamMap, mk1_apply_0]
      nlinarith [sq_nonneg (4 * v 0 + s), sq_nonneg (v 1)]
  have hopt : ∀ c0 d0 t0 : ℝ,
      ((0 : ℝ) ≤ c0 ∧ (0 : ℝ) ≤ d0 ∧
        (∀ v : EuclideanSpace ℝ (Fin 2),
          ‖qMap v‖ ^ 2 ≤ c0 * ‖id2 v‖ ^ 2 + d0 * ‖lamMap v‖ ^ 2) ∧
        (∀ (v : EuclideanSpace ℝ (Fin 2)) (s : ℝ),
          0 ≤ c0 * ‖id2 v‖ ^ 2 + d0 * ‖lamMap v + s • mk1 1‖ ^ 2 +
            (t0 - d0 * ‖mk1 1‖ ^ 2) * s ^ 2)) →
      (3 / 2 : ℝ) * 1 ^ 2 + (3 / 8 : ℝ) * (1 ^ 2 - ‖mk1 1‖ ^ 2) + (3 / 16 : ℝ) ≤
        c0 * 1 ^ 2 + d0 * (1 ^ 2 - ‖mk1 1‖ ^ 2) + t0 := by
    intro c0 d0 t0 ⟨_, _, h1, h2⟩
    have hnorm1 : ‖mk1 1‖ ^ 2 = 1 := by
      rw [euclidean_norm_sq_one]
      simp [mk1_apply_0]
    have h1_test := h1 (mk2 1 2)
    change ‖qMap (mk2 1 2)‖ ^ 2 ≤ c0 * ‖mk2 1 2‖ ^ 2 + d0 * ‖lamMap (mk2 1 2)‖ ^ 2 at h1_test
    rw [euclidean_norm_sq_one, euclidean_norm_sq_two, euclidean_norm_sq_one] at h1_test
    simp [qMap, lamMap, mk1_apply_0, mk2_apply_0, mk2_apply_1] at h1_test
    have h2_test := h2 (mk2 (-1 / 4) 0) 1
    change 0 ≤ c0 * ‖mk2 (-1 / 4) 0‖ ^ 2 + d0 * ‖lamMap (mk2 (-1 / 4) 0) + (1 : ℝ) • mk1 1‖ ^ 2 +
      (t0 - d0 * ‖mk1 1‖ ^ 2) * (1 : ℝ) ^ 2 at h2_test
    rw [euclidean_norm_sq_two, euclidean_norm_sq_one, euclidean_norm_sq_one] at h2_test
    simp [lamMap, mk1_apply_0, mk2_apply_0, mk2_apply_1] at h2_test
    rw [hnorm1]
    linarith
  have hmin : ∀ f : EuclideanSpace ℝ (Fin 2),
      (3 / 2 : ℝ) * ‖id2 (mk2 (1 / 4) 0)‖ ^ 2 + (3 / 8 : ℝ) * ‖mk1 1 - lamMap (mk2 (1 / 4) 0)‖ ^ 2 ≤
        (3 / 2 : ℝ) * ‖id2 f‖ ^ 2 + (3 / 8 : ℝ) * ‖mk1 1 - lamMap f‖ ^ 2 := by
    intro f
    change (3 / 2 : ℝ) * ‖mk2 (1 / 4) 0‖ ^ 2 + (3 / 8 : ℝ) * ‖mk1 1 - lamMap (mk2 (1 / 4) 0)‖ ^ 2 ≤
      (3 / 2 : ℝ) * ‖f‖ ^ 2 + (3 / 8 : ℝ) * ‖mk1 1 - lamMap f‖ ^ 2
    rw [euclidean_norm_sq_two, euclidean_norm_sq_one, euclidean_norm_sq_two, euclidean_norm_sq_one]
    simp [lamMap, mk1_apply_0, mk2_apply_0, mk2_apply_1]
    nlinarith [sq_nonneg (4 * f 0 - 1), sq_nonneg (f 1)]
  have hcover : ∀ f ∈ ({f : EuclideanSpace ℝ (Fin 2) | ‖id2 f‖ ≤ (1 : ℝ) ∧ ‖mk1 1 - lamMap f‖ ≤ 1}),
      ‖qMap f - mk1 (21 / 100)‖ ≤ (121 / 100 : ℝ) := by
    intro f ⟨hf1, hf2⟩
    have hf1' : ‖f‖ ≤ 1 := hf1
    have hf1sq : (f 0) ^ 2 + (f 1) ^ 2 ≤ 1 := by
      have hsq : ‖f‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg f]
      rw [euclidean_norm_sq_two] at hsq
      linarith
    have hf2sq : (1 - 2 * f 0) ^ 2 ≤ 1 := by
      have hsq : ‖mk1 1 - lamMap f‖ ^ 2 ≤ 1 ^ 2 := by nlinarith [norm_nonneg (mk1 1 - lamMap f)]
      rw [euclidean_norm_sq_one] at hsq
      simp [lamMap, mk1_apply_0] at hsq
      nlinarith [sq_abs (1 - 2 * f 0), abs_nonneg (1 - 2 * f 0)]
    have hqsq : ‖qMap f - mk1 (21 / 100)‖ ^ 2 ≤ (121 / 100 : ℝ) ^ 2 := by
      rw [euclidean_norm_sq_one]
      simp [qMap, mk1_apply_0]
      have hx0 : 0 ≤ f 0 := by nlinarith
      have hx1 : -1 ≤ f 1 := by nlinarith [sq_nonneg (f 0)]
      have hsum_lo : -1 ≤ f 0 + f 1 := by linarith
      have hsum_hi : f 0 + f 1 ≤ 142 / 100 := by
        nlinarith [sq_nonneg (f 0 - f 1)]
      nlinarith
    nlinarith [norm_nonneg (qMap f - mk1 (21 / 100))]
  have hbad_mem : mk2 0 (-1) ∈ ({f : EuclideanSpace ℝ (Fin 2) | ‖id2 f‖ ≤ (1 : ℝ) ∧ ‖mk1 1 - lamMap f‖ ≤ 1}) := by
    refine ⟨?_, ?_⟩
    · have hsq : ‖mk2 0 (-1)‖ ^ 2 ≤ 1 ^ 2 := by
        rw [euclidean_norm_sq_two]
        simp [mk2_apply_0, mk2_apply_1]
      change ‖mk2 0 (-1)‖ ≤ 1
      nlinarith [norm_nonneg (mk2 0 (-1))]
    · have hsq : ‖mk1 1 - lamMap (mk2 0 (-1))‖ ^ 2 ≤ 1 ^ 2 := by
        rw [euclidean_norm_sq_one]
        simp [lamMap, mk1_apply_0, mk2_apply_0]
      nlinarith [norm_nonneg (mk1 1 - lamMap (mk2 0 (-1)))]
  have hcontra := hspec hneq (by norm_num) hker hnonempty (3 / 2) (3 / 8) (3 / 16)
    hfeas hopt (mk2 (1 / 4) 0) hmin (mk1 (21 / 100)) (121 / 100) hcover (mk2 0 (-1)) hbad_mem
  have hsq_contra : ‖qMap (mk2 0 (-1)) - qMap (mk2 (1 / 4) 0)‖ ^ 2 ≤ (121 / 100 : ℝ) ^ 2 := by
    nlinarith [norm_nonneg (qMap (mk2 0 (-1)) - qMap (mk2 (1 / 4) 0))]
  rw [euclidean_norm_sq_one] at hsq_contra
  simp [qMap, mk1_apply_0, mk2_apply_0, mk2_apply_1] at hsq_contra
  norm_num at hsq_contra
