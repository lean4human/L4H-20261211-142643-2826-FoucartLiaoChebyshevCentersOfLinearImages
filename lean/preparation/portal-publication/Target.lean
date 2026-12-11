import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (n m k : ℕ),
    let H := EuclideanSpace ℝ (Fin n)
    let Y := EuclideanSpace ℝ (Fin m)
    let Z := EuclideanSpace ℝ (Fin k)
    ∀ (P : H →ₗ[ℝ] H) (Λ : H →ₗ[ℝ] Y) (Q : H →ₗ[ℝ] Z)
      (y : Y) (ε : ℝ),
      (∀ h : n = k,
        Q ≠ cast (congrArg (fun j : ℕ => H →ₗ[ℝ] EuclideanSpace ℝ (Fin j)) h)
          (LinearMap.id : H →ₗ[ℝ] H)) →
      0 < ε →
      (∀ u : H, P u = 0 → Λ u = 0 → u = 0) →
      let C : Set H := {f | ‖P f‖ ≤ ε ∧ ‖y - Λ f‖ ≤ ε}
      C.Nonempty →
      let sdpFeasible : ℝ → ℝ → ℝ → Prop := fun c d t =>
        0 ≤ c ∧ 0 ≤ d ∧
          (∀ h : H, ‖Q h‖ ^ 2 ≤ c * ‖P h‖ ^ 2 + d * ‖Λ h‖ ^ 2) ∧
          (∀ (h : H) (s : ℝ),
            0 ≤ c * ‖P h‖ ^ 2 + d * ‖Λ h + s • y‖ ^ 2 +
              (t - d * ‖y‖ ^ 2) * s ^ 2)
      let sdpObjective : ℝ → ℝ → ℝ → ℝ := fun c d t =>
        c * ε ^ 2 + d * (ε ^ 2 - ‖y‖ ^ 2) + t
      ∀ (c d t : ℝ),
        sdpFeasible c d t →
        (∀ c₀ d₀ t₀, sdpFeasible c₀ d₀ t₀ →
          sdpObjective c d t ≤ sdpObjective c₀ d₀ t₀) →
        ∀ f₀ : H,
          (∀ f : H, c * ‖P f₀‖ ^ 2 + d * ‖y - Λ f₀‖ ^ 2 ≤
            c * ‖P f‖ ^ 2 + d * ‖y - Λ f‖ ^ 2) →
          ∀ (z : Z) (r : ℝ),
            (∀ f ∈ C, ‖Q f - z‖ ≤ r) →
            ∀ f ∈ C, ‖Q f - Q f₀‖ ≤ r
