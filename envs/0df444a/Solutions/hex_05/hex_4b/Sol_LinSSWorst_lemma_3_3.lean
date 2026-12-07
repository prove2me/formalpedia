-- Prove2me | solution 1 for LinSSWorst.lemma_3_3
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T16:26:40.964147+00:00
-- url     : https://prove2.me/submissions/c517f7c9-957d-4a07-93fa-ea1521b35cc9

import Mathlib

open Matrix

theorem uniform_bind_add {F : Type*} [Field F] [Fintype F] {β : Type*}
    (g : F → PMF β) (s : F) :
    (PMF.uniformOfFintype F).bind (fun ω => g (s + ω)) = (PMF.uniformOfFintype F).bind g := by
  ext x
  simp only [PMF.bind_apply, PMF.uniformOfFintype_apply]
  exact (Equiv.addLeft s).tsum_eq (fun ω => (Fintype.card F : ENNReal)⁻¹ * g ω x)

theorem solution {F : Type*} [Field F] [Fintype F] {r₁ r₂ m₀ m₁ : ℕ}
    (μ : PMF ((Fin r₁ → F) × (Fin r₂ → F)))
    (N : Matrix (Fin m₀) (Fin r₁) F) (M : Matrix (Fin m₁) (Fin r₂) F) (a : Fin m₁ → F)
    (View : F → PMF ((Fin m₀ → F) × (Fin m₁ → F)))
    (hView : ∀ s : F, View s =
      ((PMF.uniformOfFintype F).bind fun ω => μ.map fun ρ => (ω, ρ)).map
        (fun t => (N *ᵥ t.2.1, (s + t.1) • a + M *ᵥ t.2.2))) :
    ∀ s₀ s₁ : F, View s₀ = View s₁ := by
  let g : F → PMF ((Fin m₀ → F) × (Fin m₁ → F)) := fun c =>
    μ.map fun ρ => (N *ᵥ ρ.1, c • a + M *ᵥ ρ.2)
  have key : ∀ s, View s = (PMF.uniformOfFintype F).bind g := by
    intro s
    rw [hView s, PMF.map_bind, ← uniform_bind_add g s]
    congr 1
    funext ω
    simp only [g, PMF.map_comp]
    rfl
  intro s₀ s₁
  rw [key s₀, key s₁]
