-- Prove2me | solution 1 for GlobalTheory.TwV.SeamPer.map_mem_of_span
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T05:43:47.070262+00:00
-- url     : https://prove2.me/submissions/bc842cb5-1e3a-4552-bf60-92bae8263950

import Mathlib
set_option maxHeartbeats 400000

open NumberField IsDedekindDomain
noncomputable section
variable {E E' : Type} [Field E] [Field E'] (e : E ≃+* E') {a b : ℕ}

theorem solution {S : Set E} {A' : Submodule (𝓞 E') E'} (h : ∀ r ∈ S, e r ∈ A') :
    ∀ r ∈ Submodule.span (𝓞 E) S, e r ∈ A' := by
  intro r hr
  induction hr using Submodule.span_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | add x y _ _ hx hy => simpa using A'.add_mem hx hy
  | smul a x _ hx =>
    have hint : IsIntegral ℤ (e (a : E)) := by
      have := (a.2 : IsIntegral ℤ (a : E))
      exact this.map (e : E →+* E').toIntAlgHom
    have hmem : e (a : E) ∈ integralClosure ℤ E' := hint
    have : e (a • x) = (⟨e (a : E), hmem⟩ : 𝓞 E') • e x := by
      show e ((a : E) * x) = e (a : E) * e x
      exact map_mul e _ _
    rw [this]
    exact A'.smul_mem _ hx

