-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.conj_cond
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:13:59.529142+00:00
-- url     : https://prove2.me/submissions/bc991048-ec73-4c4a-8f84-5bf2922dc437

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.DCRelEquiv.UnitaryGroupMassFormula
theorem _root_.solution (g x : S.V ≃ₗ[E] S.V) (A₁ B₁ A₂ B₂ : Submodule E S.V)
    (hA : ∀ v, v ∈ A₂ ↔ g.symm v ∈ A₁) (hB : ∀ v, v ∈ B₂ ↔ g.symm v ∈ B₁) :
    (∀ v ∈ A₂, x v - v ∈ B₂) ↔ (∀ w ∈ A₁, (g⁻¹ * x * g) w - w ∈ B₁) := by
  constructor
  · intro h w hw
    have hgw : g w ∈ A₂ := by rw [hA, LinearEquiv.symm_apply_apply]; exact hw
    have h1 := h _ hgw
    rw [hB] at h1
    have e : (g⁻¹ * x * g) w - w = g.symm (x (g w) - g w) := by
      show g.symm (x (g w)) - w = g.symm (x (g w) - g w)
      rw [map_sub, LinearEquiv.symm_apply_apply]
    rw [e]
    exact h1
  · intro h v hv
    have h1 := h _ ((hA v).mp hv)
    rw [hB]
    have e : (g⁻¹ * x * g) (g.symm v) - g.symm v = g.symm (x v - v) := by
      show g.symm (x (g (g.symm v))) - g.symm v = g.symm (x v - v)
      rw [LinearEquiv.apply_symm_apply, map_sub]
    rw [e] at h1
    exact h1
end PI.DCRelEquiv.UnitaryGroupMassFormula
