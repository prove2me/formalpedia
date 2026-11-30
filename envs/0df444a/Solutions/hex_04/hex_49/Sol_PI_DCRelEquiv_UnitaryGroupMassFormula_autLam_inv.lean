-- Prove2me | solution 1 for PI.DCRelEquiv.UnitaryGroupMassFormula.autLam_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:28:27.862479+00:00
-- url     : https://prove2.me/submissions/3c6142ac-d48c-43d1-a37c-bed0f4ae2a76

import Mathlib
import Definitions.hex_3a.hex_0e.Def_Formalism_PeriodIntegrals_DCRelEquiv
import Definitions.hex_0c.hex_c6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RelativeEquivalence_DCRelEquivAllHolds
import Theorems.hex_e8.hex_78.Thm_P2M_PI_DCRelEquiv_UnitaryGroupMassFormula_gmap_inv__61df5d0413f7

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
theorem _root_.solution {n : S.V ≃ₗ[E] S.V} (hn : IsAutLam S Λ n) : IsAutLam S Λ n⁻¹ := by
  unfold IsAutLam at hn ⊢
  exact ⟨Subgroup.inv_mem _ hn.1, gmap_inv' hn.2⟩
end PI.DCRelEquiv.UnitaryGroupMassFormula
