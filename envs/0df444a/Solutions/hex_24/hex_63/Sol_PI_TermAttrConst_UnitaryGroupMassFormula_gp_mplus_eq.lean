-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_mplus_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:23:51.488856+00:00
-- url     : https://prove2.me/submissions/4efdef0b-8075-475b-9989-be386a43133c

import Mathlib
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU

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
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
  IsDedekindDomain
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
  {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (g : ℕ) (F : LFlag S r T) (F' : LFlag S r T')
    (ξ : Matrix (Fin (r + 1)) (Fin (r + 1)) (𝓞 E)) :
    Mplus Λ g F F' ξ = gpMfix Λ F ⊔ Submodule.span (𝓞 E) (Set.range (gpGen g F F' ξ)) := by
  unfold Mplus gpMfix gpGen
  rw [Submodule.span_union]
end PI.TermAttrConst.UnitaryGroupMassFormula
