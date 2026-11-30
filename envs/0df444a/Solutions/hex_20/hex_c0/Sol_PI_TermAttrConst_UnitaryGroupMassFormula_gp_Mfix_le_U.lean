-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.gp_Mfix_le_U
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T15:30:50.393193+00:00
-- url     : https://prove2.me/submissions/eeace764-31f8-49c8-8fd1-a4b4e448b2a1

import Mathlib
import Definitions.hex_1d.hex_13.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpLocPSubE
import Definitions.hex_ba.hex_e5.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_GpMfixLeU
import Theorems.hex_e0.hex_90.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_XLam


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
theorem _root_.solution (F : LFlag S r T) (hl : IsLift Λ F) : ∀ w ∈ gpMfix Λ F, w ∈ gpU F := by
  have h : gpMfix Λ F ≤ toO S (gpU F) := by
    refine Submodule.span_le.2 ?_
    rintro w (hw | hw)
    · exact Submodule.mem_sup_left (mem_XLam.1 hw).2
    · rw [Set.mem_singleton_iff] at hw
      rw [hw, hl.2]
      exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  exact fun w hw => h hw
end PI.TermAttrConst.UnitaryGroupMassFormula
