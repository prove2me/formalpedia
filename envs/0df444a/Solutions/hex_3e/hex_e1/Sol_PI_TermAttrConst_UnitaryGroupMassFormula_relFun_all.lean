-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.relFun_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:15:16.261659+00:00
-- url     : https://prove2.me/submissions/685b7552-a070-4ff5-a6f9-6afc5cbc5588

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
import Theorems.hex_da.hex_c2.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_rel_fwd
import Theorems.hex_3a.hex_6e.Thm_PI_DCRelEquiv_UnitaryGroupMassFormula_dCRelEquivAll_holds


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
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution (K : Type) [Field K] [Algebra K E] (Λ : Submodule (𝓞 E) S.V) (F : LFlag S r T)
    (P : LFlag S r T' → Prop) : RelFun Λ F P K := by
  intro x y h
  have h' : DCRel Λ F x.1 y.1 := h
  have hs : DCRel Λ F y.1 x.1 := (dCRelEquivAll_holds E S r T T' Λ F).symm h'
  exact ⟨rel_fwd K Λ h', rel_fwd K Λ hs⟩
end PI.TermAttrConst.UnitaryGroupMassFormula
