-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.coefX_add_low
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:26:23.401175+00:00
-- url     : https://prove2.me/submissions/17fca0f5-62f5-431e-a413-a4c8f50cdda9

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
import Theorems.hex_2e.hex_60.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_coefX_sum
import Theorems.hex_58.hex_e0.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_exists_coeffs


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
theorem _root_.solution (F : FlagG S r T) {v w : S.V} (hv : v ∈ F.X) (i : Fin r) (hw : w ∈ F.Xa i.1) :
    F.coefX (v + w) i = F.coefX v i := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun (R := E)).1 hv
  have hw' : w ∈ Submodule.span E (F.e '' {j | j < i}) := hw
  obtain ⟨d, hd0, rfl⟩ := exists_coeffs (S := S) F.e i w hw'
  rw [← Finset.sum_add_distrib]
  simp_rw [← add_smul]
  rw [coefX_sum, coefX_sum, hd0 i (lt_irrefl i), add_zero]
end PI.TermAttrConst.UnitaryGroupMassFormula
