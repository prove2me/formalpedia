-- Prove2me | solution 1 for GlobalTheory.LogFirstOrder.ltLog_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:38:29.757022+00:00
-- url     : https://prove2.me/submissions/5346527c-310a-461d-8eb5-569c29963860

import Mathlib
import Definitions.hex_31.hex_4a.Def_Development_AbelianVarietyTheory_Statements_WeilDeligneCrystalline_ColmezLT
import Definitions.hex_99.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfInAMul
import Definitions.hex_20.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsKerPowDvd
import Definitions.hex_e1.hex_a3.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingIface
import Definitions.hex_09.hex_e9.Def_Development_AbelianVarietyTheory_CrystallinePeriods_AdicMaps
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_99.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LubinTateLogNeZero
import Theorems.hex_3b.hex_cb.Thm_GlobalTheory_LogFirstOrder_mem_sq_of_ev
import Theorems.hex_37.hex_74.Thm_GlobalTheory_AcrisK_ev_ltLog
import Theorems.hex_bc.hex_0a.Thm_GlobalTheory_LTLog_coeff_one_log
import Theorems.hex_7d.hex_4b.Thm_GlobalTheory_LTLog_constantCoeff_log


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.PZ GlobalTheory.AinfK GroundTheory.LocalField.FormalGroup GlobalTheory.AcrisK
open scoped Formalism.Per
open GlobalTheory GlobalTheory.LogFirstOrder
variable {l : ℕ} [hl : Fact l.Prime] (K : FinExt l)
variable {K}
variable (K)
namespace GlobalTheory.LogFirstOrder
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (K : FinExt l) (π : ↥(OL K)) (hπ : Irreducible π)
    (f : PowerSeries ↥(OL K)) (hf : IsLubinTateSeries π f) (x : AK K) (hx : thetaK K x = 0),
    x ∉ RingHom.ker (thetaK K) ^ 2 → ltLog hπ hf x hx ≠ 0 := by
  intro l _ K π hπ f hf x hx hnot h0
  have ev := ev_ltLog hπ hf x hx
  rw [h0] at ev
  exact hnot (mem_sq_of_ev
    ((PowerSeries.coeff_zero_eq_constantCoeff_apply _).trans (GlobalTheory.LTLog.constantCoeff_log _ hπ hf))
    (GlobalTheory.LTLog.coeff_one_log _ hπ hf) hx ev)
end GlobalTheory.LogFirstOrder
