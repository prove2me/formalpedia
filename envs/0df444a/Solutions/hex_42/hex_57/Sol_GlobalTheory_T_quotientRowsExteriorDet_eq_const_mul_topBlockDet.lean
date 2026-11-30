-- Prove2me | solution 1 for GlobalTheory.T.quotientRowsExteriorDet_eq_const_mul_topBlockDet
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:26:46.197188+00:00
-- url     : https://prove2.me/submissions/710894b2-bd05-4a9d-b0b8-adabadd5436f

import Mathlib
import Definitions.hex_e6.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientRowsExteriorDetEqConstMulTopBlockDet
import Mathlib
import Definitions.hex_61.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnivOfNotLinearIndependent
import Definitions.hex_b8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotientRowsExteriorDetEqConstMulTopBlockDetStatement
import Theorems.hex_43.hex_be.Thm_GlobalTheory_dU_eq_const_mul_det_topL_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.IndefR.Datum GlobalTheory.ExportSeries
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (r n : ℕ) (β : DetBases k r n) (U : Planes k r n),
  ∃ (g : GL (Fin n) k) (c : kˣ), ∀ y : Matrix (Fin r) (Fin n) k,
    dU β U y = (c : k) * (topL r (y * (g : Matrix (Fin n) (Fin n) k))).det := by
  first | exact @GlobalTheory.dU_eq_const_mul_det_topL_translate | exact GlobalTheory.dU_eq_const_mul_det_topL_translate | (intros; apply GlobalTheory.dU_eq_const_mul_det_topL_translate <;> assumption)
end _root_.GlobalTheory.T
