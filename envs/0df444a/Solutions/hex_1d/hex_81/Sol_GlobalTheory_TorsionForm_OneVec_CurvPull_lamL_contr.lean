-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.lamL_contr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:48:29.675644+00:00
-- url     : https://prove2.me/submissions/de7e0b4e-cc12-4c86-ad45-4121d73471db

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_e3.hex_95.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_lamL_comm
import Theorems.hex_d8.hex_ec.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_dzb_ne_dt
import Theorems.hex_4d.hex_74.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_dzb_ne_dtb
import Theorems.hex_69.hex_28.Thm_GlobalTheory_TorsionForm_contr_wedge_of_ne


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec
open scoped Real ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.OneVec GlobalTheory.TorsionForm.OneVec.CurvPull
variable {g : ℕ}
namespace GlobalTheory.TorsionForm.OneVec.CurvPull
theorem _root_.solution (S : Finset (Fin (1 + 1))) (c : Fin g) (y : Ext (1 + 1 + g)) :
    lamL S (contr (dzb 1 c) y) = epsS S • contr (dzb 1 c) (lamL S y) :=
  lamL_comm S _ (fun _ => by rw [contr_wedge_of_ne (dzb_ne_dt c 0), neg_neg])
    (fun _ => by rw [contr_wedge_of_ne (dzb_ne_dtb c 0), neg_neg]) y
end GlobalTheory.TorsionForm.OneVec.CurvPull
