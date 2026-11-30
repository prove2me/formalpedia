-- Prove2me | solution 1 for GlobalTheory.TorsionForm.OneVec.CurvPull.lamL_wedge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:47:44.066908+00:00
-- url     : https://prove2.me/submissions/36e0dd5e-b5c8-4ed3-a989-5b3ff4c37f03

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_98.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullFullL
import Definitions.hex_76.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SuperconnectionDifferentiable
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
import Definitions.hex_f2.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SgnInsertOfNotMemNe
import Definitions.hex_77.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrPullOperatorEq
import Definitions.hex_8d.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvaturePullbackOneVector
import Theorems.hex_e3.hex_95.Thm_GlobalTheory_TorsionForm_OneVec_CurvPull_lamL_comm
import Theorems.hex_1a.hex_51.Thm_GlobalTheory_WedgeAnticomm_wedge_wedge_anticomm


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
theorem _root_.solution (S : Finset (Fin (1 + 1))) (k : Fin (1 + 1 + g)) (y : Ext (1 + 1 + g)) :
    lamL S (wedge k y) = epsS S • wedge k (lamL S y) :=
  lamL_comm S (wedge k) (fun _ => by rw [GlobalTheory.WedgeAnticomm.wedge_wedge_anticomm]) (fun _ => by rw [GlobalTheory.WedgeAnticomm.wedge_wedge_anticomm]) y
end GlobalTheory.TorsionForm.OneVec.CurvPull
