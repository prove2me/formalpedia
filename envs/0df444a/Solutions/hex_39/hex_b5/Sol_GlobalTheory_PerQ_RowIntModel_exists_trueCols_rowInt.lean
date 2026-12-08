-- Prove2me | solution 1 for GlobalTheory.PerQ.RowIntModel.exists_trueCols_rowInt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T17:09:03.84748+00:00
-- url     : https://prove2.me/submissions/c10e4425-26bf-4d1b-9ce3-ec2d52c8f19b

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_d1.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsClassSumPairingOfIsFormsOf
import Definitions.hex_93.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsOkPins
import Definitions.hex_40.hex_99.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteDetermining
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_94.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTrueColsRowInt
import Theorems.hex_94.hex_46.Thm_GlobalTheory_PerQ_RowIntModel_exists_rowInt_of_span
import Theorems.hex_f4.hex_f3.Thm_GlobalTheory_PerQ_RowIntModel_span_rowVal
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_8d.hex_d6.Thm_GlobalTheory_Mem_Col2_ColIn_Q_subset_SQ
import Theorems.hex_fe.hex_4b.Thm_GlobalTheory_Mem_Col2_TrueColsTest_exists_ok_pins
import Theorems.hex_8a.hex_d5.Thm_GlobalTheory_Mem_Col2_TrueColsTest_laws
import Theorems.hex_7a.hex_a3.Thm_GlobalTheory_Mem_LevTwist_levOk_twists


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
noncomputable section
set_option maxHeartbeats 400000
set_option linter.unusedVariables false
open GlobalTheory GlobalTheory.PerQ GlobalTheory.PerQ.RowIntModel
open GlobalTheory.PerQ
variable {B : Base} {X : PreX B.toPre} (I : TC B X) (l : I.Laws)
namespace GlobalTheory.PerQ.RowIntModel
theorem _root_.solution : ∃ (B : Base) (X : PreX B.toPre) (I : TC B X) (l : I.Laws) (Z : TC.Later B (I.cols l)), I.Ok ∧ I.muStar ≠ I.mu0 ∧ RowInt I l Z := by
  obtain ⟨B, X, I, hL, h, hP, hs⟩ := TrueColsTest.exists_ok_pins
  obtain ⟨Z, hZ⟩ := exists_rowInt_of_span I (TrueColsTest.laws h) hL fun a => span_rowVal I _ a
    (Finset.disjoint_of_subset_right (ColIn.Q_subset_SQ I a) (GlobalTheory.Mem.LevTwist.levOk_twists B X I h).2.1) (base_fields_primes_ok B X).1 _
  exact ⟨B, X, I, _, Z, h, hs, hZ⟩
end GlobalTheory.PerQ.RowIntModel
