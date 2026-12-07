-- Prove2me | solution 1 for P2M_GlobalTheory_PtSt_reducedMultiplicity_of_rows__9cd6847605b1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T03:07:26.364292+00:00
-- url     : https://prove2.me/submissions/7e12e0ac-6cec-4bfe-a757-f41fa0a4f8b3

import Definitions.hex_93.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReducedFormOfLocalInputs
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_22.hex_70.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PartsGive
import Definitions.hex_92.hex_e0.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CuspidalGaloisUnramified
import Definitions.hex_0c.hex_60.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SParts
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Definitions.hex_7f.hex_61.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_PrvZrOfInputsRows
import Theorems.hex_4b.hex_47.Thm_Formalism_MainNotions_SumRepresentations_good_part_image_iff
import Theorems.hex_a5.hex_3a.Thm_GlobalTheory_NRows_Inputs_Conclusion1
import Theorems.hex_36.hex_4d.Thm_GlobalTheory_NRows_Inputs_typeNZ
import Theorems.hex_15.hex_5a.Thm_GlobalTheory_NRows_LinkedInputs_Conclusion1
import Theorems.hex_6b.hex_3f.Thm_GlobalTheory_NRows_LinkedInputs_isot
import Theorems.hex_32.hex_90.Thm_GlobalTheory_NRows_LinkedInputs_typeNZ
import Theorems.hex_4c.hex_17.Thm_GlobalTheory_NRows_Parts_h42
import Theorems.hex_d4.hex_74.Thm_GlobalTheory_PtSt_map_MjSig_eq
import Theorems.hex_a4.hex_f9.Thm_UpperTheory_GalS_Parts_main_alt_alt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
noncomputable section
open GlobalTheory GlobalTheory.PtSt
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.RowCopy
namespace GlobalTheory.PtSt
theorem _root_.solution :
    ∀ (hL : _root_.UpperTheory.Zero.LLC.RecTExists) (D : D7), _root_.GlobalTheory.NRows.LinkedInputs hL D → _root_.GlobalTheory.NRows.PointConditions' D → SumRepresentations.ReducedMultiplicityStatement D := by
  intro hL D I R i _
  have hInt : Rows.IsotInternal D.what₂ := I.isot
  have h42 : SumRepresentations.Conclusion42 D := (I.Conclusion1 (_root_.UpperTheory.GalS.Parts.main_alt_alt D) R.a R.b).2.2
  have h1 := map_MjSig_eq D i hInt (h42 i) (R.c.parUp i) (R.c.downMem i) (R.typeNZ i)
  exact ⟨h1, (SumRepresentations.good_part_image_iff D.nd D.naut i hInt (h42 i) h1).2 (R.c.goodPart i)⟩
end GlobalTheory.PtSt
