-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BlockCapelliWords.invLev_kpWord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T13:48:06.604201+00:00
-- url     : https://prove2.me/submissions/82b8dc08-4e11-486f-b122-f7b3f077b966

import Mathlib
import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_78.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NegRightMulLetterShiftApply
import Definitions.hex_1c.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommutantReductionReal
import Theorems.hex_05.hex_8f.Thm_GlobalTheory_CompanionTheory_BlockCapelliWords_evLv_eq
import Theorems.hex_54.hex_96.Thm_GlobalTheory_CompanionTheory_BlockCapelliWords_isLevPairA_of_lRel
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e3.hex_59.Thm_Formalism_LFunctionChainParameters_PrimeWindowSizeBounds_Facts_X1
import Theorems.hex_f1.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_center_UD_le
import Theorems.hex_68.hex_60.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_central_letters
import Theorems.hex_73.hex_a9.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_evB_intertwine
import Theorems.hex_cb.hex_0d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_comm
import Theorems.hex_66.hex_eb.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_glHom_single
import Theorems.hex_eb.hex_50.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_levRel_xl
import Theorems.hex_9e.hex_7f.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_mem_of_eb
import Theorems.hex_45.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_qdet_map
import Theorems.hex_04.hex_3d.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xl_apply
import Theorems.hex_2a.hex_ab.Thm_GlobalTheory_CompanionTheory_PairMult_CenScal_xs_same
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Formalism.REAL
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open GlobalTheory.CompanionTheory.PairMult.CenScal (UD Ds eb mi eu xl xl_apply xs_same levRel_xl leftMulLetter negRightMulLetterShift central_letters evB_intertwine
  mem_of_eb center_UD_le glHom glHom_comm glHom_single qdet_map)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BlockCapelliWords
attribute [local instance 100] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
open UniversalEnvelopingAlgebra
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.BlockCapelliWords
theorem _root_.solution {lev : Fin n → ℕ} {b : FreeAlgebra ℂ (Bool × Fin n × Fin n)} (hb : InvLv lev b) :
    GlobalTheory.CompanionTheory.PairMult.InvLev lev (kpWord b) := by
  intro W _ _ X1 X2 hL p q hpq
  have h := hb W X1 X2 (isLevPairA_of_lRel hL) p q hpq
  rw [evLv_eq] at h
  exact h
end GlobalTheory.CompanionTheory.BlockCapelliWords
