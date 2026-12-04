-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CompIsoProof.map_cV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:40:15.341562+00:00
-- url     : https://prove2.me/submissions/72a9b0e0-84c8-45ba-8781-ac9458350484

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_5e.hex_79.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousCoordinate
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix
open GlobalTheory.CuspRep PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CompIsoProof
variable {E : Type} [Field E] {a : ℕ}
variable [NumberField E]
variable [IsTotallyComplex E]
namespace GlobalTheory.CompanionTheory.CompIsoProof
theorem _root_.solution (v : InfinitePlace E) (g : GA E a) :
    GeneralLinearGroup.map (cV v) g =
      GeneralLinearGroup.map (Pi.evalRingHom (fun _ : InfinitePlace E => ℂ) v) (GeneralLinearGroup.map (pInf E) g) := by
  ext i j
  rfl
end GlobalTheory.CompanionTheory.CompIsoProof
