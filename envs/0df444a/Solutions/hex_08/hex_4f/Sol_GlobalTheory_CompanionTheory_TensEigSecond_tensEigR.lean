-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TensEigSecond.tensEigR
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T06:27:03.032123+00:00
-- url     : https://prove2.me/submissions/f85df494-b7c6-45c8-8b28-0c73301832d2

import Mathlib
import Definitions.hex_85.hex_c8.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_FrameReading_CosetCount
import Definitions.hex_32.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TensorEigenReal
import Theorems.hex_1f.hex_78.Thm_GlobalTheory_CompanionTheory_TensEigSecond_core
import Theorems.hex_86.hex_00.Thm_Formalism_ThetaLiftIndependence_GaussOperatorLemmas_core


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TensEigSecond
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
namespace GlobalTheory.CompanionTheory.TensEigSecond
theorem _root_.solution : PositivityTheory.Rg.BcB.F.Tail.PExp.TensEigR := by
  intro V W X Y _ _ _ _ A B lam mu v hv hX hlam hmu hAB
  obtain ⟨x0⟩ := hX
  exact core (A x0) B (lam x0) (hlam x0) mu hmu v hv (hAB x0)
end GlobalTheory.CompanionTheory.TensEigSecond
