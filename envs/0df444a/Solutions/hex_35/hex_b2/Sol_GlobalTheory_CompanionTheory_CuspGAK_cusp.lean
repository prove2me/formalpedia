-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CuspGAK.cusp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:11:19.236135+00:00
-- url     : https://prove2.me/submissions/92107cb5-8e5d-46d7-8574-3f362afe8d50

import Mathlib
import Definitions.hex_e2.hex_68.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteAdelicGaussians_UpperRightUnipotentInvariance
import Definitions.hex_26.hex_1f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondPositionBijective
import Definitions.hex_04.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl3Cuspidal
import Theorems.hex_e5.hex_6f.Thm_GlobalTheory_CompanionTheory_CuspGAK_cusp_of_constantTerms


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.GA
open scoped NumberField.AdeleRing
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CuspGAK
namespace GlobalTheory.CompanionTheory.CuspGAK
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K], Ad3.K.GA.Cusp K := by
  intro K _ _ f _ hinv hY hY'
  exact cusp_of_constantTerms K f hinv hY hY'
end GlobalTheory.CompanionTheory.CuspGAK
