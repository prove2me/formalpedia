-- Prove2me | solution 1 for GlobalTheory.T.weil_induced_representation_hypothesis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T02:37:09.880843+00:00
-- url     : https://prove2.me/submissions/148cd9c3-d3e0-449b-8092-e97abbb5a9df

import Mathlib
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_22.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesisStatement
import Theorems.hex_77.hex_c9.Thm_GlobalTheory_CompanionTheory_WeilPiRep_wPiRep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.K.GL2LocalData.WPiRep := by
  first | exact @GlobalTheory.CompanionTheory.WeilPiRep.wPiRep | exact GlobalTheory.CompanionTheory.WeilPiRep.wPiRep | (intros; apply GlobalTheory.CompanionTheory.WeilPiRep.wPiRep <;> assumption)
end _root_.GlobalTheory.T
