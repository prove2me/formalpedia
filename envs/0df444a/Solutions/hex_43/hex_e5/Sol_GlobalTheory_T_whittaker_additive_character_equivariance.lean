-- Prove2me | solution 1 for GlobalTheory.T.whittaker_additive_character_equivariance
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:21:34.05263+00:00
-- url     : https://prove2.me/submissions/ffa02ee0-93ff-4569-85d1-397c335ef33d

import Mathlib
import Definitions.hex_eb.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivariance
import Definitions.hex_11.hex_40.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_SquareIntegrable_SSmooth
import Definitions.hex_96.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerAdditiveCharacterEquivarianceStatement
import Theorems.hex_70.hex_02.Thm_GlobalTheory_CompanionTheory_WhittakerPsi_sPsi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.SchwartzSpaceL2
open scoped ValuativeRel
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Ad3.SchwartzSpaceL2.SPsi := by
  first | exact @GlobalTheory.CompanionTheory.WhittakerPsi.sPsi | exact GlobalTheory.CompanionTheory.WhittakerPsi.sPsi | (intros; apply GlobalTheory.CompanionTheory.WhittakerPsi.sPsi <;> assumption)
end _root_.GlobalTheory.T
