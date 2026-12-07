-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter.sPsi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:10:45.886676+00:00
-- url     : https://prove2.me/submissions/c9149fdf-5cde-4a87-aa58-58c69575dda9

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_5e.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitWeilWhittakerLeftUnipotent
import Definitions.hex_5c.hex_55.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitAdditiveCharacterHypothesis
import Theorems.hex_df.hex_32.Thm_GlobalTheory_CompanionTheory_WeilSplit_Uni_split_weil_whittaker_unipotent_equivariant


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilSplit GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter
namespace GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter
theorem _root_.solution : Ad3.K.GL2LocalData.SPsi := by
  intro F _ _ _ _ _ _ _ χ _ _ c₁ c₂ Φ x g
  exact GlobalTheory.CompanionTheory.WeilSplit.Uni.split_weil_whittaker_unipotent_equivariant F χ c₁ c₂ Φ x g
end GlobalTheory.CompanionTheory.WeilSplit.SplitAdditiveCharacter
