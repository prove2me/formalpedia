-- Prove2me | solution 1 for GlobalTheory.T.localization_preserves_closedness
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T20:51:12.619743+00:00
-- url     : https://prove2.me/submissions/3c5b8b07-9011-4c54-a34a-1616e1415aae

import Mathlib
import Definitions.hex_9f.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationPreservesClosedness
import Definitions.hex_b6.hex_b6.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_AcrisKummerUnits_Splits
import Definitions.hex_e3.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalizationPreservesClosednessStatement
import Theorems.hex_5b.hex_3e.Thm_GlobalTheory_CompanionTheory_LocAic_main


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry CrystallineSemistableComparison CrystallineSemistableComparison.R
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {S : Type} [CommRing S] (ϖ : S), (Val ϖ → Loc S ∧ Loc (Localization.Away ϖ)) ∧ (Aic S → Aic (Localization.Away ϖ)) := by
  first | exact @GlobalTheory.CompanionTheory.LocAic.main | exact GlobalTheory.CompanionTheory.LocAic.main | (intros; apply GlobalTheory.CompanionTheory.LocAic.main <;> assumption)
end _root_.GlobalTheory.T
