-- Prove2me | solution 2 for GlobalTheory.T.quotient_vanishing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T10:31:04.414494+00:00
-- url     : https://prove2.me/submissions/123bc751-6fb7-4c51-9a14-6721038af9d2

import Mathlib
import Definitions.hex_72.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishing
import Mathlib
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_ab.hex_42.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuotientVanishingStatement
import Theorems.hex_f4.hex_56.Thm_GlobalTheory_CompanionTheory_LocVan_quotVanish


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.LocVan.QuotVanish := by
  first | exact @GlobalTheory.CompanionTheory.LocVan.quotVanish | exact GlobalTheory.CompanionTheory.LocVan.quotVanish | (intros; apply GlobalTheory.CompanionTheory.LocVan.quotVanish <;> assumption)
end _root_.GlobalTheory.T
