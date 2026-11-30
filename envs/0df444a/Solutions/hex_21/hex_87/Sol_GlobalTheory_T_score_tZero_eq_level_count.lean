-- Prove2me | solution 1 for GlobalTheory.T.score_tZero_eq_level_count
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:57:09.243709+00:00
-- url     : https://prove2.me/submissions/bac5f790-dcd5-40fc-a3f2-1fa97de1de94

import Mathlib
import Definitions.hex_2b.hex_37.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreTZeroEqLevelCount
import Mathlib
import Definitions.hex_54.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TZero
import Definitions.hex_43.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ScoreTZeroEqLevelCountStatement
import Theorems.hex_3a.hex_21.Thm_GlobalTheory_CompanionTheory_CoefId_score_tZero_level


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset GlobalTheory.CompanionTheory.CoefId
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {n : ℕ} (lev : Fin n → ℕ), Monotone lev → ∀ a : Fin n, score (tZero lev) a = ((univ.filter fun b => lev a < lev b).card : ℤ) - ((univ.filter fun b => lev b < lev a).card : ℤ) + ((a : ℕ) : ℤ) := by
  first | exact @GlobalTheory.CompanionTheory.CoefId.score_tZero_level | exact GlobalTheory.CompanionTheory.CoefId.score_tZero_level | (intros; apply GlobalTheory.CompanionTheory.CoefId.score_tZero_level <;> assumption)
end _root_.GlobalTheory.T
