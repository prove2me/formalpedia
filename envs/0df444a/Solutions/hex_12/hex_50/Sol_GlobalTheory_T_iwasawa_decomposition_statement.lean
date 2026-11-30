-- Prove2me | solution 1 for GlobalTheory.T.iwasawa_decomposition_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:30:57.151699+00:00
-- url     : https://prove2.me/submissions/5f62938c-730d-4eee-b74f-91920ac4c71a

import Mathlib
import Definitions.hex_18.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionStatement
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_e1.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IwasawaDecompositionStatementStatement
import Theorems.hex_5f.hex_d8.Thm_GlobalTheory_CompanionTheory_Jp_Iw_jpIw


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Jp
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.CompanionTheory.Jp.JpIw := by
  first | exact @GlobalTheory.CompanionTheory.Jp.Iw.jpIw | exact GlobalTheory.CompanionTheory.Jp.Iw.jpIw | (intros; apply GlobalTheory.CompanionTheory.Jp.Iw.jpIw <;> assumption)
end _root_.GlobalTheory.T
