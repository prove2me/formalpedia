-- Prove2me | solution 1 for GlobalTheory.T.block_term_identity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:21:10.302274+00:00
-- url     : https://prove2.me/submissions/02534d0d-f4da-42fd-9b60-8a25e9a5824f

import Mathlib
import Definitions.hex_4f.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VecKapMul
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_79.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VecKapMulStatement
import Theorems.hex_ad.hex_8a.Thm_GlobalTheory_CompanionTheory_RgEisTerm_term


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.RgEis PositivityTheory.RgEis.MG
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Term := by
  first | exact @GlobalTheory.CompanionTheory.RgEisTerm.term | exact GlobalTheory.CompanionTheory.RgEisTerm.term | (intros; apply GlobalTheory.CompanionTheory.RgEisTerm.term <;> assumption)
end _root_.GlobalTheory.T
