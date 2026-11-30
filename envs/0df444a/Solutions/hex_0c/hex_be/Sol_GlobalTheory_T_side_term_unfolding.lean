-- Prove2me | solution 1 for GlobalTheory.T.side_term_unfolding
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:31:16.127784+00:00
-- url     : https://prove2.me/submissions/9edbae1d-37db-49b1-b5b7-8f4e5ad5819f

import Mathlib
import Definitions.hex_6f.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermUnfolding
import Definitions.hex_f0.hex_c1.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_MirabolicGenerators_SideUnfold
import Definitions.hex_91.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SideTermUnfoldingStatement
import Theorems.hex_a8.hex_29.Thm_GlobalTheory_CompanionTheory_RgEisSide_sideUnfold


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
theorem _root_.solution : EpConv → Unfold → Lines → Term → ZetaK → SideUnfold := by
  first | exact @GlobalTheory.CompanionTheory.RgEisSide.sideUnfold | exact GlobalTheory.CompanionTheory.RgEisSide.sideUnfold | (intros; apply GlobalTheory.CompanionTheory.RgEisSide.sideUnfold <;> assumption)
end _root_.GlobalTheory.T
