-- Prove2me | solution 1 for GlobalTheory.T.equidistribution
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:22:17.10043+00:00
-- url     : https://prove2.me/submissions/6bb841fd-53c6-4319-96cb-f106deaed727

import Mathlib
import Definitions.hex_fa.hex_23.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Equidistribution
import Definitions.hex_1a.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BinaryMassMeans_MeanVal
import Definitions.hex_53.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EquidistributionStatement
import Theorems.hex_99.hex_36.Thm_GlobalTheory_CompanionTheory_Equi_equi


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PositivityTheory.Rg.Mass
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : Equi := by
  first | exact @GlobalTheory.CompanionTheory.Equi.equi | exact GlobalTheory.CompanionTheory.Equi.equi | (intros; apply GlobalTheory.CompanionTheory.Equi.equi <;> assumption)
end _root_.GlobalTheory.T
