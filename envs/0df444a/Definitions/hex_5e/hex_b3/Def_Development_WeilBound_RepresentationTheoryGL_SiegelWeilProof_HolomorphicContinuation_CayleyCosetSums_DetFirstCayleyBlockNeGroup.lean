-- Prove2me | Definitions.hex_5e.hex_b3.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetFirstCayleyBlockNeGroup
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_DetFirstCayleyBlockNeGroup
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T04:03:40.679132+00:00
-- url     : https://prove2.me/theorems/5eb3de06-19e4-584b-8518-5821e06242a8
-- title:
--   Det First Cayley Block Ne Group
-- statement:
--   Definitions and structural lemmas for Det First Cayley Block Ne Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/DetFirstCayleyBlockNeGroup.lean

import Definitions.hex_13.hex_93.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_VanishInv
import Definitions.hex_c8.hex_1e.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_AnalyticDeterminants_TCMatB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
namespace PositivityTheory.Rg.Sw.HSt.L3
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs
variable {m n : ℕ}
def nbar (t : ℝ) : M2 n := fromBlocks 1 0 ((t : ℂ) • 1) 1
end PositivityTheory.Rg.Sw.HSt.L3


