-- Prove2me | Definitions.hex_85.hex_bd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeIdealIffSum
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeIdealIffSum
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T20:49:36.195564+00:00
-- url     : https://prove2.me/theorems/85bd8fb0-cbcb-51ac-9754-36a4580ed4e6
-- title:
--   Mem Lattice Ideal Iff Sum
-- statement:
--   Definitions and structural lemmas for Mem Lattice Ideal Iff Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemLatticeIdealIffSum.lean

import Mathlib
import Definitions.hex_d4.hex_f1.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatDefs
import Definitions.hex_32.hex_b8.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_SplittingFieldLattices_GrSplit
import Definitions.hex_01.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLatticeSubIffSumStatement
import Definitions.hex_2d.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LatticeXiMulDpowSuccStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open DividedPowers CrystallineSemistableComparison.Pb
set_option autoImplicit false
namespace GlobalTheory.CompanionTheory.LatIdeal
section
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W) (l M : ℕ)
end
end GlobalTheory.CompanionTheory.LatIdeal


