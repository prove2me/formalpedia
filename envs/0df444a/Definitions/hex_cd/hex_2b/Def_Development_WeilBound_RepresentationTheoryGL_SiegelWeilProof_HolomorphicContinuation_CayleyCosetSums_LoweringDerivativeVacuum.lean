-- Prove2me | Definitions.hex_cd.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
-- name    : Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_LoweringDerivativeVacuum
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:28:42.108988+00:00
-- url     : https://prove2.me/theorems/cd2bf035-ffef-5493-9239-b2d150cca3d0
-- title:
--   Lowering Derivative Vacuum
-- statement:
--   Definitions and structural lemmas for Lowering Derivative Vacuum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/SiegelWeilProof/HolomorphicContinuation/CayleyCosetSums/LoweringDerivativeVacuum.lean

import Definitions.hex_a4.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_CayleyCosetSums_ContDiffOnInverseFirstBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Filter Topology Polynomial
open scoped ContDiff
namespace PositivityTheory.Rg.Sw.HSt.LoweringDerivative
open PositivityTheory.Rg.Sw PositivityTheory.Rg.Sw.LVs PositivityTheory.Rg.Sw.HSt
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
end PositivityTheory.Rg.Sw.HSt.LoweringDerivative
namespace PositivityTheory.Rg.Sw.HSt
end PositivityTheory.Rg.Sw.HSt


