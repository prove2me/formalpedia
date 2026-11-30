-- Prove2me | Definitions.hex_1b.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PartitionUnitySmooth_ReNonnegPsd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:13:12.124083+00:00
-- url     : https://prove2.me/theorems/1bcb07e7-6d7b-4995-9bdb-6190d4f49d81
-- title:
--   Re Nonneg Psd
-- statement:
--   Definitions and structural lemmas for Re Nonneg Psd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/PartitionUnitySmooth/ReNonnegPsd.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexOrder
namespace PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux
set_option linter.unusedSectionVars false
variable {n : Type} [Fintype n] [DecidableEq n]
end PositivityTheory.KB.SmoothPartitionUnityBasic.BasicAux


