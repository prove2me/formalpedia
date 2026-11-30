-- Prove2me | Definitions.hex_f4.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieAlgebraExpGenerators
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieAlgebraExpGenerators
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T13:03:19.143216+00:00
-- url     : https://prove2.me/theorems/f4a8b8f6-b03b-54b5-874c-03a2036acad4
-- title:
--   Exists Lie Algebra Exp Generators
-- statement:
--   Definitions and structural lemmas for Exists Lie Algebra Exp Generators, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLieAlgebraExpGenerators.lean

import Mathlib
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace GlobalTheory.ClosedMonoid
open GlobalTheory.ClosedMatGroup
end GlobalTheory.ClosedMonoid


