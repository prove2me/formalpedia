-- Prove2me | Definitions.hex_b4.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConnectionPullbackDifferentiable
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T11:04:57.454074+00:00
-- url     : https://prove2.me/theorems/b4ca3710-2cd4-4346-87ec-2314e9925b2a
-- title:
--   Connection Pullback Differentiable
-- statement:
--   Definitions and structural lemmas for Connection Pullback Differentiable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConnectionPullbackDifferentiable.lean

import Mathlib
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_e6.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D10D01PullbackHolomorphicStatement
import Definitions.hex_36.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_D01CompHolomorphicMapStatement
import Definitions.hex_ee.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HorizontalLiftPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
open scoped ContDiff
set_option autoImplicit false
namespace GlobalTheory.TorsionForm.SuperconnComp
end GlobalTheory.TorsionForm.SuperconnComp


