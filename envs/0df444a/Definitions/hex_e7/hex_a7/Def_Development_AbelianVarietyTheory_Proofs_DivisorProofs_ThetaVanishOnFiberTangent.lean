-- Prove2me | Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVanishOnFiberTangent
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaVanishOnFiberTangent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T12:38:57.186946+00:00
-- url     : https://prove2.me/theorems/e7a7f101-4733-5307-a6e9-840c75cbcfc3
-- title:
--   Theta Vanish On Fiber Tangent
-- statement:
--   Definitions and structural lemmas for Theta Vanish On Fiber Tangent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaVanishOnFiberTangent.lean

import Mathlib
import Definitions.hex_b9.hex_f9.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HodgeFrameGram
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex ComplexConjugate GlobalTheory.HermFrame GlobalTheory.IndefiniteRowSideFullHecke.HodgeFrameGram
open scoped ComplexOrder ContDiff
open Filter Topology
namespace GlobalTheory.VertFlag
end GlobalTheory.VertFlag


