-- Prove2me | Definitions.hex_3a.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicGermProperties
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneHolomorphicGermProperties
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:52:18.5699+00:00
-- url     : https://prove2.me/theorems/3a4222d3-a5b6-4265-a577-bb4d7f914ca6
-- title:
--   Upper Half Plane Holomorphic Germ Properties
-- statement:
--   Definitions and structural lemmas for Upper Half Plane Holomorphic Germ Properties, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/UpperHalfPlaneHolomorphicGermProperties.lean

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_fa.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLawsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open Filter Topology
namespace GlobalTheory.KZ.Germ
end GlobalTheory.KZ.Germ


