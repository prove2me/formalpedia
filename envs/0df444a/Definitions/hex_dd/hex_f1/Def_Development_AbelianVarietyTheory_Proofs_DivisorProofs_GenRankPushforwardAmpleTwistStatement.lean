-- Prove2me | Definitions.hex_dd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwistStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T21:17:38.926928+00:00
-- url     : https://prove2.me/theorems/ddf1e28f-5a94-53fe-9c52-9568862bd7b7
-- title:
--   Gen Rank Pushforward Ample Twist Statement
-- statement:
--   Definitions and structural lemmas for Gen Rank Pushforward Ample Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenRankPushforwardAmpleTwistStatement.lean

import Mathlib
import Definitions.hex_f0.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenRankPushforwardAmpleTwist
import Mathlib
import Definitions.hex_e2.hex_34.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_GenericFiniteMaps
import Definitions.hex_0c.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteCohOfForallModification
import Definitions.hex_67.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDualPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Limits Filter
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.LB (toMod)
open GlobalTheory.VB
open GlobalTheory.IndefiniteRowSideFullHecke.GenericFiniteMaps
open GlobalTheory


