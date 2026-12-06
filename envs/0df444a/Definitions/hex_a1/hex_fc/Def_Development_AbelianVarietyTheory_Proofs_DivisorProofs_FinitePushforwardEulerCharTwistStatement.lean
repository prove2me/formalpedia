-- Prove2me | Definitions.hex_a1.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwistStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwistStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:55:52.273999+00:00
-- url     : https://prove2.me/theorems/a1fc5d98-1b09-52c1-aaeb-eb10e98de421
-- title:
--   Finite Pushforward Euler Char Twist Statement
-- statement:
--   Definitions and structural lemmas for Finite Pushforward Euler Char Twist Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinitePushforwardEulerCharTwistStatement.lean

import Mathlib
import Definitions.hex_ba.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePushforwardEulerCharTwist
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


