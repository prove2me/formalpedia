-- Prove2me | Definitions.hex_ae.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleRootLiftsFromResidueCompleteLocalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleRootLiftsFromResidueCompleteLocalStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T20:41:16.176729+00:00
-- url     : https://prove2.me/theorems/ae15dc87-6d48-532e-a079-b2f47beee894
-- title:
--   Mumford Bundle Root Lifts From Residue Complete Local Statement
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Root Lifts From Residue Complete Local Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleRootLiftsFromResidueCompleteLocalStatement.lean

import Mathlib
import Definitions.hex_eb.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleRootLiftsFromResidueCompleteLocal
import Definitions.hex_e4.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpPullbackId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PolRoot


