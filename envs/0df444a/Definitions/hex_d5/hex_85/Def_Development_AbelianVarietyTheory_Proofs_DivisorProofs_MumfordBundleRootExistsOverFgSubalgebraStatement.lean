-- Prove2me | Definitions.hex_d5.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleRootExistsOverFgSubalgebraStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleRootExistsOverFgSubalgebraStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:25:09.262477+00:00
-- url     : https://prove2.me/theorems/d5851e37-a80e-503a-b578-5c6f4ba8fbe6
-- title:
--   Mumford Bundle Root Exists Over Fg Subalgebra Statement
-- statement:
--   Definitions and structural lemmas for Mumford Bundle Root Exists Over Fg Subalgebra Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MumfordBundleRootExistsOverFgSubalgebraStatement.lean

import Mathlib
import Definitions.hex_80.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MumfordBundleRootExistsOverFgSubalgebra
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


