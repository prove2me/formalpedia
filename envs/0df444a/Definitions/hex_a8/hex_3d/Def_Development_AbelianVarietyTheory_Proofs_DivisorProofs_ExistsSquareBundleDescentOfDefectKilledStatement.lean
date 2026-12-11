-- Prove2me | Definitions.hex_a8.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareBundleDescentOfDefectKilledStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareBundleDescentOfDefectKilledStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:26:20.46267+00:00
-- url     : https://prove2.me/theorems/a83d6c2d-df58-5a4d-b262-7a2ada44b8e0
-- title:
--   Exists Square Bundle Descent Of Defect Killed Statement
-- statement:
--   Definitions and structural lemmas for Exists Square Bundle Descent Of Defect Killed Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSquareBundleDescentOfDefectKilledStatement.lean

import Mathlib
import Definitions.hex_09.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareBundleDescentOfDefectKilled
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
open GlobalTheory.LBDescent GlobalTheory.DescNorm


