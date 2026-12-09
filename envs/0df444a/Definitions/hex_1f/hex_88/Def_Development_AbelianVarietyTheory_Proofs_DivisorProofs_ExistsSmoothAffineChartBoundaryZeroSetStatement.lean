-- Prove2me | Definitions.hex_1f.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothAffineChartBoundaryZeroSetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothAffineChartBoundaryZeroSetStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-09T00:07:50.551978+00:00
-- url     : https://prove2.me/theorems/1f880881-f6a2-5e4b-85d7-1e47261ec90c
-- title:
--   Exists Smooth Affine Chart Boundary Zero Set Statement
-- statement:
--   Definitions and structural lemmas for Exists Smooth Affine Chart Boundary Zero Set Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSmoothAffineChartBoundaryZeroSetStatement.lean

import Mathlib
import Definitions.hex_95.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmoothAffineChartBoundaryZeroSet
import Mathlib
import Definitions.hex_5b.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArcZeroZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits Filter Topology NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.ShFam.BdArc (IsHolPts)


