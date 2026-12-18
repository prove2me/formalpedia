-- Prove2me | Definitions.hex_37.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointNotMemAbelianLocusTautologicalBoundarStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointNotMemAbelianLocusTautologicalBoundarStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:03:45.991489+00:00
-- url     : https://prove2.me/theorems/37a6e536-a286-5b7e-a6d4-5511eed25c40
-- title:
--   Closed Point Not Mem Abelian Locus Tautological Boundar Statement
-- statement:
--   Definitions and structural lemmas for Closed Point Not Mem Abelian Locus Tautological Boundar Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClosedPointNotMemAbelianLocusTautologicalBoundarStatement.lean

import Mathlib
import Definitions.hex_2d.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointNotMemAbelianLocusTautologicalBoundar
import Mathlib
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


