-- Prove2me | Definitions.hex_20.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryBranchesDistinctPrimesToricChartStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryBranchesDistinctPrimesToricChartStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:03:32.41479+00:00
-- url     : https://prove2.me/theorems/20aac671-efc1-5679-a81b-b3c4e2aec9c1
-- title:
--   Boundary Branches Distinct Primes Toric Chart Statement
-- statement:
--   Definitions and structural lemmas for Boundary Branches Distinct Primes Toric Chart Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BoundaryBranchesDistinctPrimesToricChartStatement.lean

import Mathlib
import Definitions.hex_cc.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryBranchesDistinctPrimesToricChart
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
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


