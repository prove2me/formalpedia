-- Prove2me | Definitions.hex_2e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartLiftToModuliSchemeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartLiftToModuliSchemeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:45:29.805489+00:00
-- url     : https://prove2.me/theorems/2ea405e5-3c53-51f4-94b8-5e6d0e6adba4
-- title:
--   Exists Affine Chart Lift To Moduli Scheme Statement
-- statement:
--   Definitions and structural lemmas for Exists Affine Chart Lift To Moduli Scheme Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineChartLiftToModuliSchemeStatement.lean

import Mathlib
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartLiftToModuliScheme
import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_7e.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUnivBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
open MonObj
attribute [local instance] Over.cartesianMonoidalCategory


