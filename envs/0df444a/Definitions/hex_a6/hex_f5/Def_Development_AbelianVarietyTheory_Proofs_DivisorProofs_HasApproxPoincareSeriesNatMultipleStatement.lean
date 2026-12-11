-- Prove2me | Definitions.hex_a6.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasApproxPoincareSeriesNatMultipleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasApproxPoincareSeriesNatMultipleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:45:02.719886+00:00
-- url     : https://prove2.me/theorems/a6f55986-2652-5d6e-90b5-b17862988e74
-- title:
--   Has Approx Poincare Series Nat Multiple Statement
-- statement:
--   Definitions and structural lemmas for Has Approx Poincare Series Nat Multiple Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HasApproxPoincareSeriesNatMultipleStatement.lean

import Mathlib
import Definitions.hex_d3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasApproxPoincareSeriesNatMultiple
import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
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


