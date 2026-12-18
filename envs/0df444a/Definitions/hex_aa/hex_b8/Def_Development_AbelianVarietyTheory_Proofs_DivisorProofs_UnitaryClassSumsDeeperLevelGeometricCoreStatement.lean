-- Prove2me | Definitions.hex_aa.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelGeometricCoreStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelGeometricCoreStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T03:55:35.335502+00:00
-- url     : https://prove2.me/theorems/aab8447d-3401-5445-9806-6f5703831c95
-- title:
--   Unitary Class Sums Deeper Level Geometric Core Statement
-- statement:
--   Definitions and structural lemmas for Unitary Class Sums Deeper Level Geometric Core Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryClassSumsDeeperLevelGeometricCoreStatement.lean

import Mathlib
import Definitions.hex_b1.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryClassSumsDeeperLevelGeometricCore
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_ad.hex_5b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMonoFamNontrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
open GlobalTheory
open Classical


