-- Prove2me | Definitions.hex_1e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalPointFactorsThroughSiegelModuliTraitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalPointFactorsThroughSiegelModuliTraitStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:46:43.499126+00:00
-- url     : https://prove2.me/theorems/1ee78d53-a829-58f1-9b7b-2314383d14a7
-- title:
--   Classical Point Factors Through Siegel Moduli Trait Statement
-- statement:
--   Definitions and structural lemmas for Classical Point Factors Through Siegel Moduli Trait Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassicalPointFactorsThroughSiegelModuliTraitStatement.lean

import Mathlib
import Definitions.hex_81.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassicalPointFactorsThroughSiegelModuliTrait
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


