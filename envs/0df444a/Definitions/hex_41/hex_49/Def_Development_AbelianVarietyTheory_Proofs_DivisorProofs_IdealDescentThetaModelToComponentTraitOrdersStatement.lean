-- Prove2me | Definitions.hex_41.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentThetaModelToComponentTraitOrdersStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentThetaModelToComponentTraitOrdersStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T01:44:36.941643+00:00
-- url     : https://prove2.me/theorems/4149281b-2cb9-5ebd-a963-076b62fbb0ed
-- title:
--   Ideal Descent Theta Model To Component Trait Orders Statement
-- statement:
--   Definitions and structural lemmas for Ideal Descent Theta Model To Component Trait Orders Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealDescentThetaModelToComponentTraitOrdersStatement.lean

import Mathlib
import Definitions.hex_62.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealDescentThetaModelToComponentTraitOrders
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


