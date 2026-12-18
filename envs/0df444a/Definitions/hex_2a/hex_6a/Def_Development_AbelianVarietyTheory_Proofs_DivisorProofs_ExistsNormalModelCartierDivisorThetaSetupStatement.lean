-- Prove2me | Definitions.hex_2a.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelCartierDivisorThetaSetupStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelCartierDivisorThetaSetupStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T04:04:22.488807+00:00
-- url     : https://prove2.me/theorems/2a6acb3b-7aa6-55db-95bc-e227bd70aefa
-- title:
--   Exists Normal Model Cartier Divisor Theta Setup Statement
-- statement:
--   Definitions and structural lemmas for Exists Normal Model Cartier Divisor Theta Setup Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormalModelCartierDivisorThetaSetupStatement.lean

import Mathlib
import Definitions.hex_97.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormalModelCartierDivisorThetaSetup
import Mathlib
import Definitions.hex_6e.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ThetaSetupStructureMapComp
import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_ec.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_E8ThetaSetupGenericPointExistsStatement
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


