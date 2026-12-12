-- Prove2me | Definitions.hex_16.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricDataComparePolarisedUpToFunctionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricDataComparePolarisedUpToFunctionStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:59:37.067489+00:00
-- url     : https://prove2.me/theorems/16b19c4d-b308-5c52-abca-3411584c301b
-- title:
--   Exists Symmetric Data Compare Polarised Up To Function Statement
-- statement:
--   Definitions and structural lemmas for Exists Symmetric Data Compare Polarised Up To Function Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSymmetricDataComparePolarisedUpToFunctionStatement.lean

import Mathlib
import Definitions.hex_4d.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSymmetricDataComparePolarisedUpToFunction
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_87.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_SecCmp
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


