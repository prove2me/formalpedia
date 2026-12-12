-- Prove2me | Definitions.hex_53.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedPeriodComparisonSymmCocycleStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedPeriodComparisonSymmCocycleStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:39:26.824486+00:00
-- url     : https://prove2.me/theorems/53cadb35-6c5f-544b-b05b-09747a822a16
-- title:
--   Polarised Period Comparison Symm Cocycle Statement
-- statement:
--   Definitions and structural lemmas for Polarised Period Comparison Symm Cocycle Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolarisedPeriodComparisonSymmCocycleStatement.lean

import Mathlib
import Definitions.hex_75.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolarisedPeriodComparisonSymmCocycle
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


