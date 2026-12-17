-- Prove2me | Definitions.hex_88.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalPolChartsOfSteps5
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalPolChartsOfSteps5
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:55:20.134566+00:00
-- url     : https://prove2.me/theorems/88aff367-1358-55a9-9cb1-85139d3522b8
-- title:
--   Siegel Toroidal Pol Charts Of Steps5
-- statement:
--   Definitions and structural lemmas for Siegel Toroidal Pol Charts Of Steps5, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelToroidalPolChartsOfSteps5.lean

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemClosureModuliFibreOfMonomialPeriodPreChartStatement
import Definitions.hex_c3.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeBundlePowerIsoMinimalSiegelCompactificationStatement
import Definitions.hex_99.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGloballyGeneratedAmplePowerToroidalPullbacStatement
import Definitions.hex_cf.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteTypeCycAway
import Definitions.hex_ea.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasPolarisedChartOfMonomialPreChartSemiAbelianExStatement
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
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.SiegJoin
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
end


