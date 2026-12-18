-- Prove2me | Definitions.hex_58.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalCompactificationPolarisedCharts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalCompactificationPolarisedCharts
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T05:48:40.927039+00:00
-- url     : https://prove2.me/theorems/5809c9d9-7d74-5e65-9839-0583c1710692
-- title:
--   Siegel Toroidal Compactification Polarised Charts
-- statement:
--   Definitions and structural lemmas for Siegel Toroidal Compactification Polarised Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelToroidalCompactificationPolarisedCharts.lean

import Mathlib
import Definitions.hex_a2.hex_6c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsMinAt
import Definitions.hex_7c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MinSt5OfMinSt4
import Definitions.hex_92.hex_b7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__SiegelToroidalPolCharts_b3217ed998ffde8d
import Definitions.hex_b5.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSiegelFamilyCyclotomicAwayOddLevelStatement
import Definitions.hex_c4.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalSiegelCompactificationExistsStatement
import Definitions.hex_5f.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormalisedBlowupAmpleDivisorCompactificationStatement
import Definitions.hex_b3.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinimalBlowupSmoothWithSemiAbelianChartsStatement
import Definitions.hex_f5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DescSt5
import Definitions.hex_88.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelToroidalPolChartsOfSteps5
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


