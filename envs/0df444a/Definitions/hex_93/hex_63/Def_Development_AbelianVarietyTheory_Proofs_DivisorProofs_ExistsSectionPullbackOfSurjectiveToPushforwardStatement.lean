-- Prove2me | Definitions.hex_93.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackOfSurjectiveToPushforwardStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackOfSurjectiveToPushforwardStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T12:04:31.900473+00:00
-- url     : https://prove2.me/theorems/93637197-d597-511d-a046-da45c48aefd0
-- title:
--   Exists Section Pullback Of Surjective To Pushforward Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Pullback Of Surjective To Pushforward Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionPullbackOfSurjectiveToPushforwardStatement.lean

import Mathlib
import Definitions.hex_d3.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionPullbackOfSurjectiveToPushforward
import Definitions.hex_46.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRatioOfWeight
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ArInt GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.VolBr GlobalTheory.HSAmp


