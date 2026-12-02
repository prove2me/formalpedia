-- Prove2me | Definitions.hex_21.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoughHormanderEstimateCompactManifold
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoughHormanderEstimateCompactManifold
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T18:04:52.001311+00:00
-- url     : https://prove2.me/theorems/21880c8b-ed2d-5343-906b-23485779b0d1
-- title:
--   Rough Hormander Estimate Compact Manifold
-- statement:
--   Definitions and structural lemmas for Rough Hormander Estimate Compact Manifold, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RoughHormanderEstimateCompactManifold.lean

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_aa.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalHormanderIterationStepStatement
import Definitions.hex_17.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHolomorphicSectionOfRapidCauchyDbarStatement
import Definitions.hex_e1.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEnergyOnCoverBallsLtTopOfSmoothStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology Metric ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y GlobalTheory.OTY GlobalTheory.Published.L2Extension
open scoped ENNReal ContDiff


