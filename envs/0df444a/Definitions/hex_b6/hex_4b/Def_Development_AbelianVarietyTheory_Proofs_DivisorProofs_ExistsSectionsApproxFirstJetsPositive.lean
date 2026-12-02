-- Prove2me | Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsApproxFirstJetsPositive
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionsApproxFirstJetsPositive
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T18:12:25.8621+00:00
-- url     : https://prove2.me/theorems/b64b4f7f-12a2-5d45-a670-d059b6bf21fa
-- title:
--   Exists Sections Approx First Jets Positive
-- statement:
--   Definitions and structural lemmas for Exists Sections Approx First Jets Positive, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionsApproxFirstJetsPositive.lean

import Mathlib
import Definitions.hex_af.hex_7f.Def_ReciprocityTheory_L2DbarEstimates_Imports
import Definitions.hex_66.hex_b8.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_FourSignHolds
import Definitions.hex_b7.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__L2ExtensionLogCanonical_fb563d4d44e4f50d
import Definitions.hex_98.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EtaleEmpty
import Definitions.hex_04.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CurvatureLowerBoundOnCoverBallsStatement
import Definitions.hex_3b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyAtlasBallPartitionCoverStatement
import Definitions.hex_2d.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RoughHormanderEstimateCompactManifoldStatement
import Definitions.hex_36.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeakSectionsFiniteWeightedAtlasStatement
import Definitions.hex_8b.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeakSectionSmallFirstJetNormalFrameStatement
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
namespace GlobalTheory
end GlobalTheory


