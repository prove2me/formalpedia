-- Prove2me | Definitions.hex_95.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatioStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatioStatement
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T08:29:24.942629+00:00
-- url     : https://prove2.me/theorems/9582b3c9-ed4d-57ac-b677-b89b45abcb4d
-- title:
--   Projective Chart Holomorphic Ratio Statement
-- statement:
--   Definitions and structural lemmas for Projective Chart Holomorphic Ratio Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjectiveChartHolomorphicRatioStatement.lean

import Mathlib
import Definitions.hex_b3.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveChartHolomorphicRatio
import Mathlib
import Definitions.hex_34.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AnalyticOnNhdFinChartIff
import Definitions.hex_c3.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_MemRangeAppLEChartIff
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Definitions.hex_94.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_IsImmersionProjSpaceOfLocalLinearChange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Points GlobalTheory.CxPts
open scoped LinearAlgebra.Projectivization


