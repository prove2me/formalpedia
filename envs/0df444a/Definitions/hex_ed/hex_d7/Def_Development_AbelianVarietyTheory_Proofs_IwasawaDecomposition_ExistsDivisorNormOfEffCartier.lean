-- Prove2me | Definitions.hex_ed.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivisorNormOfEffCartier
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDivisorNormOfEffCartier
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T06:55:32.564925+00:00
-- url     : https://prove2.me/theorems/edd7b8eb-9402-5462-a63a-85f4f6cb56cd
-- title:
--   Exists Divisor Norm Of Eff Cartier
-- statement:
--   Definitions and structural lemmas for Exists Divisor Norm Of Eff Cartier, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsDivisorNormOfEffCartier.lean

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_26.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightFamilyExistsOfWeightsT2
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open scoped ContDiff
namespace GlobalTheory.ShFam
end GlobalTheory.ShFam


