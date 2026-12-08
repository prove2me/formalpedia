-- Prove2me | Definitions.hex_12.hex_57.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConjSmoothOnPreimageCharts
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-08T17:29:00.833137+00:00
-- url     : https://prove2.me/theorems/12570a86-4cc9-55f2-b713-b5f2682cb460
-- title:
--   Conj Smooth On Preimage Charts
-- statement:
--   Definitions and structural lemmas for Conj Smooth On Preimage Charts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ConjSmoothOnPreimageCharts.lean

import Mathlib
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_2e.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousAndExistsConjChart
import Definitions.hex_f4.hex_90.Def_ReciprocityTheory_L2DbarEstimates_ChartDerivatives_DifferentiableAtChart
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam
open ReciprocityTheory.L2DbarEstimates (V bas wd wdb leviV)
open Filter Topology
open scoped ContDiff
namespace GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
def conjV (n : ℕ) : V n ≃ₗᵢ[ℝ] V n := LinearIsometryEquiv.piLpCongrRight 2 fun _ => Complex.conjLIE
end GlobalTheory.ShFam


