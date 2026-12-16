-- Prove2me | Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EigenMetricSmoothOfHodge
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:38:39.945054+00:00
-- url     : https://prove2.me/theorems/af4cf185-c1bb-52e5-bd5f-c73a84401390
-- title:
--   Eigen Metric Smooth Of Hodge
-- statement:
--   Definitions and structural lemmas for Eigen Metric Smooth Of Hodge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EigenMetricSmoothOfHodge.lean

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open AlgebraicGeometry CategoryTheory Limits NumberField Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open scoped ContDiff ComplexOrder
namespace GlobalTheory.ShFam.InterpSmooth
variable {E' : Type} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {U : Set E'}
variable {n : ℕ}
def EntSm (A : E' → Matrix (Fin n) (Fin n) ℂ) (U : Set E') : Prop := ∀ a b, ContDiffOn ℝ ∞ (fun v => A v a b) U
end GlobalTheory.ShFam.InterpSmooth
namespace GlobalTheory.ShFam
open InterpSmooth
end GlobalTheory.ShFam


