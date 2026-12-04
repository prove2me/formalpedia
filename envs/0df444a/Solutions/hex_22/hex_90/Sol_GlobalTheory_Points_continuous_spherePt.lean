-- Prove2me | solution 1 for GlobalTheory.Points.continuous_spherePt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T20:23:36.016002+00:00
-- url     : https://prove2.me/submissions/f605edb2-3cec-44b6-b63d-07bbacdd46f7

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_23.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverCompOfIsClosedImmersion
import Definitions.hex_d9.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsIsClosedEmbeddingOfAffine
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Points
open AlgebraicGeometry CategoryTheory Limits Topology Filter TopologicalSpace MonoidalCategory
  CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
variable {𝕜 : Type} [RCLike 𝕜] {R : Type} [CommRing R] {N : ℕ}
namespace GlobalTheory.Points
theorem _root_.solution (c : R →+* 𝕜) : Continuous (spherePt c N) :=
  (continuous_projPt c).comp (((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val).subtype_mk _)
end GlobalTheory.Points
