-- Prove2me | solution 1 for GlobalTheory.FrobTwistCurve.isProjOver_comp_spMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:51:56.582987+00:00
-- url     : https://prove2.me/submissions/c3197767-060d-4655-8065-efa47ad405e9

import Mathlib
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_6c.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_TwistingSheafOneChartEqPreimageStandardChart
import Definitions.hex_54.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistSmoothCurve
import Theorems.hex_94.hex_7b.Thm_GlobalTheory_ProjSpace_isPullback_baseChange
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.FrobTwistCurve
namespace GlobalTheory.FrobTwistCurve
theorem _root_.solution {R R' : Type} [CommRing R] [CommRing R'] (φ : R →+* R') [IsIso (spMap φ)]
    {X : Scheme.{0}} {f : X ⟶ Sp R'} (h : IsProjOver f) : IsProjOver (f ≫ spMap φ) := by
  obtain ⟨N, i, hi, e⟩ := h
  have H := ProjSpace.isPullback_baseChange N φ
  have : IsIso (ProjSpace.baseChange N φ) := H.isIso_fst_of_isIso
  exact ⟨N, i ≫ ProjSpace.baseChange N φ, inferInstance, by rw [Category.assoc, H.w, ← Category.assoc, e]⟩
end GlobalTheory.FrobTwistCurve
