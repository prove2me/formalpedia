-- Prove2me | solution 1 for GlobalTheory.WeightScale.over_hom_ext_ptOver
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T06:23:22.657037+00:00
-- url     : https://prove2.me/submissions/976b6c63-e93c-446a-8713-6094a0194098

import Mathlib
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Theorems.hex_6d.hex_76.Thm_GlobalTheory_WeightScale_over_hom_ext_of_isLocalRing
import Theorems.hex_16.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_ArcWit_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.WeierstrassCurve GlobalTheory.AddLaw
noncomputable section
open GlobalTheory GlobalTheory.WeightScale
open HomogeneousIdeal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {R : Type} [CommRing R] (W : WeierstrassCurve R) {u : R} (hu : IsUnit u)
  (hW : curve u W = W)
omit hu hW
namespace GlobalTheory.WeightScale
theorem _root_.solution {Y : Over (Spec (.of R))} {f g : schemeOver W ⟶ Y}
    (h : ∀ (A : Type) [CommRing A] [Algebra R A] (P : Fin 3 → A)
      (hP : IsUnimodularSol (W.baseChange A) P), ptOver W P hP ≫ f = ptOver W P hP ≫ g) : f = g :=
  over_hom_ext_of_isLocalRing fun A _ _ _ x => by
    obtain ⟨P, hP, rfl⟩ := exists_eq_ptOver W x
    exact h A P hP
end GlobalTheory.WeightScale
