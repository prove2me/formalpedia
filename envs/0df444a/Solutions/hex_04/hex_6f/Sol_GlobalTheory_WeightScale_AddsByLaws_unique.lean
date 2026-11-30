-- Prove2me | solution 1 for GlobalTheory.WeightScale.AddsByLaws.unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T06:27:41.009934+00:00
-- url     : https://prove2.me/submissions/b0761681-7915-44f1-81b6-0c0b8e5ba05e

import Mathlib
import Definitions.hex_ff.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsUnimodularSolTriple
import Definitions.hex_ad.hex_00.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_HomExtOfLocalRingPoints
import Definitions.hex_db.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveFst
import Definitions.hex_3d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsLieCombOneIffComp
import Definitions.hex_4f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IrrelevantLeMapScaleGraded
import Theorems.hex_c6.hex_7e.Thm_GlobalTheory_WeightScale_ptHom_scaleMap
import Theorems.hex_6d.hex_76.Thm_GlobalTheory_WeightScale_over_hom_ext_of_isLocalRing
import Theorems.hex_b8.hex_3f.Thm_GlobalTheory_WeightScale_exists_isSumTriple
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.WeightScale.ptHom_scaleMap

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
namespace AddsByLaws
theorem _root_.solution [W.IsElliptic] {m m' : schemeOver W ⊗ schemeOver W ⟶ schemeOver W}
    (hm : AddsByLaws W m) (hm' : AddsByLaws W m') : m = m' :=
  over_hom_ext_of_isLocalRing fun A _ _ _ x => by
    rw [← lift_comp_fst_snd x]
    obtain ⟨P, hP, eP⟩ := exists_eq_ptOver W (x ≫ fst _ _)
    obtain ⟨Q, hQ, eQ⟩ := exists_eq_ptOver W (x ≫ snd _ _)
    obtain ⟨S, hS, h⟩ := exists_isSumTriple W hP hQ
    rw [eP, eQ]
    exact Over.OverMorphism.ext ((hm A _ P Q S hP hQ hS ⟨h.1, h.2⟩ _ _ rfl rfl).trans
      (hm' A _ P Q S hP hQ hS ⟨h.1, h.2⟩ _ _ rfl rfl).symm)
end AddsByLaws
end GlobalTheory.WeightScale
