-- Prove2me | solution 1 for GlobalTheory.DefiniteAbelian.actsBy_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:52:56.329239+00:00
-- url     : https://prove2.me/submissions/b258d6a3-5625-4167-bfea-cc6a1fe4ffae

import Mathlib
import Definitions.hex_16.hex_65.Def_Formalism_SharpRestriction_AbelianModels_AbelianLocalSystemsExist
import Definitions.hex_3b.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasisBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_f2.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_DetCondIffHasMultiplicities
import Definitions.hex_5c.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_LeftEqIffLieVecSmul
import Definitions.hex_c7.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ExistsTorusAndQuotientHom
import Definitions.hex_e7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_HomBaseChangeBijectiveOfLeNilradical
import Definitions.hex_19.hex_53.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsAddEquivOfSplitTorusIso
import Definitions.hex_5f.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SubsingletonOfScalar
import Theorems.hex_49.hex_eb.Thm_GlobalTheory_DefiniteAbelian_actsBy_pull
import Theorems.hex_85.hex_a2.Thm_GlobalTheory_DefiniteAbelian_dual_base
import Theorems.hex_08.hex_ae.Thm_GlobalTheory_DefiniteAbelian_scale_dual
import Theorems.hex_13.hex_a3.Thm_GlobalTheory_DefiniteAbelian_scale_comm
import Theorems.hex_f8.hex_ad.Thm_GlobalTheory_Diag_epsScaleR_base
import Theorems.hex_3a.hex_bd.Thm_GlobalTheory_LaurentConst_hom_ext
import Theorems.hex_da.hex_9f.Thm_ReciprocityTheory_ChartRestriction_G_Chart_exists_isLieBasis
import Theorems.hex_17.hex_a3.Thm_ReciprocityTheory_ChartRestriction_G_Chart_isLieBasis_baseChange
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DefiniteAbelian
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Chart (dualMapR)
open scoped CategoryTheory.Obj
variable {S S' : Scheme.{0}} {k : Type} [CommRing k]
variable {R : Type} [CommRing R]
namespace GlobalTheory.DefiniteAbelian
theorem _root_.solution [IsLocalRing R] {G : Over S} [GrpObj G] [Smooth G.hom] {φ : G ⟶ G} [IsMonHom φ]
    (j : R →+* k) (x : Sp R ⟶ S) (c : R) (H : ActsBy G φ x c) : ActsBy G φ (spMap j ≫ x) (j c) := by
  have h₁ := isGrpPullback_pullback G x
  set G₁ := (Over.pullback x).obj G
  let φ₁ : G₁ ⟶ G₁ := (Over.pullback x).map φ
  have e₁ : φ₁.left ≫ pullback.fst G.hom x = pullback.fst G.hom x ≫ φ.left := pullback.lift_fst _ _ _
  have h₂ := isGrpPullback_pullback G₁ (spMap j)
  set G₂ := (Over.pullback (spMap j)).obj G₁
  let φ₂ : G₂ ⟶ G₂ := (Over.pullback (spMap j)).map φ₁
  have e₂ : φ₂.left ≫ pullback.fst G₁.hom (spMap j) = pullback.fst G₁.hom (spMap j) ≫ φ₁.left :=
    pullback.lift_fst _ _ _
  have hs : Smooth G₁.hom := inferInstanceAs (Smooth (pullback.snd G.hom x))
  have H₁ : ActsBy G₁ φ₁ (𝟙 _) c := (actsBy_pull h₁ e₁ _ _).2 (by rwa [Category.id_comp])
  rw [← actsBy_pull h₁ e₁, ← Category.id_comp (spMap j), ← actsBy_pull h₂ e₂]
  obtain ⟨d, v, hv⟩ := ReciprocityTheory.ChartRestriction.G.Chart.exists_isLieBasis G₁ hs
  have w₁ : ∀ a, (spMap (dualMapR j) ≫ (v a).left) ≫ G₁.hom = spMap (algebraMap k (DualNumber k)) ≫ spMap j :=
    fun a => by rw [Category.assoc, Over.w]; exact dual_base j
  let v' : Fin d → (epsR k ⟶ G₂) := fun a => Over.homMk (h₂.1.lift _ _ (w₁ a)) (h₂.1.lift_snd _ _ _)
  have hv' : ∀ a, (v' a).left ≫ pullback.fst G₁.hom (spMap j) = spMap (dualMapR j) ≫ (v a).left :=
    fun a => h₂.1.lift_fst _ _ _
  have hb := ReciprocityTheory.ChartRestriction.G.Chart.isLieBasis_baseChange j h₂ hv hv'
  have eig : ∀ a, (v' a).left ≫ φ₂.left = spMap (epsScaleR (j c)) ≫ (v' a).left := fun a => by
    have := H₁ (v a).left ((Over.w (v a)).trans (Category.comp_id _).symm)
      ((hv.1 a).trans (Category.id_comp _).symm)
    refine h₂.1.hom_ext ?_ ?_
    · rw [Category.assoc, e₂, reassoc_of% hv' a, this, Category.assoc, hv', reassoc_of% scale_dual j c]
    · rw [Category.assoc, Over.w, Category.assoc, Over.w]
      exact Diag.epsScaleR_base _
  intro w hw h0
  let w' : epsR k ⟶ G₂ := Over.homMk w (hw.trans (Category.comp_id _))
  obtain ⟨a, ⟨u, hu, e⟩, -⟩ := hb.2 w' (h0.trans (Category.id_comp _))
  have key : w' ≫ φ₂ = GrpTangent.epsScale (j c) ≫ w' := by
    have q₁ := map_list_prod (IsMonHom.monoidHom φ₂ (epsR k)) (List.ofFn u)
    have q₂ := map_list_prod (preHom (G := G₂) (GrpTangent.epsScale (j c))) (List.ofFn u)
    rw [e]
    refine q₁.trans (Eq.trans ?_ q₂.symm)
    rw [List.map_ofFn, List.map_ofFn]
    congr 2
    funext b
    refine Over.OverMorphism.ext ?_
    change (u b).left ≫ φ₂.left = spMap (epsScaleR (j c)) ≫ (u b).left
    rw [hu, Category.assoc, eig, reassoc_of% scale_comm]
  exact congrArg (·.left) key
end GlobalTheory.DefiniteAbelian
