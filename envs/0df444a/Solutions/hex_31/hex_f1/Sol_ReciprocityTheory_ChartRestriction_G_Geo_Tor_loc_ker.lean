-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.loc_ker
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:35:10.125047+00:00
-- url     : https://prove2.me/submissions/d6a8e0bb-09d0-4a98-8955-bea242e141ae

import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_1f.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_LawsProved
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e8.hex_36.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsSecNeObj
import Theorems.hex_bf.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_DVR_gs_zero
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ee.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_constFn
import Theorems.hex_08.hex_76.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gs_stalkMap
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_62.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_H1_cst_ext
import Theorems.hex_a9.hex_8c.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_fromSpec
import Theorems.hex_ad.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_H1_gs_spec


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj TopologicalSpace NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR ReciprocityTheory.ChartRestriction.G.H1
open scoped CategoryTheory.Obj
variable {S T : Type} [CommRing S] [CommRing T] [Algebra S T] (Sg : Submonoid S) [IsLocalization Sg T] {X X' : Scheme.{0}}
  {p : X ⟶ Sp S} {p' : X' ⟶ Sp T} {φ : X' ⟶ X} (H : IsPullback φ p' p (spMap (algebraMap S T)))
include H
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {V : X.Opens} (hV : IsAffineOpen V) (y : Γ(X, V)) (h : ∀ z, φ z ∈ V → gs φ z V y = 0) :
    ∃ s ∈ Sg, ∀ x ∈ V, cst p x s * gs (𝟙 X) x V y = 0 := by
  let alg : S →+* Γ(X, V) := (p.appLE ⊤ V (fun _ _ => trivial)).hom.comp (Scheme.ΓSpecIso (CommRingCat.of S)).inv.hom
  have s₀ : hV.fromSpec ≫ p = spMap alg := by
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec p (isAffineOpen_top _) hV (fun _ _ => trivial),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]; rfl
  let C := Localization (Sg.map alg)
  let g : T →+* C := IsLocalization.map C alg Sg.le_comap_map
  have sq : (spMap (algebraMap Γ(X, V) C) ≫ hV.fromSpec) ≫ p = spMap g ≫ spMap (algebraMap S T) := by
    rw [Category.assoc, s₀, ← spMap_comp, ← spMap_comp, IsLocalization.map_comp]
  have r₂ : H.lift _ _ sq ≫ φ = spMap (algebraMap Γ(X, V) C) ≫ hV.fromSpec := H.lift_fst _ _ _
  have z₀ : algebraMap Γ(X, V) C y = 0 := cst_ext fun z => by
    have hm : φ (H.lift _ _ sq z) ∈ V := (congrArg (fun q => q z ∈ V) r₂).mpr
      (hV.range_fromSpec.le ⟨spMap (algebraMap Γ(X, V) C) z, rfl⟩)
    have e := (gs_fromSpec hV le_rfl (spMap (algebraMap Γ(X, V) C)) z y).trans (gs_spec _ z _)
    have e₀ := (gs_pull (𝟙 X') φ (H.lift _ _ sq z) V hm y).trans ((congrArg (fun q => gs q _ V y) (Category.id_comp φ)).trans (h _ hm))
    rw [← r₂, ← gs_pull _ φ z V hm, gs_stalkMap _ z _ hm, e₀, map_zero] at e
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, CommRingCat.hom_id, RingHom.id_apply] at e
    rw [← e, cst, map_zero, gs_zero _ z ⊤ trivial]
  obtain ⟨⟨_, s, hs, rfl⟩, e⟩ := (IsLocalization.map_eq_zero_iff (Sg.map alg) C y).1 z₀
  refine ⟨s, hs, fun x hx => ?_⟩
  have := congrArg (gs (𝟙 X) x V) e
  rw [gs_mul _ x V hx, gs_zero _ x V hx] at this
  exact (congrArg₂ (· * ·) ((gs_constFn p V (𝟙 X) x hx s).trans (by rw [Category.id_comp])).symm rfl).trans this
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
