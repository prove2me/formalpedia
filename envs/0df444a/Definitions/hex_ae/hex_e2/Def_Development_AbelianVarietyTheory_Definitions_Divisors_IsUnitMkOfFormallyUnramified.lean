-- Prove2me | Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
-- name    : Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T09:28:49.034973+00:00
-- url     : https://prove2.me/theorems/aee2e6df-5004-401a-b65b-46ade69fe785
-- title:
--   Is Unit Mk Of Formally Unramified
-- statement:
--   Definitions and structural lemmas for Is Unit Mk Of Formally Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/IsUnitMkOfFormallyUnramified.lean

import Mathlib
import Definitions.hex_3e.hex_65.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FlatBCSec
import Definitions.hex_d7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_BijectiveSmulChartSec
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_02.hex_63.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsAlgHomOfIsBaseChange
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_44.hex_4b.Thm_GlobalTheory_TangentOrigin_evalPt_res
import Theorems.hex_b6.hex_83.Thm_GlobalTheory_TopForm_IsFreeGen_formMap
import Theorems.hex_20.hex_c5.Thm_GlobalTheory_TopForm_IsFreeGen_repr_smul
import Theorems.hex_43.hex_f5.Thm_GlobalTheory_TopForm_dForm_eq_det_smul
import Theorems.hex_1a.hex_5e.Thm_GlobalTheory_TopForm_exists_isFreeGen
import Theorems.hex_bb.hex_5a.Thm_GlobalTheory_TopForm_formMap_dForm
import Theorems.hex_80.hex_3f.Thm_GlobalTheory_TopForm_formMap_formMap
import Theorems.hex_90.hex_1c.Thm_GlobalTheory_TopForm_formMap_of_eq_id
import Theorems.hex_18.hex_dd.Thm_GlobalTheory_TopForm_map_dForm_mul_sub_mem
import Theorems.hex_04.hex_f6.Thm_GlobalTheory_altRestrictScalars_apply
import Theorems.hex_1f.hex_47.Thm_GlobalTheory_jacAlt_apply
import Theorems.hex_16.hex_c6.Thm_GlobalTheory_jac_mul
import Theorems.hex_91.hex_01.Thm_GlobalTheory_map_jac
import Theorems.hex_ac.hex_86.Thm_P2M_GlobalTheory_TopForm_isFreeGen__Multi_52fc91f67394
import Theorems.hex_9a.hex_c6.Thm_P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
import Theorems.hex_47.hex_57.Thm_P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_fe.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_compat
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_inv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.TopForm.formMap_dForm
attribute [local simp] GlobalTheory.altRestrictScalars_apply
attribute [local simp] GlobalTheory.jacAlt_apply
attribute [local simp] P2M_GlobalTheory_exteriorPowerMapOver__Multi_e236a206a98b
attribute [local simp] P2M_GlobalTheory_wedgeContract__Multi_3b1ba66efe15


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
namespace GlobalTheory
namespace TopForm
open LB
variable {k : Type} [CommRing k] {Y : Scheme.{0}} {p : Y ⟶ Sp k} {D : ℕ}
variable (p) in

theorem resG_comp_algX {U V : Y.Opens} (h : V ≤ U) : (resG Y h).comp (algX p U) = algX p V := by
  ext a
  simp only [algX, RingHom.comp_apply, resG]
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp]
  exact congrArg (fun φ : Γ(Sp k, ⊤) ⟶ Γ(Y, V) => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a))
    (Scheme.Hom.appLE_map p _ (homOfLE h).op)
variable (p D) in

abbrev FormsOn (U : Y.Opens) : Type := Forms (algX p U) D
variable (p) in

abbrev dOn {U : Y.Opens} (f : Fin D → Γ(Y, U)) : FormsOn p D U := dForm (algX p U) f
def resForm {U V : Y.Opens} (h : V ≤ U) : FormsOn p D U →ₛₗ[resG Y h] FormsOn p D V :=
  formMap D (resG Y h) (resG_comp_algX p h)
@[simp] theorem resForm_dOn {U V : Y.Opens} (h : V ≤ U) (f : Fin D → Γ(Y, U)) :
    resForm h (dOn p f) = dOn p fun i => resG Y h (f i) := formMap_dForm _ _ f
@[simp] theorem resForm_resForm {U V W : Y.Opens} (h₁ : V ≤ U) (h₂ : W ≤ V) (η : FormsOn p D U) :
    resForm h₂ (resForm h₁ η) = resForm (h₂.trans h₁) η := formMap_formMap (resG Y h₁) (resG Y h₂) (resG Y (h₂.trans h₁))
    (by rw [resG, resG, resG, ← CommRingCat.hom_comp, ← Functor.map_comp]; rfl)
    (resG_comp_algX p h₁) (resG_comp_algX p h₂) (resG_comp_algX p _) η
@[simp] theorem resForm_self {U : Y.Opens} (h : U ≤ U) (η : FormsOn p D U) : resForm h η = η := by
  refine formMap_of_eq_id (resG Y h) ?_ (resG_comp_algX p h) η
  ext a
  simp [resG]
theorem resForm_smul {U V : Y.Opens} (h : V ≤ U) (a : Γ(Y, U)) (η : FormsOn p D U) :
    resForm h (a • η) = resG Y h a • resForm h η := LinearMap.map_smulₛₗ _ _ _
theorem etale_resG {U V : Y.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (h : V ≤ U) :
    (resG Y h).Etale := by
  have := Scheme.Hom.etale_appLE (𝟙 Y) hU hV (show V ≤ (𝟙 Y) ⁻¹ᵁ U from h)
  simp only [Scheme.Hom.appLE, Scheme.Hom.id_app] at this
  exact this
theorem le_preimage_inf {T : Scheme.{0}} {y : T ⟶ Y} {U U' : Y.Opens} {W : T.Opens}
    (h : W ≤ y ⁻¹ᵁ U) (h' : W ≤ y ⁻¹ᵁ U') : W ≤ y ⁻¹ᵁ (U ⊓ U') := fun _ hx => ⟨h hx, h' hx⟩
theorem le_iSup_affine (V : Y.Opens) :
    V ≤ ⨆ W : {W : Y.Opens // IsAffineOpen W ∧ W ≤ V}, W.1 := by
  intro x hx
  obtain ⟨_, ⟨W, hW, rfl⟩, hxW, hWV⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open hx V.2
  exact Opens.mem_iSup.2 ⟨⟨W, hW, hWV⟩, hxW⟩
theorem fun_ext_affine {V : Y.Opens} {a b : Γ(Y, V)}
    (h : ∀ W : Y.Opens, IsAffineOpen W → ∀ hW : W ≤ V, resG Y hW a = resG Y hW b) : a = b := Y.sheaf.eq_of_locally_eq' (fun W : {W : Y.Opens // IsAffineOpen W ∧ W ≤ V} => W.1) V
    (fun W => homOfLE W.2.2) (le_iSup_affine V) a b fun W => h W.1 W.2.1 W.2.2
structure IsFrame {U : Y.Opens} (ω : FormsOn p D U) : Prop where

  affine : IsAffineOpen U

  gen : IsFreeGen Γ(Y, U) ω
namespace IsFrame
variable {U U' U'' V W : Y.Opens} {ω : FormsOn p D U} {ω' : FormsOn p D U'} {ω'' : FormsOn p D U''}
theorem res (hω : IsFrame ω) (hW : IsAffineOpen W) (h : W ≤ U) : IsFrame (resForm h ω) := ⟨hW, IsFreeGen.formMap (etale_resG hω.affine hW h) _ hω.gen⟩
theorem resG_resG_divisors {U V W : Y.Opens} (h : V ≤ U) (h' : W ≤ V) (a : Γ(Y, U)) :
    resG Y h' (resG Y h a) = resG Y (h'.trans h) a := by
  change (Y.presheaf.map (homOfLE h).op ≫ Y.presheaf.map (homOfLE h').op).hom a = _
  rw [← Functor.map_comp]
  rfl
theorem exists_coeff (hω : IsFrame ω) (h : V ≤ U) (η : FormsOn p D V) :
    ∃ c : Γ(Y, V), ∀ W : Y.Opens, IsAffineOpen W → ∀ hW : W ≤ V,
      resForm hW η = resG Y hW c • resForm (hW.trans h) ω := by
  let I := {W : Y.Opens // IsAffineOpen W ∧ W ≤ V}
  let sf : ∀ W : I, Γ(Y, W.1) := fun W => (hω.res W.2.1 (W.2.2.trans h)).gen.repr (resForm W.2.2 η)
  have hsf : ∀ W : I, sf W • resForm (W.2.2.trans h) ω = resForm W.2.2 η := fun W =>
    (hω.res W.2.1 (W.2.2.trans h)).gen.repr_smul _
  have key : ∀ (W : I) (W' : Y.Opens) (e : W' ≤ W.1),
      resG Y e (sf W) • resForm ((e.trans W.2.2).trans h) ω = resForm (e.trans W.2.2) η := by
    intro W W' e
    rw [← resForm_resForm W.2.2 e, ← hsf W, resForm_smul, resForm_resForm]
  obtain ⟨c, hc, -⟩ := Y.sheaf.existsUnique_gluing' (fun W : I => W.1) V (fun W => homOfLE W.2.2)
    (le_iSup_affine V) sf (by
      intro W₁ W₂
      refine fun_ext_affine fun W' hW' e => ?_
      change resG Y e (resG Y inf_le_left (sf W₁)) = resG Y e (resG Y inf_le_right (sf W₂))
      rw [resG_resG_divisors, resG_resG_divisors]
      exact (hω.res hW' _).gen.1 ((key W₁ W' (e.trans inf_le_left)).trans (key W₂ W' (e.trans inf_le_right)).symm))
  refine ⟨c, fun W hW e => ?_⟩
  rw [show resG Y e c = sf ⟨W, hW, e⟩ from hc ⟨W, hW, e⟩]
  exact (hsf ⟨W, hW, e⟩).symm
theorem coeff_unique (hω : IsFrame ω) (h : V ≤ U) {η : FormsOn p D V} {c c' : Γ(Y, V)}
    (hc : ∀ W : Y.Opens, IsAffineOpen W → ∀ hW : W ≤ V,
      resForm hW η = resG Y hW c • resForm (hW.trans h) ω)
    (hc' : ∀ W : Y.Opens, IsAffineOpen W → ∀ hW : W ≤ V,
      resForm hW η = resG Y hW c' • resForm (hW.trans h) ω) : c = c' := fun_ext_affine fun W hW e => (hω.res hW (e.trans h)).gen.1 ((hc W hW e).symm.trans (hc' W hW e))
def coeff (hω : IsFrame ω) (h : V ≤ U) : FormsOn p D V →ₗ[Γ(Y, V)] Γ(Y, V) where
  toFun η := (hω.exists_coeff h η).choose
  map_add' η η' := hω.coeff_unique h (hω.exists_coeff h _).choose_spec fun W hW e => by
    rw [map_add, map_add, add_smul, ← (hω.exists_coeff h η).choose_spec W hW e,
      ← (hω.exists_coeff h η').choose_spec W hW e]
  map_smul' a η := hω.coeff_unique h (hω.exists_coeff h _).choose_spec fun W hW e => by
    rw [resForm_smul, RingHom.id_apply, smul_eq_mul, map_mul, mul_smul,
      ← (hω.exists_coeff h η).choose_spec W hW e]
theorem resForm_eq_coeff_smul (hω : IsFrame ω) (h : V ≤ U) (η : FormsOn p D V)
    (hW : IsAffineOpen W) (e : W ≤ V) :
    resForm e η = resG Y e (hω.coeff h η) • resForm (e.trans h) ω := (hω.exists_coeff h η).choose_spec W hW e
theorem coeff_eq_iff (hω : IsFrame ω) (h : V ≤ U) {η : FormsOn p D V} {c : Γ(Y, V)} :
    hω.coeff h η = c ↔ ∀ W : Y.Opens, IsAffineOpen W → ∀ hW : W ≤ V,
      resForm hW η = resG Y hW c • resForm (hW.trans h) ω := ⟨by rintro rfl; exact fun W hW e => hω.resForm_eq_coeff_smul h η hW e,
    fun hc => hω.coeff_unique h (fun W hW e => hω.resForm_eq_coeff_smul h η hW e) hc⟩
theorem coeff_smul_resForm (hω : IsFrame ω) (hV : IsAffineOpen V) (h : V ≤ U)
    (η : FormsOn p D V) : hω.coeff h η • resForm h ω = η := by
  have e := hω.resForm_eq_coeff_smul h η hV le_rfl
  rw [resForm_self, resG_self] at e
  exact e.symm
@[simp] theorem resG_coeff (hω : IsFrame ω) (h : V ≤ U) (e : W ≤ V) (η : FormsOn p D V) :
    resG Y e (hω.coeff h η) = hω.coeff (e.trans h) (resForm e η) := by
  refine ((hω.coeff_eq_iff _).2 fun W' hW' e' => ?_).symm
  rw [resForm_resForm, hω.resForm_eq_coeff_smul h η hW' (e'.trans e), resG_resG]
@[simp] theorem coeff_self (hω : IsFrame ω) (h : V ≤ U) : hω.coeff h (resForm h ω) = 1 := by
  rw [hω.coeff_eq_iff]
  intro W hW e
  rw [map_one, one_smul, resForm_resForm]
theorem coeff_eq_of_eq_smul (hω : IsFrame ω) (h : V ≤ U) {η : FormsOn p D V} {c : Γ(Y, V)}
    (e : η = c • resForm h ω) : hω.coeff h η = c := by
  subst e
  exact (hω.coeff_eq_iff h).2 fun W hW e' => by rw [resForm_smul, resForm_resForm]
theorem coeff_change (hω : IsFrame ω) (hω' : IsFrame ω') (h : V ≤ U) (h' : V ≤ U')
    (η : FormsOn p D V) : hω.coeff h η = hω.coeff h (resForm h' ω') * hω'.coeff h' η := by
  refine (hω.coeff_eq_iff h).2 fun W hW e => ?_
  rw [hω'.resForm_eq_coeff_smul h' η hW e, ← resForm_resForm h' e, hω.resForm_eq_coeff_smul h _ hW e,
    smul_smul, map_mul]
  congr 1
  exact mul_comm _ _
def ratio (hω : IsFrame ω) (hω' : IsFrame ω') : Γ(Y, U ⊓ U')ˣ where
  val := hω.coeff inf_le_left (resForm inf_le_right ω')
  inv := hω'.coeff inf_le_right (resForm inf_le_left ω)
  val_inv := by rw [← coeff_change, coeff_self]
  inv_val := by rw [← coeff_change, coeff_self]
theorem resG_ratio (hω : IsFrame ω) (hω' : IsFrame ω') (h : V ≤ U ⊓ U') :
    resG Y h (hω.ratio hω' : Γ(Y, U ⊓ U')) =
      hω.coeff (h.trans inf_le_left) (resForm (h.trans inf_le_right) ω') := by
  change resG Y h (hω.coeff inf_le_left (resForm inf_le_right ω')) = _
  rw [hω.resG_coeff inf_le_left h, resForm_resForm]
theorem resForm_eq_ratio_smul (hω : IsFrame ω) (hω' : IsFrame ω') (hW : IsAffineOpen W)
    (h : W ≤ U) (h' : W ≤ U') :
    resForm h' ω' = resG Y (le_inf h h') (hω.ratio hω' : Γ(Y, U ⊓ U')) • resForm h ω := by
  rw [hω.resG_ratio hω' (le_inf h h')]
  exact (hω.coeff_smul_resForm hW h _).symm
theorem res_ratio_self (hω : IsFrame ω) (h : V ≤ U ⊓ U) : Semi.res h (hω.ratio hω) = 1 := Units.ext (by rw [val_res, hω.resG_ratio hω h]; exact hω.coeff_self _)
theorem res_ratio_mul (hω : IsFrame ω) (hω' : IsFrame ω') (hω'' : IsFrame ω'')
    (h₁ : V ≤ U ⊓ U') (h₂ : V ≤ U' ⊓ U'') (h₃ : V ≤ U ⊓ U'') :
    Semi.res h₁ (hω.ratio hω') * Semi.res h₂ (hω'.ratio hω'') = Semi.res h₃ (hω.ratio hω'') := Units.ext (by
  rw [Units.val_mul, val_res, val_res, val_res, hω.resG_ratio hω' h₁, hω'.resG_ratio hω'' h₂,
    hω.resG_ratio hω'' h₃]
  exact (hω.coeff_change hω' _ _ _).symm)
end IsFrame
variable (p D) in

theorem exists_isFrame [SmoothOfRelativeDimension D p] (x : Y) :
    ∃ (U : Y.Opens) (ω : FormsOn p D U), x ∈ U ∧ IsFrame ω := by
  obtain ⟨U, hU, V, hV, hx, e, hs⟩ :=
    SmoothOfRelativeDimension.exists_isStandardSmoothOfRelativeDimension (n := D) (f := p) x
  have h0 : (resG (Sp k) (le_top : U ≤ ⊤)).IsStandardSmoothOfRelativeDimension 0 :=
    RingHom.etale_iff_isStandardSmoothOfRelativeDimension_zero.1 (etale_resG (isAffineOpen_top _) hU le_top)
  have h1 := (hs.comp h0).comp (RingHom.IsStandardSmoothOfRelativeDimension.equiv
    (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv)
  simp only [add_zero] at h1
  have e1 : algX p V = ((p.appLE U V e).hom.comp (resG (Sp k) (le_top : U ≤ ⊤))).comp
      (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.toRingHom := by
    ext a
    exact congrArg (fun φ : Γ(Sp k, ⊤) ⟶ Γ(Y, V) => φ.hom ((Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom a))
      (Scheme.Hom.map_appLE p e (homOfLE le_top).op).symm
  obtain ⟨ω, hω⟩ := exists_isFreeGen (e1 ▸ h1)
  exact ⟨V, ω, hx, hV, hω⟩
end TopForm
open TopForm LB CechPic TangentOrigin
variable {k : Type} [CommRing k] {Y : Scheme.{0}}
structure CanonLB (p : Y ⟶ Sp k) (D : ℕ) [SmoothOfRelativeDimension D p] where

  bundle : LB Y

  isLB : bundle.IsLB

  affine : ∀ i, IsAffineOpen (bundle.U i)

  om : ∀ i, FormsOn p D (bundle.U i)

  gen : ∀ i, IsFreeGen Γ(Y, bundle.U i) (om i)

  trans : ∀ i j (W : Y.Opens), IsAffineOpen W → ∀ (hi : W ≤ bundle.U i) (hj : W ≤ bundle.U j),
    resForm hj (om j) =
      resG Y (le_inf hi hj) (bundle.g i j : Γ(Y, bundle.U i ⊓ bundle.U j)) • resForm hi (om i)
namespace CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p]
def ofFrames {ι : Type} (U : ι → Y.Opens) (ω : ∀ i, FormsOn p D (U i)) (h : ∀ i, IsFrame (ω i))
    (hU : ⨆ i, U i = ⊤) : CanonLB p D where
  bundle := ⟨ι, U, fun i j => (h i).ratio (h j)⟩
  isLB := ⟨hU, fun i => (h i).res_ratio_self _,
    fun i j l => (h i).res_ratio_mul (h j) (h l) _ _ _⟩
  affine i := (h i).affine
  om := ω
  gen i := (h i).gen
  trans i j _ hW hi hj := (h i).resForm_eq_ratio_smul (h j) hW hi hj
variable (p D) in

def all : CanonLB p D :=
  ofFrames (ι := Σ U : Y.Opens, {ω : FormsOn p D U // IsFrame ω}) (fun a => a.1) (fun a => a.2.1)
    (fun a => a.2.2) (eq_top_iff.2 fun x _ => by
      obtain ⟨U, ω, hx, hω⟩ := exists_isFrame p D x
      exact Opens.mem_iSup.2 ⟨⟨U, ω, hω⟩, hx⟩)
instance nonempty : Nonempty (CanonLB p D) := ⟨all p D⟩
variable (K K' : CanonLB p D) {V W : Y.Opens}
theorem isFrame (i : K.bundle.ι) : IsFrame (K.om i) := ⟨K.affine i, K.gen i⟩
theorem g_eq_ratio (i j : K.bundle.ι) : K.bundle.g i j = (K.isFrame i).ratio (K.isFrame j) := Units.ext (fun_ext_affine fun W _ e => by
  rw [(K.isFrame i).resG_ratio (K.isFrame j) e]
  exact ((K.isFrame i).coeff_eq_of_eq_smul _ (K.trans i j W ‹_› _ _)).symm)
def coeff (i : K.bundle.ι) (h : V ≤ K.bundle.U i) : FormsOn p D V →ₗ[Γ(Y, V)] Γ(Y, V) :=
  (K.isFrame i).coeff h
@[simp] theorem resG_coeff (i : K.bundle.ι) (h : V ≤ K.bundle.U i) (e : W ≤ V)
    (η : FormsOn p D V) : resG Y e (K.coeff i h η) = K.coeff i (e.trans h) (resForm e η) := (K.isFrame i).resG_coeff h e η
@[simp] theorem coeff_om (i : K.bundle.ι) (h : V ≤ K.bundle.U i) :
    K.coeff i h (resForm h (K.om i)) = 1 := (K.isFrame i).coeff_self h
theorem coeff_change (i j : K.bundle.ι) (hi : V ≤ K.bundle.U i) (hj : V ≤ K.bundle.U j)
    (η : FormsOn p D V) : K.coeff i hi η =
      resG Y (le_inf hi hj) (K.bundle.g i j : Γ(Y, K.bundle.U i ⊓ K.bundle.U j)) *
        K.coeff j hj η := by
  change (K.isFrame i).coeff hi η = _ * (K.isFrame j).coeff hj η
  rw [(K.isFrame i).coeff_change (K.isFrame j) hi hj η, K.g_eq_ratio, (K.isFrame i).resG_ratio (K.isFrame j) (le_inf hi hj)]
def toSec (V : Y.Opens) : FormsOn p D V →ₗ[Γ(Y, V)] Γ(toMod K.bundle, V) where
  toFun η := mkSec (fun i => K.coeff i inf_le_right (resForm inf_le_left η)) fun i j => by
    simp only [resG_coeff, resForm_resForm]
    exact K.coeff_change i j _ _ _
  map_add' η η' := sec_ext fun i => by
    simp only [coord_mkSec, coord_add, map_add]
    rfl
  map_smul' a η := sec_ext fun i => by
    simp only [coord_mkSec, coord_smul, resForm_smul, map_smul, smul_eq_mul, RingHom.id_apply]
    rfl
@[simp] theorem coord_toSec (η : FormsOn p D V) (i : K.bundle.ι) :
    coord (K.toSec V η) i = K.coeff i inf_le_right (resForm inf_le_left η) := rfl
def iso : LB.Iso K.bundle K'.bundle := ⟨fun a => (K'.isFrame a.1).ratio (K.isFrame a.2)⟩
theorem units_eq_mul_inv_mul_of_mul_eq {R : Type*} [CommRing R] (x g h y : Rˣ) (e : (x : R) * h = g * y) :
    x = g * h⁻¹ * y := by
  ext
  simp only [Units.val_mul]
  linear_combination (↑h⁻¹ : R) * e - (x : R) * (Units.inv_mul h)
theorem frame_ratio_res_mul_g_eq_g_mul_ratio_res (K K' : CanonLB p D) (a1 b1 : K'.bundle.ι) (a2 b2 : K.bundle.ι) {O : Y.Opens}
    (hO₁ : O ≤ K'.bundle.U a1 ⊓ K.bundle.U a2) (hO₂ : O ≤ K.bundle.U a2 ⊓ K.bundle.U b2)
    (hO₃ : O ≤ K'.bundle.U a1 ⊓ K'.bundle.U b1) (hO₄ : O ≤ K'.bundle.U b1 ⊓ K.bundle.U b2) :
    (res hO₁ ((K'.isFrame a1).ratio (K.isFrame a2)) : Γ(Y, O)) * (res hO₂ (K.bundle.g a2 b2) : Γ(Y, O)) =
      (res hO₃ (K'.bundle.g a1 b1) : Γ(Y, O)) * (res hO₄ ((K'.isFrame b1).ratio (K.isFrame b2)) : Γ(Y, O)) := by
  simp only [val_res, g_eq_ratio, IsFrame.resG_ratio]
  rw [← (K'.isFrame a1).coeff_change (K.isFrame a2), ← (K'.isFrame a1).coeff_change (K'.isFrame b1)]
theorem iso_isGen : (K.iso K').IsGen := by
  unfold LB.Gen.IsGen
  rintro ⟨a1, a2⟩ ⟨b1, b2⟩
  dsimp only [LB.div]
  refine units_eq_mul_inv_mul_of_mul_eq _ _ _ _ ?_
  exact frame_ratio_res_mul_g_eq_g_mul_ratio_res K K' a1 b1 a2 b2 _ _ _ _
def jacobian (i : K.bundle.ι) (h : V ≤ K.bundle.U i) (f : Fin D → Γ(Y, V)) : Γ(Y, V) :=
  K.coeff i h (dOn p f)
@[simp] theorem resG_jacobian (i : K.bundle.ι) (h : V ≤ K.bundle.U i) (e : W ≤ V)
    (f : Fin D → Γ(Y, V)) :
    resG Y e (K.jacobian i h f) = K.jacobian i (e.trans h) fun a => resG Y e (f a) := by
  change resG Y e (K.coeff i h (dOn p f)) = K.coeff i (e.trans h) (dOn p _)
  rw [K.resG_coeff, resForm_dOn]
theorem jacobian_change (i j : K.bundle.ι) (hi : V ≤ K.bundle.U i) (hj : V ≤ K.bundle.U j)
    (f : Fin D → Γ(Y, V)) : K.jacobian i hi f =
      resG Y (le_inf hi hj) (K.bundle.g i j : Γ(Y, K.bundle.U i ⊓ K.bundle.U j)) *
        K.jacobian j hj f := K.coeff_change i j hi hj (dOn p f)
theorem jacobian_mul_sub_mem (i : K.bundle.ι) (h : V ≤ K.bundle.U i) (I : Ideal Γ(Y, V))
    (u : Γ(Y, V)) (f : Fin D → Γ(Y, V)) (hf : ∀ a, f a ∈ I) :
    K.jacobian i h (fun a => u * f a) - u ^ D * K.jacobian i h f ∈ I := map_dForm_mul_sub_mem (K.coeff i h) I u f hf
theorem jacobian_eq_det_mul (i : K.bundle.ι) (h : V ≤ K.bundle.U i) (f x : Fin D → Γ(Y, V))
    (m : Matrix (Fin D) (Fin D) Γ(Y, V))
    (e : ∀ a, dFun (algX p V) (f a) = ∑ b, m a b • dFun (algX p V) (x b)) :
    K.jacobian i h f = m.det * K.jacobian i h x := by
  change K.coeff i h (dForm _ f) = m.det * K.coeff i h (dForm _ x)
  rw [dForm_eq_det_smul f x m e, map_smul, smul_eq_mul]
end CanonLB
namespace LB
variable {L : LB Y} {T : Scheme.{0}}
def VanishesAlong (s : LB.Sec L) (y : T ⟶ Y) : Prop := ∀ j, (y.app (L.U j)).hom (s.f j) = 0
theorem VanishesAlong.appLE_resG {s : LB.Sec L} {y : T ⟶ Y} (hs : VanishesAlong s y) (j : L.ι)
    {V : Y.Opens} (h : V ≤ L.U j) {W : T.Opens} (e : W ≤ y ⁻¹ᵁ V) :
    (y.appLE V W e).hom (resG Y h (s.f j)) = 0 := by
  change (Y.presheaf.map (homOfLE h).op ≫ y.appLE V W e).hom (s.f j) = 0
  rw [Scheme.Hom.map_appLE, Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, hs j, map_zero]
theorem vanishesAlong_iff_evalPt {R : Type} [CommRing R] (s : LB.Sec L) (y : Sp R ⟶ Y) (j : L.ι)
    (h : ⊤ ≤ y ⁻¹ᵁ L.U j) : VanishesAlong s y ↔ evalPt y _ h (s.f j) = 0 := by
  constructor
  · intro hs
    change ((y.app (L.U j) ≫ (Sp R).presheaf.map (homOfLE h).op) ≫
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom).hom (s.f j) = 0
    simp only [CommRingCat.hom_comp, RingHom.comp_apply, hs j, map_zero]
  · intro h0 j'
    have hA : (y.appLE (L.U j) ⊤ h).hom (s.f j) = 0 := by
      have e0 := h0
      unfold evalPt at e0
      rw [CommRingCat.hom_comp, RingHom.comp_apply] at e0
      exact (Scheme.ΓSpecIso (CommRingCat.of R)).commRingCatIsoToRingEquiv.injective (e0.trans (map_zero _).symm)
    have hO' : y ⁻¹ᵁ L.U j' ≤ y ⁻¹ᵁ (L.U j' ⊓ L.U j) := le_preimage_inf le_rfl (le_top.trans h)
    have e2 : (y.appLE (L.U j' ⊓ L.U j) (y ⁻¹ᵁ L.U j') hO').hom (resG Y inf_le_right (s.f j)) = 0 := by
      change (Y.presheaf.map (homOfLE inf_le_right).op ≫ y.appLE (L.U j' ⊓ L.U j) (y ⁻¹ᵁ L.U j') hO').hom
        (s.f j) = 0
      rw [Scheme.Hom.map_appLE, ← Scheme.Hom.appLE_map y h (homOfLE le_top).op, CommRingCat.hom_comp,
        RingHom.comp_apply, hA, map_zero]
    have e1 : (y.appLE (L.U j') (y ⁻¹ᵁ L.U j') le_rfl).hom (s.f j') =
        (y.appLE (L.U j' ⊓ L.U j) (y ⁻¹ᵁ L.U j') hO').hom (resG Y inf_le_left (s.f j')) := by
      change _ = (Y.presheaf.map (homOfLE inf_le_left).op ≫ y.appLE (L.U j' ⊓ L.U j) (y ⁻¹ᵁ L.U j') hO').hom
        (s.f j')
      rw [Scheme.Hom.map_appLE]
    rw [Scheme.Hom.app_eq_appLE, e1, sec_rel s j' j inf_le_left inf_le_right le_rfl, map_mul, e2, mul_zero]
theorem lbPow_U_le (n : ℕ) (j : (lbPow L n).ι) : (lbPow L n).U j ≤ L.U (j PUnit.unit) := by
  intro x hx
  exact Set.mem_iInter.1 hx PUnit.unit
theorem lbPow_g_res_eq_pow (L : LB Y) (n : ℕ) (j j' : (lbPow L n).ι) {W : Y.Opens}
    (h : W ≤ (lbPow L n).U j ⊓ (lbPow L n).U j') (h₂ : W ≤ L.U (j PUnit.unit) ⊓ L.U (j' PUnit.unit)) :
    resG Y h ((lbPow L n).g j j').val = resG Y h₂ (L.g (j PUnit.unit) (j' PUnit.unit)).val ^ n := by
  change resG Y h ((∏ k : PUnit, (res _ ((pullU (𝟙 Y) _) (L.g (j k) (j' k)))) ^ (n : ℤ) :
    Γ(Y, (lbPow L n).U j ⊓ (lbPow L n).U j')ˣ) : Γ(Y, _)) = _
  simp only [Fintype.prod_unique, zpow_natCast, Units.val_pow_eq_pow_val, map_pow, pullU, Scheme.Hom.id_app]
  congr 1
  exact resG_resG _ _ _
theorem resG_tens_lbPow_g (M : LB Y) (n : ℕ) (a b : (tens M (lbPow L n)).ι) {W : Y.Opens}
    (h : W ≤ (tens M (lbPow L n)).U a ⊓ (tens M (lbPow L n)).U b)
    (h₁ : W ≤ M.U a.1 ⊓ M.U b.1) (h₂ : W ≤ L.U (a.2 PUnit.unit) ⊓ L.U (b.2 PUnit.unit)) :
    resG Y h ((tens M (lbPow L n)).g a b).val =
      resG Y h₁ (M.g a.1 b.1).val * resG Y h₂ (L.g (a.2 PUnit.unit) (b.2 PUnit.unit)).val ^ n := by
  rw [show ((tens M (lbPow L n)).g a b).val =
      resG Y (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)) (M.g a.1 b.1).val *
        resG Y (le_inf (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right))
          ((lbPow L n).g a.2 b.2).val from rfl]
  exact (map_mul (resG Y h) _ _).trans (congrArg₂ (· * ·) (resG_resG _ _ _)
    ((resG_resG _ _ _).trans (lbPow_g_res_eq_pow L n a.2 b.2 _ h₂)))
end LB
namespace CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K K' : CanonLB p D) {L : LB Y}
  {V W : Y.Opens}
abbrev adj (L : LB Y) (n : ℕ) : LB Y := tens K.bundle (lbPow L n)
def jacFun (s : Fin D → LB.Sec L) (i : K.bundle.ι) (j : L.ι) : Γ(Y, K.bundle.U i ⊓ L.U j) :=
  K.jacobian i inf_le_left fun a => resG Y inf_le_right ((s a).f j)
theorem resG_jacFun (s : Fin D → LB.Sec L) (i : K.bundle.ι) (j : L.ι)
    (h : V ≤ K.bundle.U i ⊓ L.U j) : resG Y h (K.jacFun s i j) =
      K.jacobian i (h.trans inf_le_left) fun a => resG Y (h.trans inf_le_right) ((s a).f j) := by
  unfold jacFun
  rw [K.resG_jacobian]
  simp only [resG_resG]
theorem jacFun_change_sub_mem (s : Fin D → LB.Sec L) (i i' : K.bundle.ι) (j j' : L.ι)
    (h : V ≤ K.bundle.U i ⊓ L.U j) (h' : V ≤ K.bundle.U i' ⊓ L.U j')
    (h₁ : V ≤ K.bundle.U i ⊓ K.bundle.U i') (h₂ : V ≤ L.U j ⊓ L.U j') (I : Ideal Γ(Y, V))
    (hI : ∀ a, resG Y (h'.trans inf_le_right) ((s a).f j') ∈ I) :
    resG Y h (K.jacFun s i j) - resG Y h₁ (K.bundle.g i i').val * resG Y h₂ (L.g j j').val ^ D *
      resG Y h' (K.jacFun s i' j') ∈ I := by
  have hF : (fun a => resG Y (h.trans inf_le_right) ((s a).f j)) =
      fun a => resG Y h₂ (L.g j j').val * resG Y (h'.trans inf_le_right) ((s a).f j') :=
    funext fun a => sec_rel (s a) _ _ _ _ h₂
  rw [K.resG_jacFun, K.resG_jacFun, hF]
  have h3 := K.jacobian_mul_sub_mem i (h.trans inf_le_left) I (resG Y h₂ (L.g j j').val) _ hI
  rw [K.jacobian_change i i' (h.trans inf_le_left) (h'.trans inf_le_left)
    (fun a => resG Y (h'.trans inf_le_right) ((s a).f j'))] at h3
  convert h3 using 2
  ring
theorem map_jacFun_change {R : Type*} [CommRing R] (s : Fin D → LB.Sec L) (i i' : K.bundle.ι)
    (j j' : L.ι) (h : V ≤ K.bundle.U i ⊓ L.U j) (h' : V ≤ K.bundle.U i' ⊓ L.U j')
    (h₁ : V ≤ K.bundle.U i ⊓ K.bundle.U i') (h₂ : V ≤ L.U j ⊓ L.U j') (ψ : Γ(Y, V) →+* R)
    (hψ : ∀ a, ψ (resG Y (h'.trans inf_le_right) ((s a).f j')) = 0) :
    ψ (resG Y h (K.jacFun s i j)) =
      ψ (resG Y h₁ (K.bundle.g i i').val) * ψ (resG Y h₂ (L.g j j').val) ^ D *
        ψ (resG Y h' (K.jacFun s i' j')) := by
  have := K.jacFun_change_sub_mem s i i' j j' h h' h₁ h₂ (RingHom.ker ψ) fun a => RingHom.mem_ker.2 (hψ a)
  rw [RingHom.mem_ker, map_sub, sub_eq_zero, map_mul, map_mul, map_pow] at this
  exact this
theorem adj_U_le (n : ℕ) (a : (K.adj L n).ι) :
    (K.adj L n).U a ≤ K.bundle.U a.1 ⊓ L.U (a.2 PUnit.unit) := le_inf inf_le_left (inf_le_right.trans (lbPow_U_le n a.2))
def dSec {T : Scheme.{0}} (s : Fin D → LB.Sec L) (y : T ⟶ Y) (hs : ∀ a, VanishesAlong (s a) y) :
    LB.Sec ((K.adj L D).pull y) where
  f c := (y.appLE _ _ ((pull_U_le y c).trans (y.preimage_mono (K.adj_U_le D (c PUnit.unit))))).hom
    (K.jacFun s (c PUnit.unit).1 ((c PUnit.unit).2 PUnit.unit))
  compat c c' := by
    have e : ((K.adj L D).pull y).U c ⊓ ((K.adj L D).pull y).U c' ≤
        y ⁻¹ᵁ ((K.adj L D).U (c PUnit.unit) ⊓ (K.adj L D).U (c' PUnit.unit)) :=
      inf_le_inf (pull_U_le y c) (pull_U_le y c')
    have l := K.adj_U_le D (c PUnit.unit)
    have l' := K.adj_U_le D (c' PUnit.unit)
    have l₁ := inf_le_inf (l.trans inf_le_left) (l'.trans inf_le_left)
    have l₂ := inf_le_inf (l.trans inf_le_right) (l'.trans inf_le_right)
    have h₁ := K.map_jacFun_change s _ _ _ _ (inf_le_left.trans l) (inf_le_right.trans l') l₁ l₂
      (y.appLE _ _ e).hom fun a => (hs a).appLE_resG _ _ e
    have h₂ := resG_tens_lbPow_g K.bundle D (c PUnit.unit) (c' PUnit.unit) le_rfl l₁ l₂
    have h₃ := resG_pull_g y c c' le_rfl
    rw [resG_self] at h₂ h₃
    rw [← map_pow, ← map_mul, LB.appLE_resG, LB.appLE_resG y (inf_le_right.trans l')] at h₁
    exact (resG_appLE y _ _ _).trans (h₁.trans (congrArg₂ (· * ·)
      ((congrArg (y.appLE _ _ e).hom h₂.symm).trans h₃.symm) (resG_appLE y _ _ _).symm))
section Point
variable {F : Type} [CommRing F]
def jacVal (s : Fin D → LB.Sec L) (y : Sp F ⟶ Y) (i : K.bundle.ι) (j : L.ι)
    (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U i) (hj : ⊤ ≤ y ⁻¹ᵁ L.U j) : F :=
  evalPt y (K.bundle.U i ⊓ L.U j) (le_preimage_inf hi hj) (K.jacFun s i j)
theorem jacVal_eq (s : Fin D → LB.Sec L) (y : Sp F ⟶ Y) (i : K.bundle.ι) (j : L.ι)
    (hi : ⊤ ≤ y ⁻¹ᵁ K.bundle.U i) (hj : ⊤ ≤ y ⁻¹ᵁ L.U j) (h₁ : V ≤ K.bundle.U i) (h₂ : V ≤ L.U j)
    (hy : ⊤ ≤ y ⁻¹ᵁ V) : K.jacVal s y i j hi hj =
      evalPt y V hy (K.jacobian i h₁ fun a => resG Y h₂ ((s a).f j)) := by
  unfold jacVal
  rw [← evalPt_res y (le_inf h₁ h₂) _ hy, K.resG_jacFun]
end Point
end CanonLB
namespace TopForm
variable {p : Y ⟶ Sp k} {D : ℕ} {U V : Y.Opens}
variable (p) in

def jacOn (f : Fin (D + 1) → Γ(Y, U)) : FormsOn p D U := letI := (algX p U).toAlgebra; jac k f
@[simp] theorem resForm_jacOn (h : V ≤ U) (f : Fin (D + 1) → Γ(Y, U)) :
    resForm h (jacOn p f) = jacOn p fun a => resG Y h (f a) := by
  let := (algX p U).toAlgebra
  let := (algX p V).toAlgebra
  let := (resG Y h).toAlgebra
  have : IsScalarTower k Γ(Y, U) Γ(Y, V) := IsScalarTower.of_algebraMap_eq' (resG_comp_algX p h).symm
  exact map_jac k Γ(Y, V) f
theorem jacOn_mul (u : Γ(Y, U)) (f : Fin (D + 1) → Γ(Y, U)) :
    jacOn p (fun a => u * f a) = u ^ (D + 1) • jacOn p f := by
  let := (algX p U).toAlgebra
  exact jac_mul k u f
end TopForm
namespace CanonLB
variable {p : Y ⟶ Sp k} {D : ℕ} [SmoothOfRelativeDimension D p] (K : CanonLB p D) {L : LB Y}
  {V : Y.Opens}
def jacSec (s : Fin (D + 1) → LB.Sec L) : LB.Sec (K.adj L (D + 1)) where
  f c := K.coeff c.1 ((K.adj_U_le _ c).trans inf_le_left)
    (jacOn p fun a => resG Y ((K.adj_U_le _ c).trans inf_le_right) ((s a).f (c.2 PUnit.unit)))
  compat c c' := by
    have l := K.adj_U_le _ c
    have l' := K.adj_U_le _ c'
    have l₁ := inf_le_inf (l.trans inf_le_left) (l'.trans inf_le_left)
    have l₂ := inf_le_inf (l.trans inf_le_right) (l'.trans inf_le_right)
    have h₂ := resG_tens_lbPow_g K.bundle (D + 1) c c' le_rfl l₁ l₂
    rw [resG_self] at h₂
    refine (K.resG_coeff _ _ _ _).trans (Eq.trans ?_
      (congrArg₂ (· * ·) h₂.symm (K.resG_coeff _ _ _ _).symm))
    rw [K.coeff_change c.1 c'.1 _ (l₁.trans inf_le_right), mul_assoc, ← smul_eq_mul (_ ^ _),
      ← map_smul, resForm_jacOn, resForm_jacOn, ← jacOn_mul]
    simp only [resG_resG, fun a => sec_rel (s a) _ _ (l₂.trans inf_le_left)
      (l₂.trans inf_le_right) l₂]
end CanonLB
namespace CanonLB
theorem jacobian_inv {p : Y ⟶ Sp k} [SmoothOfRelativeDimension 1 p] (K : CanonLB p 1)
    {V : Y.Opens} (i : K.bundle.ι) (h : V ≤ K.bundle.U i) (x y : Γ(Y, V)) (e : x * y = 1) :
    K.jacobian i h ![y] = -y ^ 2 * K.jacobian i h ![x] := by
  have hd : dFun (algX p V) y = (-y ^ 2) • dFun (algX p V) x := by
    let _ := (algX p V).toAlgebra
    have h1 : KaehlerDifferential.D k Γ(Y, V) (x * y) = 0 := by
      rw [e]
      exact (KaehlerDifferential.D k Γ(Y, V)).map_one_eq_zero
    rw [Derivation.leibniz] at h1
    have h2 := congrArg (y • ·) h1
    simp only [smul_add, smul_smul, smul_zero] at h2
    rw [mul_comm y x, e, one_smul] at h2
    change KaehlerDifferential.D k Γ(Y, V) y = (-y ^ 2) • KaehlerDifferential.D k Γ(Y, V) x
    rw [neg_smul, eq_neg_iff_add_eq_zero, pow_two]
    exact h2
  have hm : ∀ a, dFun (algX p V) (![y] a) =
      ∑ b, (!![-y ^ 2] : Matrix (Fin 1) (Fin 1) Γ(Y, V)) a b • dFun (algX p V) (![x] b) := by
    intro a
    fin_cases a
    simpa using hd
  rw [K.jacobian_eq_det_mul i h ![y] ![x] _ hm, Matrix.det_fin_one_of]
example {p : Y ⟶ Sp k} [SmoothOfRelativeDimension 1 p] (K : CanonLB p 1) (i j : K.bundle.ι)
    (x : Γ(Y, K.bundle.U i)) (y : Γ(Y, K.bundle.U j)) (hx : K.om i = dOn p ![x])
    (hy : K.om j = dOn p ![y])
    (e : resG Y (inf_le_left : K.bundle.U i ⊓ K.bundle.U j ≤ _) x * resG Y inf_le_right y = 1) :
    (K.bundle.g i j).val = -resG Y inf_le_right y ^ 2 := by
  have h₁ := K.jacobian_inv i inf_le_left _ _ e
  have h₂ : K.jacobian i inf_le_left ![resG Y (inf_le_left : _ ⊓ K.bundle.U j ≤ _) x] = 1 := by
    rw [← K.coeff_om i inf_le_left, hx, resForm_dOn, jacobian]
    simp only [Matrix.vec_single_eq_const, Function.const_apply]
  have h₃ : K.jacobian j inf_le_right ![resG Y (inf_le_right : K.bundle.U i ⊓ _ ≤ _) y] = 1 := by
    rw [← K.coeff_om j inf_le_right, hy, resForm_dOn, jacobian]
    simp only [Matrix.vec_single_eq_const, Function.const_apply]
  rwa [K.jacobian_change i j _ inf_le_right, h₂, h₃, mul_one, mul_one, resG_self] at h₁
section AffineSpace
open MvPolynomial
variable (k) (D : ℕ)
abbrev affStr : Sp (MvPolynomial (Fin D) k) ⟶ Sp k := spMap (algebraMap k _)
instance smooth_affStr : SmoothOfRelativeDimension D (affStr k D) := by
  let P₀ : Algebra.Presentation k (MvPolynomial (Fin D) k) (Fin D) Empty :=
    { __ := Algebra.Generators.mvPolynomial k (Fin D)
      relation := Empty.elim
      span_range_relation_eq_ker := by
        rw [Algebra.Generators.ker_mvPolynomial]
        simp }
  let P₁ : Algebra.PreSubmersivePresentation k (MvPolynomial (Fin D) k) (Fin D) Empty :=
    { __ := P₀
      map := Empty.elim
      map_inj := fun a => a.elim }
  let P₂ : Algebra.SubmersivePresentation k (MvPolynomial (Fin D) k) (Fin D) Empty :=
    { __ := P₁
      jacobian_isUnit := by
        rw [Algebra.PreSubmersivePresentation.jacobian_eq_jacobiMatrix_det]
        simp }
  refine (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension D)).2 ?_
  exact RingHom.locally_of RingHom.isStandardSmoothOfRelativeDimension_respectsIso _
    ((RingHom.isStandardSmoothOfRelativeDimension_algebraMap D).2
      (P₂.isStandardSmoothOfRelativeDimension (by simp [Algebra.Presentation.dimension])))
variable {k D} in

def polyFn : MvPolynomial (Fin D) k →+* Γ(Sp (MvPolynomial (Fin D) k), ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin D) k))).inv.hom
theorem polyFn_comp : (polyFn (k := k) (D := D)).comp (algebraMap k _) = algX (affStr k D) ⊤ := by
  ext a
  simp only [RingHom.comp_apply, polyFn, algX]
  rw [show Scheme.Hom.appLE (affStr k D) ⊤ ⊤ _ = (affStr k D).appTop from (Scheme.Hom.app_eq_appLE _).symm]
  exact congrArg (fun φ => φ.hom a)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap k (MvPolynomial (Fin D) k))))
theorem dFun_polyFn_eq_sum_pderiv (g : MvPolynomial (Fin D) k) :
    dFun (algX (affStr k D) ⊤) (polyFn g) =
      ∑ b, polyFn (pderiv b g) • dFun (algX (affStr k D) ⊤) (polyFn (X b)) := by
  let _ := (algX (affStr k D) ⊤).toAlgebra
  induction g using MvPolynomial.induction_on with
  | C c =>
    have e : polyFn (C c : MvPolynomial (Fin D) k) = algX (affStr k D) ⊤ c := by
      rw [← polyFn_comp]
      rfl
    rw [e]
    simp only [pderiv_C, map_zero, zero_smul, Finset.sum_const_zero]
    exact (KaehlerDifferential.D k _).map_algebraMap c
  | add p q hp hq =>
    simp only [map_add, hp, hq, add_smul, Finset.sum_add_distrib]
  | mul_X p i hp =>
    have hl : dFun (algX (affStr k D) ⊤) (polyFn (p * X i)) =
        polyFn p • dFun (algX (affStr k D) ⊤) (polyFn (X i)) +
          polyFn (X i : MvPolynomial (Fin D) k) • dFun (algX (affStr k D) ⊤) (polyFn p) := by
      rw [map_mul]
      exact (KaehlerDifferential.D k _).leibniz _ _
    rw [hl, hp, Finset.smul_sum]
    simp only [Derivation.leibniz, pderiv_X, smul_eq_mul, map_add, map_mul, add_smul, mul_smul,
      Finset.sum_add_distrib]
    congr 1
    simp [Pi.single_apply]
theorem isFrame_dX : IsFrame (dOn (affStr k D) fun a => polyFn (X a)) := by
  refine ⟨isAffineOpen_top _, ?_⟩
  have hfg : IsFreeGen (MvPolynomial (Fin D) k) (dForm (algebraMap k (MvPolynomial (Fin D) k)) fun a => X a) := by
    let Pinst : Algebra k (MvPolynomial (Fin D) k) → Prop := fun I =>
      letI := I
      IsFreeGen (MvPolynomial (Fin D) k) (exteriorPower.ιMulti (MvPolynomial (Fin D) k) D
        fun a => KaehlerDifferential.D k (MvPolynomial (Fin D) k) (X a))
    have hstd : Pinst inferInstance := by
      have hb := isFreeGen_ιMulti (KaehlerDifferential.mvPolynomialBasis k (Fin D))
      rw [show ⇑(KaehlerDifferential.mvPolynomialBasis k (Fin D)) =
          fun a => KaehlerDifferential.D k (MvPolynomial (Fin D) k) (X a) from
        funext fun a => by simp [KaehlerDifferential.mvPolynomialBasis_apply]] at hb
      exact hb
    have h : (inferInstance : Algebra k (MvPolynomial (Fin D) k)) =
        (algebraMap k (MvPolynomial (Fin D) k)).toAlgebra := toAlgebra_algebraMap.symm
    exact Eq.mp (congrArg Pinst h) hstd
  have hρ : (polyFn (k := k) (D := D)).Etale := RingHom.Etale.of_bijective
    (Scheme.ΓSpecIso (CommRingCat.of (MvPolynomial (Fin D) k))).commRingCatIsoToRingEquiv.symm.bijective
  have := hfg.formMap hρ (polyFn_comp k D)
  rw [formMap_dForm] at this
  exact this
def affineSpace : CanonLB (affStr k D) D :=
  ofFrames (ι := PUnit) (fun _ => ⊤) (fun _ => dOn _ fun a => polyFn (X a))
    (fun _ => isFrame_dX k D) iSup_const
variable {k D} in

theorem jacobian_affineSpace (f : Fin D → MvPolynomial (Fin D) k) :
    (affineSpace k D).jacobian PUnit.unit le_rfl (fun a => polyFn (f a)) =
      polyFn (Matrix.of fun a b => pderiv b (f a)).det := by
  have hx : (affineSpace k D).jacobian PUnit.unit le_rfl (fun a => polyFn (X a)) = 1 := by
    have := (affineSpace k D).coeff_om PUnit.unit le_rfl
    rwa [resForm_self] at this
  rw [(affineSpace k D).jacobian_eq_det_mul PUnit.unit le_rfl _ (fun a => polyFn (X a))
    (polyFn.mapMatrix (Matrix.of fun a b => pderiv b (f a))) (fun a => dFun_polyFn_eq_sum_pderiv k D (f a)), hx, mul_one,
    RingHom.map_det]
  rfl
example : (affineSpace k D).jacobian PUnit.unit le_rfl (fun a => polyFn (X a)) = 1 := by
  refine (jacobian_affineSpace _).trans (Eq.trans ?_ (map_one polyFn))
  rw [← Matrix.det_one (n := Fin D)]
  congr 2
  ext a b : 2
  simp [Matrix.one_apply, Pi.single_apply]
example : (affineSpace k 2).jacobian PUnit.unit le_rfl (fun a => polyFn (![X 1, X 0] a)) = -1 := by
  rw [jacobian_affineSpace]
  simp [Matrix.det_fin_two]
  rfl
example : (affineSpace k 1).jacobian PUnit.unit le_rfl (fun a => polyFn (![X 0 ^ 2] a)) =
    2 * polyFn (X 0) := by
  rw [jacobian_affineSpace]
  simp [map_ofNat]
  rfl
variable {k D} in

def polySec (f : MvPolynomial (Fin D) k) :
    LB.Sec (Out.Inh.trivLB (Sp (MvPolynomial (Fin D) k))) :=
  ⟨fun _ => polyFn f, fun _ _ => (one_mul _).symm⟩
theorem jacVal_affineSpace {F : Type} [CommRing F] (φ : MvPolynomial (Fin D) k →+* F)
    (f : Fin D → MvPolynomial (Fin D) k) :
    (affineSpace k D).jacVal (fun a => polySec (f a)) (spMap φ) PUnit.unit PUnit.unit
      le_rfl le_rfl = φ (Matrix.of fun a b => pderiv b (f a)).det := by
  have h1 := (affineSpace k D).jacVal_eq (fun a => polySec (f a)) (spMap φ) PUnit.unit PUnit.unit le_rfl le_rfl
    (V := ⊤) le_rfl le_rfl le_rfl
  refine h1.trans ((congrArg (evalPt (spMap φ) ⊤ _) (congrArg ((affineSpace k D).jacobian PUnit.unit le_rfl)
    (funext fun a => resG_self _ _))).trans ?_)
  exact (congrArg _ (jacobian_affineSpace f)).trans (evalPt_spMap φ _)
example : VanishesAlong (polySec (X 0 ^ 2 - 1 : MvPolynomial (Fin 1) k))
      (spMap (eval fun _ => 1)) ∧
    (affineSpace k 1).jacVal (fun a => polySec (![X 0 ^ 2 - 1] a)) (spMap (eval fun _ => 1))
      PUnit.unit PUnit.unit le_rfl le_rfl = 2 := by
  refine ⟨(vanishesAlong_iff_evalPt _ _ PUnit.unit le_rfl).2
    ((evalPt_spMap _ _).trans (by simp)), ?_⟩
  rw [jacVal_affineSpace]
  simp
end AffineSpace
end CanonLB
end GlobalTheory


