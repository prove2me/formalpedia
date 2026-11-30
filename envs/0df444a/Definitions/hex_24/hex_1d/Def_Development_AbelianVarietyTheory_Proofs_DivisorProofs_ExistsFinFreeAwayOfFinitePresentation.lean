-- Prove2me | Definitions.hex_24.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinFreeAwayOfFinitePresentation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T01:55:48.082281+00:00
-- url     : https://prove2.me/theorems/241d5f0b-2609-52b2-bef3-c3925852d97a
-- title:
--   Exists Fin Free Away Of Finite Presentation
-- statement:
--   Definitions and structural lemmas for Exists Fin Free Away Of Finite Presentation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinFreeAwayOfFinitePresentation.lean

import Mathlib
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_77.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSecOfFinite
import Definitions.hex_6f.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineFiniteProjectiveRankAtStalk
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_f7.hex_49.Thm_GlobalTheory_AbLaw_secCubePull_res
import Theorems.hex_11.hex_13.Thm_GlobalTheory_Cartier_sec_ext
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_29.hex_48.Thm_GlobalTheory_FiniteAmple_isPushout_app
import Theorems.hex_64.hex_dd.Thm_GlobalTheory_FlatNorm_Generates_restrict
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_79.hex_05.Thm_GlobalTheory_MulLawsCompare_DualRefines_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_b2.hex_e9.Thm_ReciprocityTheory_ChartRestriction_G_DVR_rs_rs
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow


set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB
section Algebra
variable {A B A' B' : Type} [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
def tr (φ : A →+* B) : B →+ A := letI := φ.toAlgebra; (Algebra.trace A B).toAddMonoidHom
theorem tr_mul (φ : A →+* B) (a : A) (b : B) : tr φ (φ a * b) = a * tr φ b := by
  letI := φ.toAlgebra
  change Algebra.trace A B (algebraMap A B a * b) = a * Algebra.trace A B b
  rw [← Algebra.smul_def, map_smul, smul_eq_mul]
theorem tr_of_isPushout {φ : A →+* B} {α : A →+* A'} {β : B →+* B'} {φ' : A' →+* B'}
    (H : IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom α) (CommRingCat.ofHom β)
      (CommRingCat.ofHom φ'))
    (h : FinFree φ) (b : B) : tr φ' (β b) = α (tr φ b) := by
  algebraize [φ, α, β, φ', φ'.comp α]
  have : IsScalarTower A B B' :=
    IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom H.w).symm
  have P : Algebra.IsPushout A B A' B' := CommRingCat.isPushout_iff_isPushout.1 H
  haveI : Module.Finite A B := h.1
  haveI : Module.Free A B := h.2
  have hb : IsBaseChange A' (IsScalarTower.toAlgHom A B B').toLinearMap := P.symm.out
  change LinearMap.trace A' B' (Algebra.lmul A' B' (β b)) =
    algebraMap A A' (LinearMap.trace A B (Algebra.lmul A B b))
  rw [← LinearMap.trace_baseChange, ← LinearMap.trace_conj' _ hb.equiv]
  congr 1
  ext y
  obtain ⟨t, rfl⟩ := hb.equiv.surjective y
  simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply]
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul r x => simp [IsBaseChange.equiv_tmul]; rfl
  | add s t hs ht => simp only [map_add, hs, ht]
theorem exists_finFree_away_of_finitePresentation {φ : A →+* B} (hf : φ.Finite) (hfl : φ.Flat)
    (hfp : φ.FinitePresentation) (p : PrimeSpectrum A) :
    ∃ r ∉ p.asIdeal, ∀ {A' B' : Type} [CommRing A'] [CommRing B'] {α : A →+* A'} {β : B →+* B'}
      {φ' : A' →+* B'},
      IsPushout (CommRingCat.ofHom φ) (CommRingCat.ofHom α) (CommRingCat.ofHom β)
        (CommRingCat.ofHom φ') → IsUnit (α r) → FinFree φ' := by
  algebraize [φ]
  have : Module.FinitePresentation A B := Module.FinitePresentation.of_finite_of_finitePresentation A B
  have : Module.Free (Localization p.asIdeal.primeCompl) (LocalizedModule p.asIdeal.primeCompl B) :=
    Module.free_of_flat_of_isLocalRing
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl B)
    (Localization p.asIdeal.primeCompl)
  refine ⟨r, hr, ?_⟩
  intro A' B' _ _ α β φ' H hu
  algebraize [α, β, φ', φ'.comp α]
  have : IsScalarTower A B B' := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom H.w).symm
  have P : Algebra.IsPushout A B A' B' := CommRingCat.isPushout_iff_isPushout.1 H
  have hb : IsBaseChange A' (IsScalarTower.toAlgHom A B B').toLinearMap := P.symm.out
  refine ⟨Module.Finite.equiv hb.equiv, ?_⟩
  letI : Algebra (Localization.Away r) A' := (IsLocalization.Away.lift r (g := α) hu).toAlgebra
  have : IsScalarTower A (Localization.Away r) A' :=
    IsScalarTower.of_algebraMap_eq fun x => (IsLocalization.Away.lift_eq r hu x).symm
  have h₁ : Module.Free (Localization.Away r) (TensorProduct A (Localization.Away r) B) :=
    Module.Free.of_equiv (IsLocalizedModule.isBaseChange (.powers r) (Localization.Away r)
      (LocalizedModule.mkLinearMap (.powers r) B)).equiv.symm
  exact Module.Free.of_equiv
    ((TensorProduct.AlgebraTensorModule.cancelBaseChange A (Localization.Away r) A' A' B).trans hb.equiv)
end Algebra
section Geometry
open GlobalTheory.FlatNorm (FreeOpen)
variable {X Y : Scheme.{0}} (f : X ⟶ Y)
theorem resG_app_eq {V W : Y.Opens} (h : W ≤ V) (a : Γ(Y, V)) :
    resG X (f.preimage_mono h) ((f.app V).hom a) = (f.app W).hom (resG Y h a) := by
  exact congr($(f.naturality (homOfLE h).op).hom a).symm
theorem resG_tr [IsFinite f] {V W : Y.Opens} (hV : IsAffineOpen V) (hW : IsAffineOpen W) (h : W ≤ V)
    (hF : FinFree (f.app V).hom) (b : Γ(X, f ⁻¹ᵁ V)) :
    resG Y h (tr (f.app V).hom b) = tr (f.app W).hom (resG X (f.preimage_mono h) b) :=
  (tr_of_isPushout (isPushout_app f hV hW h) hF b).symm
variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
theorem exists_finFree_app_of_finitePresentation {y : Y} {U : Y.Opens} (hy : y ∈ U) :
    ∃ V : Y.Opens, IsAffineOpen V ∧ y ∈ V ∧ V ≤ U ∧ FinFree (f.app V).hom := by
  obtain ⟨V, hV, hyV, hle⟩ := exists_isAffineOpen_mem_and_subset hy
  have hfl : (f.app V).hom.Flat := by
    rw [Scheme.Hom.app_eq_appLE]
    exact f.flat_appLE hV (hV.preimage f) _
  have hfp : (f.app V).hom.FinitePresentation := by
    rw [Scheme.Hom.app_eq_appLE]
    exact f.finitePresentation_appLE hV (hV.preimage f) _
  obtain ⟨r, hr, H⟩ := exists_finFree_away_of_finitePresentation
    (f.finite_app V hV) hfl hfp (hV.primeIdealOf ⟨y, hyV⟩)
  refine ⟨Y.basicOpen r, hV.basicOpen r, ?_, (Y.basicOpen_le r).trans hle,
    H (isPushout_app f hV (hV.basicOpen r) (Y.basicOpen_le r)) (Y.toRingedSpace.isUnit_res_basicOpen r)⟩
  have e := hV.fromSpec_primeIdealOf ⟨y, hyV⟩
  have h₁ : hV.primeIdealOf ⟨y, hyV⟩ ∈ hV.fromSpec ⁻¹ᵁ Y.basicOpen r := by
    rw [hV.fromSpec_preimage_basicOpen]
    exact hr
  exact (congrArg (· ∈ Y.basicOpen r) e).mp h₁
theorem le_iSup_freeOpen (V : Y.Opens) : V ≤ ⨆ W : FreeOpen f V, W.1 := fun _ hx => by
  obtain ⟨W, h₁, h₂, h₃, h₄⟩ := exists_finFree_app_of_finitePresentation f hx
  exact Opens.mem_iSup.2 ⟨⟨W, h₁, h₃, h₄⟩, h₂⟩
theorem ext_freeOpen {V : Y.Opens} {a b : Γ(Y, V)}
    (h : ∀ W : FreeOpen f V, resG Y W.2.2.1 a = resG Y W.2.2.1 b) : a = b :=
  fun_ext_of_cover _ (fun W : FreeOpen f V => W.2.2.1) (le_iSup_freeOpen f V) h
theorem exists_trFun (V : Y.Opens) (b : Γ(X, f ⁻¹ᵁ V)) : ∃ a : Γ(Y, V), ∀ W : FreeOpen f V,
    resG Y W.2.2.1 a = tr (f.app W.1).hom (resG X (f.preimage_mono W.2.2.1) b) :=
  exists_fun_of_cover _ (fun W : FreeOpen f V => W.2.2.1) (le_iSup_freeOpen f V) _ fun W W' =>
    ext_freeOpen f fun O => by
      rw [resG_resG, resG_resG, resG_tr f W.2.1 O.2.1 _ W.2.2.2, resG_tr f W'.2.1 O.2.1 _ W'.2.2.2,
        resG_resG, resG_resG]
def trFun (V : Y.Opens) : Γ(X, f ⁻¹ᵁ V) →+ Γ(Y, V) where
  toFun b := (exists_trFun f V b).choose
  map_zero' := ext_freeOpen f fun W => by
    rw [(exists_trFun f V 0).choose_spec W, map_zero, map_zero, map_zero]
  map_add' a b := ext_freeOpen f fun W => by
    rw [(exists_trFun f V _).choose_spec W, map_add, map_add, map_add,
      (exists_trFun f V a).choose_spec W, (exists_trFun f V b).choose_spec W]
theorem resG_trFun_free {V : Y.Opens} (b : Γ(X, f ⁻¹ᵁ V)) (W : FreeOpen f V) :
    resG Y W.2.2.1 (trFun f V b) = tr (f.app W.1).hom (resG X (f.preimage_mono W.2.2.1) b) :=
  (exists_trFun f V b).choose_spec W
theorem resG_trFun {V W : Y.Opens} (h : W ≤ V) (b : Γ(X, f ⁻¹ᵁ V)) :
    resG Y h (trFun f V b) = trFun f W (resG X (f.preimage_mono h) b) :=
  ext_freeOpen f fun O => by
    rw [resG_trFun_free, resG_resG, resG_resG]
    exact resG_trFun_free f b ⟨O.1, O.2.1, O.2.2.1.trans h, O.2.2.2⟩
theorem trFun_mul {V : Y.Opens} (a : Γ(Y, V)) (b : Γ(X, f ⁻¹ᵁ V)) :
    trFun f V ((f.app V).hom a * b) = a * trFun f V b :=
  ext_freeOpen f fun W => by
    rw [resG_trFun_free, map_mul (resG X _), map_mul (resG Y _), resG_app_eq, tr_mul, resG_trFun_free]
end Geometry
end GlobalTheory.FinTrace
namespace GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
variable {X Y : Scheme.{0}} (f : X ⟶ Y) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
section Sections
variable {L : LB Y}
abbrev pj (L : LB Y) (i : L.ι) : (L.pull f).ι := fun _ => i
theorem preimage_inf_le (V : Y.Opens) (i : L.ι) :
    f ⁻¹ᵁ (V ⊓ L.U i) ≤ f ⁻¹ᵁ V ⊓ (L.pull f).U (pj f L i) :=
  fun _ hx => ⟨hx.1, (pull_U f (pj f L i)).ge hx.2⟩
def trCoord (V : Y.Opens) (s : SecOn (L.pull f) (f ⁻¹ᵁ V)) (i : L.ι) : Γ(Y, V ⊓ L.U i) :=
  trFun f (V ⊓ L.U i) (resG X (preimage_inf_le f V i) (coord s (pj f L i)))
theorem trCoord_mem (V : Y.Opens) (s : SecOn (L.pull f) (f ⁻¹ᵁ V)) : trCoord f V s ∈ secOn L V := by
  intro i j
  have e := coord_rel s (pj f L i) (pj f L j) (W := f ⁻¹ᵁ (V ⊓ L.U i ⊓ L.U j))
    (fun _ hx => ⟨hx.1.1, (pull_U f (pj f L i)).ge hx.1.2⟩)
    (fun _ hx => ⟨hx.1.1, (pull_U f (pj f L j)).ge hx.2⟩)
    (fun _ hx => ⟨(pull_U f (pj f L i)).ge hx.1.2, (pull_U f (pj f L j)).ge hx.2⟩)
  erw [resG_pull_g] at e
  simp only [trCoord, resG_trFun, resG_resG]
  rw [← trFun_mul, ← resG_app_eq, resG_app]
  exact congrArg (trFun f _) e
def trSec (V : Y.Opens) : SecOn (L.pull f) (f ⁻¹ᵁ V) →+ SecOn L V where
  toFun s := mkSec (trCoord f V s) (trCoord_mem f V s)
  map_zero' := sec_ext fun i => by simp [trCoord]
  map_add' s t := sec_ext fun i => by simp [trCoord]
@[simp] theorem coord_trSec (V : Y.Opens) (s : SecOn (L.pull f) (f ⁻¹ᵁ V)) (i : L.ι) :
    coord (trSec f V s) i = trFun f (V ⊓ L.U i) (resG X (preimage_inf_le f V i) (coord s (pj f L i))) :=
  rfl
theorem trSec_smul (V : Y.Opens) (a : Γ(Y, V)) (s : SecOn (L.pull f) (f ⁻¹ᵁ V)) :
    trSec f V ((f.app V).hom a • s) = a • trSec f V s :=
  sec_ext fun i => by
    rw [coord_trSec, coord_smul, coord_smul, coord_trSec, map_mul, resG_resG, ← trFun_mul,
      resG_app_eq]
theorem trSec_restrict {V W : Y.Opens} (h : W ≤ V) (s : SecOn (L.pull f) (f ⁻¹ᵁ V)) :
    trSec f W (SecOn.restrict (L.pull f) (f.preimage_mono h) s) = SecOn.restrict L h (trSec f V s) :=
  sec_ext fun i => by
    rw [coord_trSec, SecOn.coord_restrict, SecOn.coord_restrict, coord_trSec]
    erw [resG_trFun, resG_resG, resG_resG]
end Sections
end GlobalTheory.FinTrace
namespace GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
section Cech
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
theorem comp_eq_comp_id : f ≫ q = (f ≫ q) ≫ Spec.map (CommRingCat.ofHom (RingHom.id R)) := by
  rw [CommRingCat.ofHom_id, Spec.map_id, Category.comp_id]
theorem resG_cst_comp {V : Y.Opens} {V' : X.Opens} (e : f ⁻¹ᵁ V ≤ V') (r : R) :
    resG X e (cst (f ≫ q) V' r) = (f.app V).hom (cst q V r) := by
  rw [Scheme.Hom.app_eq_appLE, appLE_cst (comp_eq_comp_id f q) (le_refl (f ⁻¹ᵁ V)) r]
  exact rs_cst (f ≫ q) e r
variable [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] {L : LB Y}
variable (L) in

def trR (V : Y.Opens) (V' : X.Opens) (e : f ⁻¹ᵁ V ≤ V') :
    SecOnR (f ≫ q) (L.pull f) V' →ₗ[R] SecOnR q L V where
  toFun x := SecOnR.of q L V (trSec f V (SecOn.restrict (L.pull f) e ((SecOnR.of (f ≫ q) _ V').symm x)))
  map_add' x y := by simp only [map_add]
  map_smul' r x := by
    rw [SecOnR.smul_def, LinearEquiv.map_smul, (SecOn.restrict (L.pull f) e).map_smulₛₗ]
    erw [resG_cst_comp f q e r, trSec_smul]
    rfl
variable (L) in

def trCube {κ : Type} (D : κ → Y.Opens) :
    secCube (f ≫ q) (L.pull f) (fun i => f ⁻¹ᵁ D i) ⟶ secCube q L D :=
  GlobalTheory.Cube.homMk (fun s => trR f q L (⨅ i ∈ s, D i) (⨅ i ∈ s, f ⁻¹ᵁ D i) (preimage_biInf D f s).le)
    fun {s t} h x => by
      show trSec f _ (SecOn.restrict (L.pull f) (preimage_biInf D f t).le
          (SecOn.restrict (L.pull f) (iInf_le_iInf_of_subset (fun i => f ⁻¹ᵁ D i) h) x)) =
        SecOn.restrict L (iInf_le_iInf_of_subset D h)
          (trSec f _ (SecOn.restrict (L.pull f) (preimage_biInf D f s).le x))
      rw [← trSec_restrict]
      congr 1
      exact (SecOn.restrict_restrict (M := L.pull f) _ _ (x : SecOn (L.pull f) (⨅ i ∈ s, f ⁻¹ᵁ D i))).trans
        (SecOn.restrict_restrict _ _ _).symm
variable (L) in

def pullCube {κ : Type} (D : κ → Y.Opens) :
    secCube q L D ⟶ secCube (f ≫ q) (L.pull f) (fun i => f ⁻¹ᵁ D i) :=
  GlobalTheory.Cube.homMk (fun s => secCubePull L D (comp_eq_comp_id f q) s)
    fun h x => secCubePull_res D (comp_eq_comp_id f q) h x
end Cech
end GlobalTheory.FinTrace
namespace GlobalTheory.FinTrace
open GlobalTheory.FiniteAmple GlobalTheory.LB GlobalTheory.AbLaw
def smulCube {R : Type} [CommRing R] {κ : Type} (A : GlobalTheory.Cube.{0} κ R) (u : Rˣ) : A ≅ A :=
  GlobalTheory.Cube.isoMk (fun _ => LinearEquiv.smulOfUnit u) fun h x => ((GlobalTheory.Cube.res A h).map_smul (u : R) x).symm
section Cech
variable {X Y : Scheme.{0}} (f : X ⟶ Y) {R : Type} [CommRing R] (q : Y ⟶ Spec (CommRingCat.of R))
  [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
omit [IsFinite f] [Flat f] [LocallyOfFinitePresentation f] in

def funCube (a : Γ(Y, ⊤)) (L : LB Y) {κ : Type} (D : κ → Y.Opens) : secCube q L D ⟶ secCube q L D :=
  secCubeMap q D (fun V => LinearMap.lsmul Γ(Y, V) (SecOn L V) (rs Y (le_top : V ≤ ⊤) a))
    fun h s => by
      rw [LinearMap.lsmul_apply, LinearMap.lsmul_apply, map_smulₛₗ, rs_rs]
def cechPull (L : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens) :
    cechLB q L D ⟶ cechLB (f ≫ q) (L.pull f) (fun i => f ⁻¹ᵁ D i) :=
  (cechFunctor κ R).map (pullCube f q L D)
def cechTr (L : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens) :
    cechLB (f ≫ q) (L.pull f) (fun i => f ⁻¹ᵁ D i) ⟶ cechLB q L D :=
  (cechFunctor κ R).map (trCube f q L D)
def cechSMul (a : Γ(Y, ⊤)) (L : LB Y) {κ : Type} [LinearOrder κ] (D : κ → Y.Opens) :
    cechLB q L D ⟶ cechLB q L D :=
  (cechFunctor κ R).map (funCube q a L D)
end Cech
end GlobalTheory.FinTrace


