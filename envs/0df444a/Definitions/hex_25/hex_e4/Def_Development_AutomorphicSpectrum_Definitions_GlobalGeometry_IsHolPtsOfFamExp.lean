-- Prove2me | Definitions.hex_25.hex_e4.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHolPtsOfFamExp
-- name    : Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHolPtsOfFamExp
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T09:41:31.323987+00:00
-- url     : https://prove2.me/theorems/25e415fe-3da6-4c4a-9e5d-2b5acb1c259d
-- title:
--   Is Hol Pts Of Fam Exp
-- statement:
--   Definitions and structural lemmas for Is Hol Pts Of Fam Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/GlobalGeometry/IsHolPtsOfFamExp.lean

import Mathlib
import Definitions.hex_89.hex_3d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExponentialFamilyPeriods
import Definitions.hex_0a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StdSmoothMvPolynomial
import Definitions.hex_2c.hex_60.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLinearLiftOfAdditiveFamily
import Definitions.hex_33.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IsDerivAt0OfIsPullback
import Definitions.hex_a5.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPairA
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_7f.hex_c4.Thm_GlobalTheory_FibreDeriv_fst_evEps
import Theorems.hex_43.hex_42.Thm_GlobalTheory_FibreDeriv_isDerivAt0_of_affine
import Theorems.hex_8f.hex_53.Thm_GlobalTheory_FibreDeriv_jet_add
import Theorems.hex_b7.hex_01.Thm_GlobalTheory_FibreDeriv_jet_const
import Theorems.hex_63.hex_48.Thm_GlobalTheory_FibreDeriv_jet_mul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_32.hex_da.Thm_GlobalTheory_UU_IsWt_mul
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_31.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_of_affine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul


set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Flat.GaExp
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Filter Topology GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieInh
def ev {A : Type} [CommRing A] {T : Scheme.{0}} (x : Sp A ⟶ T) : Γ(T, ⊤) →+* A :=
  (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom).hom
theorem ev_eps_eq_ev {T : Scheme.{0}} (x : Sp (DualNumber ℂ) ⟶ T) (h) (f : Γ(T, ⊤)) :
    GlobalTheory.FibreDeriv.evEps x ⊤ h f = ev x f := by
  have hx : x.appLE ⊤ ⊤ h = x.app ⊤ := by
    rw [Scheme.Hom.app_eq_appLE]
    rfl
  simp only [GlobalTheory.FibreDeriv.evEps, ev, hx]
theorem valAt'_top {T : Scheme.{0}} (x : Sp ℂ ⟶ T) (f : Γ(T, ⊤)) : valAt' x ⊤ f = ev x f := by
  have hx : spMap (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom ≫ (spMap (algebraMap ℂ (DualNumber ℂ)) ≫ x) = x := by
    have e : (TrivSqZeroExt.fstHom ℂ ℂ ℂ).toRingHom.comp (algebraMap ℂ (DualNumber ℂ)) = RingHom.id ℂ := by
      ext z
      simp [TrivSqZeroExt.algebraMap_eq_inl]
    rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, e]
    simp
  have h1 := GlobalTheory.FibreDeriv.fst_evEps (spMap (algebraMap ℂ (DualNumber ℂ)) ≫ x) x hx ⊤ le_rfl f
  rw [← h1, ev_eps_eq_ev]
  have key : (spMap (algebraMap ℂ (DualNumber ℂ)) ≫ x).appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of (DualNumber ℂ))).hom =
      (x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom) ≫ CommRingCat.ofHom (algebraMap ℂ (DualNumber ℂ)) := by
    rw [Scheme.Hom.comp_appTop, Category.assoc, Scheme.ΓSpecIso_naturality, Category.assoc]
  have h2 := congrArg (fun g => (g.hom f).fst) key
  simpa [ev, TrivSqZeroExt.algebraMap_eq_inl] using h2
theorem evEps_top {T : Scheme.{0}} (x : Sp (DualNumber ℂ) ⟶ T) (h) (f : Γ(T, ⊤)) :
    GlobalTheory.FibreDeriv.evEps x ⊤ h f = ev x f := by
  have hx : x.appLE ⊤ ⊤ h = x.app ⊤ := by
    rw [Scheme.Hom.app_eq_appLE]
    rfl
  simp only [GlobalTheory.FibreDeriv.evEps, ev, hx]
def cst {R : Type} [CommRing R] (G : Over (Sp R)) (r : R) : Γ(G.left, ⊤) :=
  G.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of R)).inv r)
theorem ev_cst {R A : Type} [CommRing R] [CommRing A] {G : Over (Sp R)} (φ : R →+* A) (x : Sp A ⟶ G.left)
    (hx : x ≫ G.hom = spMap φ) (r : R) : ev x (cst G r) = φ r := by
  have key : G.hom.appTop ≫ x.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of A)).hom =
      (Scheme.ΓSpecIso (CommRingCat.of R)).hom ≫ CommRingCat.ofHom φ := by
    rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hx]
    exact Scheme.ΓSpecIso_naturality _
  have h := congrArg (fun f => f.hom ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r)) key
  simpa [ev, cst] using h
variable {R : Type} [CommRing R]
def crd (R : Type) [CommRing R] : Γ((gaObj (Sp R)).left, ⊤) := AffineSpace.coord (Sp R) (0 : Fin 1)
theorem ev_crd {A : Type} [CommRing A] (y : Sp A ⟶ Sp R) (a : A) : ev (gaPt y a).left (crd R) = a := by
  have h := (gaEquiv (Over.mk y)).apply_symm_apply
    (Multiplicative.ofAdd ((Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a))
  have h2 : (gaPt y a).left.appTop.hom (crd R) = (Scheme.ΓSpecIso (CommRingCat.of A)).inv.hom a :=
    congrArg Multiplicative.toAdd h
  have h3 := congrArg (fun f => f.hom a) (Scheme.ΓSpecIso (CommRingCat.of A)).inv_hom_id
  show (Scheme.ΓSpecIso (CommRingCat.of A)).hom.hom ((gaPt y a).left.appTop.hom (crd R)) = a
  rw [h2]
  exact h3
theorem ga_induction (P : Γ((gaObj (Sp R)).left, ⊤) → Prop) (h0 : ∀ r, P (cst _ r)) (h1 : P (crd R))
    (ha : ∀ a b, P a → P b → P (a + b)) (hm : ∀ a b, P a → P b → P (a * b)) : ∀ a, P a := by
  intro a
  obtain ⟨p, rfl⟩ : ∃ p : MvPolynomial (Fin 1) Γ(Sp R, ⊤),
      MvPolynomial.eval₂Hom ((gaObj (Sp R)).hom.appTop.hom) (AffineSpace.coord (Sp R)) p = a := by
    refine ⟨(Scheme.ΓSpecIso _).hom.hom ((AffineSpace.isoOfIsAffine (Fin 1) (Sp R)).inv.appTop.hom a), ?_⟩
    have h := congrArg (fun f => f.hom a)
      (congrArg Scheme.Hom.appTop (AffineSpace.isoOfIsAffine (Fin 1) (Sp R)).hom_inv_id)
    simp only [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop, CommRingCat.hom_comp, CommRingCat.hom_id,
      RingHom.comp_apply, RingHom.id_apply, AffineSpace.isoOfIsAffine_hom_appTop, CommRingCat.hom_ofHom] at h
    exact h
  induction p using MvPolynomial.induction_on with
  | C s =>
    rw [MvPolynomial.eval₂Hom_C]
    have h := h0 ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom s)
    have e : cst (gaObj (Sp R)) ((Scheme.ΓSpecIso (CommRingCat.of R)).hom.hom s) =
        (gaObj (Sp R)).hom.appTop.hom s := by
      simp [cst]
    rwa [e] at h
  | add p q hp hq => rw [map_add]; exact ha _ _ hp hq
  | mul_X p i hp =>
    rw [map_mul, MvPolynomial.eval₂Hom_X']
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hm _ _ hp h1
instance : IsAffine (gaObj (Sp R)).left := inferInstanceAs (IsAffine 𝔸(Fin 1; Sp R))
def gaFrame (R : Type) [CommRing R] : LieModel (gaObj (Sp R)) (𝟙 (Sp R)) (Fin 1 → R) where
  pt r := (gaLie (𝟙 (Sp R))).pt (r 0)
  tan r := (gaLie _).tan _
  inj r s h := by
    have := (gaLie _).inj h
    funext i
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact this
  onto v hv := by
    obtain ⟨r, hr⟩ := (gaLie _).onto v hv
    exact ⟨fun _ => r, hr⟩
  add r s := (gaLie _).add _ _
  smul c r := (gaLie _).smul c (r 0)
theorem frame_eq (φ : R →+* ℂ) :
    spMap (dualMap φ) ≫ ((gaFrame R).pt (Pi.single 0 1)).left =
      (gaPt (spMap ((algebraMap ℂ (DualNumber ℂ)).comp φ)) (TrivSqZeroExt.inr 1 : DualNumber ℂ)).left := by
  have hz : Spec.map (CommRingCat.ofHom (dualMap φ)) ≫
      (Spec.map (CommRingCat.ofHom (algebraMap R (DualNumber R))) ≫ 𝟙 (Sp R)) =
      spMap ((algebraMap ℂ (DualNumber ℂ)).comp φ) := by
    rw [Category.comp_id, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 2
    ext r <;> simp [dualMap, TrivSqZeroExt.algebraMap_eq_inl]
  have h1 := map_gaPt (dualMap φ) _ _ hz (TrivSqZeroExt.inr 1 : DualNumber R)
  have h2 : dualMap φ (TrivSqZeroExt.inr 1 : DualNumber R) = (TrivSqZeroExt.inr 1 : DualNumber ℂ) := by
    ext <;> simp [dualMap]
  rw [h2] at h1
  show Spec.map (CommRingCat.ofHom (dualMap φ)) ≫ (gaPt (Spec.map (CommRingCat.ofHom
    (algebraMap R (DualNumber R))) ≫ 𝟙 (Sp R)) (TrivSqZeroExt.inr ((Pi.single 0 1 : Fin 1 → R) 0) : DualNumber R)).left = _
  rw [Pi.single_eq_same]
  exact h1
def gaExp {n : ℕ} {B : Set (Fin n → ℂ)} {ψ : (Fin n → ℂ) → (R →+* ℂ)} (hψ : IsHolPts B ψ) :
    FamExp (gaObj (Sp R)) (gaFrame R) B ψ where
  ex b z := gaPt (spMap (ψ b)) (z 0)
  add b _ z w := gaPt_add _ _ _
  hol := by
    refine ReciprocityTheory.ChartRestriction.G.PullbackSections.isHolTo_of_affine (hψ.1.prod isOpen_univ) ?_
    simp only [valAt'_top]
    refine ga_induction _ (fun r => ?_) ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_)
    · have : ∀ bz : (Fin n → ℂ) × (Fin 1 → ℂ), ev (gaPt (spMap (ψ bz.1)) (bz.2 0)).left (cst _ r) = ψ bz.1 r :=
        fun bz => ev_cst _ _ (Over.w _) r
      simp only [this]
      exact (hψ.2 r).comp differentiableOn_fst fun x hx => hx.1
    · simp only [ev_crd]
      fun_prop
    · simp only [map_add]; exact ha.add hb
    · simp only [map_mul]; exact ha.mul hb
  diff b _ a := by
    obtain rfl : a = 0 := Subsingleton.elim _ _
    rw [frame_eq]
    refine GlobalTheory.FibreDeriv.isDerivAt0_of_affine (V := ⊤) ?_ (isAffineOpen_top _) le_top ?_
    · rw [map_gaPt _ _ (spMap (ψ b)) (by
        rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
        congr 2)]
      rfl
    · simp only [valAt'_top, evEps_top]
      refine ga_induction _ (fun r => ?_) ?_ (fun a b ha hb => ?_) (fun a b ha hb => ?_)
      · have : ∀ z : Fin 1 → ℂ, ev (gaPt (spMap (ψ b)) (z 0)).left (cst _ r) = ψ b r :=
          fun z => ev_cst _ _ (Over.w _) r
        simp only [this]
        rw [GlobalTheory.FibreDeriv.jet_const]
        exact ⟨by fun_prop, ev_cst ((algebraMap ℂ (DualNumber ℂ)).comp (ψ b)) _ (Over.w _) r⟩
      · simp only [ev_crd]
        refine ⟨by fun_prop, ?_⟩
        have : fderiv ℂ (fun z : Fin 1 → ℂ => z 0) 0 = ContinuousLinearMap.proj 0 :=
          (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 => ℂ) 0).fderiv
        ext <;> simp [GlobalTheory.FibreDeriv.jet, this]
      · simp only [map_add]
        exact ⟨ha.1.add hb.1, by rw [GlobalTheory.FibreDeriv.jet_add _ ha.1 hb.1, ha.2, hb.2]⟩
      · simp only [map_mul]
        exact ⟨ha.1.mul hb.1, by rw [GlobalTheory.FibreDeriv.jet_mul _ ha.1 hb.1, ha.2, hb.2]⟩
  log b₀ _ := by
    refine ⟨⊤, 1, fun _ => crd R, fun p => p.2, le_top, analyticAt_snd, ?_, ?_⟩
    · refine Eventually.of_forall fun bz => ?_
      funext j
      obtain rfl : j = 0 := Subsingleton.elim _ _
      simp only [valAt'_top, ev_crd]
    · refine Eventually.of_forall fun p x _ hx => ?_
      obtain ⟨a, rfl⟩ := (gaPt_bijective (spMap (ψ p.1))).2 x
      have := hx 0
      rw [valAt'_top, ev_crd] at this
      rw [this]
variable {G : Over (Sp R)} [GrpObj G] {g n : ℕ} {M : LieModel G (𝟙 (Sp R)) (Fin g → R)} {B : Set (Fin n → ℂ)}
  {ψ : (Fin n → ℂ) → (R →+* ℂ)}
end GlobalTheory.CompanionTheory.Ar.Flat.GaExp


