-- Prove2me | Definitions.hex_d2.hex_a3.Def_HodgeComputerFormal_CechDeRham_SupportExcisionHelpers
-- name    : HodgeComputerFormal_CechDeRham_SupportExcisionHelpers
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:21:11.194435+00:00
-- url     : https://prove2.me/theorems/d2a3b012-b36a-5760-a2db-83040563cb53
-- title:
--   HodgeComputer definitions: CechDeRham SupportExcisionHelpers
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_SupportExcisionHelpers` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_92.hex_33.Def_HodgeComputerFormal_CechDeRham_SupportExcision

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section ExcisionHelpers

variable {K : Type u} [CommRing K]

def preimageOpensIso {X : Scheme.{u}} (V W : X.Opens) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ (W ⊓ V).toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) (W ⊓ V).ι (by
    have hrange : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = (W ⊓ V).ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_comm]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : X.Opens => (O : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

lemma preimageOpensIso_hom_fac {X : Scheme.{u}} (V W : X.Opens) :
    (preimageOpensIso V W).hom ≫ (W ⊓ V).ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma preimageOpensIso_hom_homOfLE {X : Scheme.{u}} (V W : X.Opens) :
    (preimageOpensIso V W).hom ≫ X.homOfLE (inf_le_right : W ⊓ V ≤ V) = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, preimageOpensIso_hom_fac]

/-- Canonical scheme isomorphism `(V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme` when `W ≤ V`. -/
def preimageOpensIsoOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) W.ι (by
    have hrange : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = W.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : X.Opens => (O : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

lemma preimageOpensIsoOfLE_hom_fac {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoOfLE hWV).hom ≫ W.ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

lemma preimageOpensIsoOfLE_hom_homOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (preimageOpensIsoOfLE hWV).hom ≫ X.homOfLE hWV = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, preimageOpensIsoOfLE_hom_fac]

/-- Canonical scheme isomorphism `((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).toScheme ≅ (U ⊓ W).toScheme` when `W ≤ V`. -/
def preimageInfOpensIso {X : Scheme.{u}} {W V : X.Opens} (U : X.Opens) (hWV : W ≤ V) :
    ((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).toScheme ≅ (U ⊓ W).toScheme :=
  IsOpenImmersion.isoOfRangeEq (((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).ι ≫ V.ι) (U ⊓ W).ι (by
    have hrange : (((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).ι ≫ V.ι).opensRange = (U ⊓ W).ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      have hpre : (V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W) = V.ι ⁻¹ᵁ (U ⊓ W) := rfl
      rw [hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr (inf_le_right.trans hWV)]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun O : X.Opens => (O : Set X)) hrange).trans (Scheme.Hom.coe_opensRange _)))

lemma preimageInfOpensIso_hom_fac {X : Scheme.{u}} {W V : X.Opens}
    (U : X.Opens) (hWV : W ≤ V) :
    (preimageInfOpensIso U hWV).hom ≫ (U ⊓ W).ι = ((V.ι ⁻¹ᵁ U) ⊓ (V.ι ⁻¹ᵁ W)).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

/-- Pull back a finite affine cover along a scheme isomorphism `e : X₁ ≅ X₂`. -/
def FinAffineCover.pullbackIso {X₁ X₂ : Scheme.{u}} (e : X₁ ≅ X₂)
    (Cov : FinAffineCover X₂) : FinAffineCover X₁ where
  m := Cov.m
  open_ i := e.hom ⁻¹ᵁ Cov.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion,
        Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hrange : e.hom.opensRange = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ Set.range e.hom ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨e.inv x, by
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩⟩
    rw [hrange, top_inf_eq]
    exact Cov.isAffine i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ Cov.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : e.hom x ∈ ⨆ i, Cov.open_ i := by rw [Cov.covers]; trivial
    rw [Opens.mem_iSup] at hx; exact hx

/-- Pullback along a scheme isomorphism `e : X₁ ≅ X₂` on `Cov.pullbackIso e` is a quasi-iso! -/
lemma pullbackChainMap_iso_isQuasiIso {X₁ X₂ : Scheme.{u}} [X₁.IsSeparated] [X₂.IsSeparated]
    {s₁ : X₁ ⟶ Spec (CommRingCat.of K)} {s₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    (e : X₁ ≅ X₂) (he : e.hom ≫ s₂ = s₁) (Cov : FinAffineCover X₂) :
    (pullbackChainMap he (Cov.pullbackIso e) Cov id (fun _ => le_refl _)).IsQuasiIso := by
  intro d
  have hinv : e.inv ≫ s₁ = s₂ := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hbi : Function.Bijective (H_dR_pullback he ⟨Cov.pullbackIso e⟩ ⟨Cov⟩ d) := by
    refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv ⟨Cov⟩ ⟨Cov.pullbackIso e⟩ d)
        fun x => ?_,
      Function.RightInverse.surjective (g := H_dR_pullback hinv ⟨Cov⟩ ⟨Cov.pullbackIso e⟩ d)
        fun y => ?_⟩
    · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
      have haux : ∀ (g : X₂ ⟶ X₂) (hg : g = 𝟙 X₂) (hgs : g ≫ s₂ = s₂),
          H_dR_pullback hgs ⟨Cov⟩ ⟨Cov⟩ d x = x := by
        intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
      exact haux (e.inv ≫ e.hom) e.inv_hom_id _
    · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
      have haux : ∀ (g : X₁ ⟶ X₁) (hg : g = 𝟙 X₁) (hgs : g ≫ s₁ = s₁),
          H_dR_pullback hgs ⟨Cov.pullbackIso e⟩ ⟨Cov.pullbackIso e⟩ d y = y := by
        intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
      exact haux (e.hom ≫ e.inv) e.hom_inv_id _
  rw [H_dR_pullback_eq_pullbackChainMap he ⟨Cov.pullbackIso e⟩ ⟨Cov⟩
      (Cov.pullbackIso e) Cov id (fun _ => le_refl _) d] at hbi
  have h1 := (Function.Bijective.of_comp_iff'
    (H_dR_equiv s₁ ⟨Cov.pullbackIso e⟩ (Cov.pullbackIso e) d).bijective _).mp hbi
  exact (Function.Bijective.of_comp_iff _ (H_dR_equiv s₂ ⟨Cov⟩ Cov d).symm.bijective).mp h1

/-- Helper: commuting square of `pullbackChainMap`s from a commuting square of morphisms and
matching cover indices. -/
lemma pullbackChainMap_comm_sq {A B C D : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {sC : C ⟶ Spec (CommRingCat.of K)} {sD : D ⟶ Spec (CommRingCat.of K)}
    {f1 : B ⟶ A} {f2 : C ⟶ A} {g1 : D ⟶ B} {g2 : D ⟶ C}
    (hf1 : f1 ≫ sA = sB) (hf2 : f2 ≫ sA = sC) (hg1 : g1 ≫ sB = sD) (hg2 : g2 ≫ sC = sD)
    (hsq : g1 ≫ f1 = g2 ≫ f2)
    (CovA : FinAffineCover A) (CovB : FinAffineCover B)
    (CovC : FinAffineCover C) (CovD : FinAffineCover D)
    (r1 : Fin CovB.m → Fin CovA.m) (hr1 : ∀ i, CovB.open_ i ≤ f1 ⁻¹ᵁ CovA.open_ (r1 i))
    (r2 : Fin CovC.m → Fin CovA.m) (hr2 : ∀ i, CovC.open_ i ≤ f2 ⁻¹ᵁ CovA.open_ (r2 i))
    (q1 : Fin CovD.m → Fin CovB.m) (hq1 : ∀ i, CovD.open_ i ≤ g1 ⁻¹ᵁ CovB.open_ (q1 i))
    (q2 : Fin CovD.m → Fin CovC.m) (hq2 : ∀ i, CovD.open_ i ≤ g2 ⁻¹ᵁ CovC.open_ (q2 i))
    (hidx : r1 ∘ q1 = r2 ∘ q2) :
    (pullbackChainMap hg1 CovD CovB q1 hq1).comp (pullbackChainMap hf1 CovB CovA r1 hr1) =
    (pullbackChainMap hg2 CovD CovC q2 hq2).comp (pullbackChainMap hf2 CovC CovA r2 hr2) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat deg =>
    refine LinearMap.ext fun c => ?_; funext p q h α
    change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
      deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    have hα : (r1 ∘ q1) ∘ α = (r2 ∘ q2) ∘ α := congrArg (· ∘ α) hidx
    have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin CovA.m) (hγ : γ₁ = γ₂)
        (k1 : CovD.inter α ≤ g1 ⁻¹ᵁ CovB.inter (q1 ∘ α))
        (k2 : CovB.inter (q1 ∘ α) ≤ f1 ⁻¹ᵁ CovA.inter γ₁)
        (k3 : CovD.inter α ≤ g2 ⁻¹ᵁ CovC.inter (q2 ∘ α))
        (k4 : CovC.inter (q2 ∘ α) ≤ f2 ⁻¹ᵁ CovA.inter γ₂),
        deRhamMap ((secPullback hg1 k1).comp (secPullback hf1 k2)) p (c p q h γ₁) =
        deRhamMap ((secPullback hg2 k3).comp (secPullback hf2 k4)) p (c p q h γ₂) := by
      intro γ₁ γ₂ hγ k1 k2 k3 k4; subst hγ
      refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
      ext a
      change (f1.appLE _ _ k2 ≫ g1.appLE _ _ k1).hom a =
        (f2.appLE _ _ k4 ≫ g2.appLE _ _ k3).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have hf : ∀ (m₁ m₂ : D ⟶ A) (hm : m₁ = m₂)
          (t1 : CovD.inter α ≤ m₁ ⁻¹ᵁ CovA.inter γ₁)
          (t2 : CovD.inter α ≤ m₂ ⁻¹ᵁ CovA.inter γ₁),
          (m₁.appLE _ _ t1).hom a = (m₂.appLE _ _ t2).hom a := by
        intro m₁ m₂ hm t1 t2; subst hm; rfl
      exact hf _ _ hsq _ _
    exact haux _ _ hα _ _ _ _

/-- Transferring `IsQuasiIso` of a `fibMap` across 4 scheme isomorphisms! -/
lemma fibMap_isQuasiIso_iff_of_isos
    {X₁ U₁ X₂ U₂ X₁' U₁' X₂' U₂' : Scheme.{u}}
    [X₁.IsSeparated] [U₁.IsSeparated] [X₂.IsSeparated] [U₂.IsSeparated]
    [X₁'.IsSeparated] [U₁'.IsSeparated] [X₂'.IsSeparated] [U₂'.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)}
    {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {sX₁' : X₁' ⟶ Spec (CommRingCat.of K)} {sU₁' : U₁' ⟶ Spec (CommRingCat.of K)}
    {sX₂' : X₂' ⟶ Spec (CommRingCat.of K)} {sU₂' : U₂' ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} {fX : X₂ ⟶ X₁} {fU : U₂ ⟶ U₁}
    (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂) (hfX : fX ≫ sX₁ = sX₂) (hfU : fU ≫ sU₁ = sU₂)
    (hsq : fU ≫ j₁ = j₂ ≫ fX)
    {j₁' : U₁' ⟶ X₁'} {j₂' : U₂' ⟶ X₂'} {fX' : X₂' ⟶ X₁'} {fU' : U₂' ⟶ U₁'}
    (hj₁' : j₁' ≫ sX₁' = sU₁') (hj₂' : j₂' ≫ sX₂' = sU₂')
    (hfX' : fX' ≫ sX₁' = sX₂') (hfU' : fU' ≫ sU₁' = sU₂')
    (hsq' : fU' ≫ j₁' = j₂' ≫ fX')
    (eX₁ : X₁' ≅ X₁) (eU₁ : U₁' ≅ U₁) (eX₂ : X₂' ≅ X₂) (eU₂ : U₂' ≅ U₂)
    (heX₁ : eX₁.hom ≫ sX₁ = sX₁') (heU₁ : eU₁.hom ≫ sU₁ = sU₁')
    (heX₂ : eX₂.hom ≫ sX₂ = sX₂') (heU₂ : eU₂.hom ≫ sU₂ = sU₂')
    (hj₁_sq : j₁' ≫ eX₁.hom = eU₁.hom ≫ j₁) (hj₂_sq : j₂' ≫ eX₂.hom = eU₂.hom ≫ j₂)
    (hfX_sq : fX' ≫ eX₁.hom = eX₂.hom ≫ fX) (hfU_sq : fU' ≫ eU₁.hom = eU₂.hom ≫ fU)
    (CovX₁ : FinAffineCover X₁) (CovU₁ : FinAffineCover U₁)
    (CovX₂ : FinAffineCover X₂) (CovU₂ : FinAffineCover U₂)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j₁ ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j₂ ⁻¹ᵁ CovX₂.open_ (ρ₂ i))
    (πX : Fin CovX₂.m → Fin CovX₁.m) (hπX : ∀ i, CovX₂.open_ i ≤ fX ⁻¹ᵁ CovX₁.open_ (πX i))
    (πU : Fin CovU₂.m → Fin CovU₁.m) (hπU : ∀ i, CovU₂.open_ i ≤ fU ⁻¹ᵁ CovU₁.open_ (πU i))
    (hidx : πX ∘ ρ₂ = ρ₁ ∘ πU)
    (hρ₁' : ∀ i, (CovU₁.pullbackIso eU₁).open_ i ≤ j₁' ⁻¹ᵁ (CovX₁.pullbackIso eX₁).open_ (ρ₁ i))
    (hρ₂' : ∀ i, (CovU₂.pullbackIso eU₂).open_ i ≤ j₂' ⁻¹ᵁ (CovX₂.pullbackIso eX₂).open_ (ρ₂ i))
    (hπX' : ∀ i, (CovX₂.pullbackIso eX₂).open_ i ≤ fX' ⁻¹ᵁ (CovX₁.pullbackIso eX₁).open_ (πX i))
    (hπU' : ∀ i, (CovU₂.pullbackIso eU₂).open_ i ≤ fU' ⁻¹ᵁ (CovU₁.pullbackIso eU₁).open_ (πU i)) :
    (KComplex.fibMap
        (pullbackChainMap hfX CovX₂ CovX₁ πX hπX)
        (pullbackChainMap hfU CovU₂ CovU₁ πU hπU)
        (pullbackChainMap_comm_sq hfX hj₁ hj₂ hfU hsq.symm CovX₁ CovX₂ CovU₁ CovU₂
          πX hπX ρ₁ hρ₁ ρ₂ hρ₂ πU hπU hidx)).IsQuasiIso ↔
    (KComplex.fibMap
        (pullbackChainMap hfX' (CovX₂.pullbackIso eX₂) (CovX₁.pullbackIso eX₁) πX hπX')
        (pullbackChainMap hfU' (CovU₂.pullbackIso eU₂) (CovU₁.pullbackIso eU₁) πU hπU')
        (pullbackChainMap_comm_sq hfX' hj₁' hj₂' hfU' hsq'.symm
          (CovX₁.pullbackIso eX₁) (CovX₂.pullbackIso eX₂)
          (CovU₁.pullbackIso eU₁) (CovU₂.pullbackIso eU₂)
          πX hπX' ρ₁ hρ₁' ρ₂ hρ₂' πU hπU' hidx)).IsQuasiIso := by
  let pX₁ := pullbackChainMap heX₁ (CovX₁.pullbackIso eX₁) CovX₁ id (fun _ => le_refl _)
  let pU₁ := pullbackChainMap heU₁ (CovU₁.pullbackIso eU₁) CovU₁ id (fun _ => le_refl _)
  let pX₂ := pullbackChainMap heX₂ (CovX₂.pullbackIso eX₂) CovX₂ id (fun _ => le_refl _)
  let pU₂ := pullbackChainMap heU₂ (CovU₂.pullbackIso eU₂) CovU₂ id (fun _ => le_refl _)
  let r1 := KComplex.fibMap pX₁ pU₁
    (pullbackChainMap_comm_sq heX₁ hj₁ hj₁' heU₁ hj₁_sq CovX₁ (CovX₁.pullbackIso eX₁)
      CovU₁ (CovU₁.pullbackIso eU₁) id (fun _ => le_refl _) ρ₁ hρ₁ ρ₁ hρ₁' id (fun _ => le_refl _)
      rfl)
  let r2 := KComplex.fibMap pX₂ pU₂
    (pullbackChainMap_comm_sq heX₂ hj₂ hj₂' heU₂ hj₂_sq CovX₂ (CovX₂.pullbackIso eX₂)
      CovU₂ (CovU₂.pullbackIso eU₂) id (fun _ => le_refl _) ρ₂ hρ₂ ρ₂ hρ₂' id (fun _ => le_refl _)
      rfl)
  have hr1 : r1.IsQuasiIso := KComplex.fibMap_isQuasiIso pX₁ pU₁ _
    (pullbackChainMap_iso_isQuasiIso eX₁ heX₁ CovX₁)
    (pullbackChainMap_iso_isQuasiIso eU₁ heU₁ CovU₁)
  have hr2 : r2.IsQuasiIso := KComplex.fibMap_isQuasiIso pX₂ pU₂ _
    (pullbackChainMap_iso_isQuasiIso eX₂ heX₂ CovX₂)
    (pullbackChainMap_iso_isQuasiIso eU₂ heU₂ CovU₂)
  have hfaceX := pullbackChainMap_comm_sq heX₁ hfX hfX' heX₂ hfX_sq
    CovX₁ (CovX₁.pullbackIso eX₁) CovX₂ (CovX₂.pullbackIso eX₂)
    id (fun _ => le_refl _) πX hπX πX hπX' id (fun _ => le_refl _) rfl
  have hfaceU := pullbackChainMap_comm_sq heU₁ hfU hfU' heU₂ hfU_sq
    CovU₁ (CovU₁.pullbackIso eU₁) CovU₂ (CovU₂.pullbackIso eU₂)
    id (fun _ => le_refl _) πU hπU πU hπU' id (fun _ => le_refl _) rfl
  set m1 := KComplex.fibMap
    (pullbackChainMap hfX CovX₂ CovX₁ πX hπX) (pullbackChainMap hfU CovU₂ CovU₁ πU hπU) _
  set m2 := KComplex.fibMap
    (pullbackChainMap hfX' (CovX₂.pullbackIso eX₂) (CovX₁.pullbackIso eX₁) πX hπX')
    (pullbackChainMap hfU' (CovU₂.pullbackIso eU₂) (CovU₁.pullbackIso eU₁) πU hπU') _
  have hcube : m2.comp r1 = r2.comp m1 := by
    apply KChainMap.ext; intro d; refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f d) hfaceX) p.1
    · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) hfaceU) p.2
  constructor
  · intro hm1 n
    have hcomp : m2.mapH n ∘ r1.mapH n = r2.mapH n ∘ m1.mapH n := by
      have h := congrArg (fun φ => φ.mapH n) hcube
      rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
      exact congrArg DFunLike.coe h
    exact (Function.Bijective.of_comp_iff _ (hr1 n)).mp (hcomp ▸ (hr2 n).comp (hm1 n))
  · intro hm2 n
    have hcomp : r2.mapH n ∘ m1.mapH n = m2.mapH n ∘ r1.mapH n := by
      have h := congrArg (fun φ => φ.mapH n) hcube.symm
      rw [KChainMap.mapH_comp, KChainMap.mapH_comp] at h
      exact congrArg DFunLike.coe h
    exact (Function.Bijective.of_comp_iff' (hr2 n) _).mp (hcomp ▸ (hm2 n).comp (hr1 n))

end ExcisionHelpers

end HodgeComputer.CechDeRham


