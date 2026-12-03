-- Prove2me | solution 1 for HodgeComputer.Formal.CechDeRham.purityKunneth_openUnion_exc
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:32:57.241945+00:00
-- url     : https://prove2.me/submissions/8c255cd4-785e-4a49-a689-ef48350c05b2

import Definitions.hex_f0.hex_97.Def_HodgeComputerFormal_CechDeRham_PurityKunneth
import Definitions.hex_a5.hex_b7.Def_HodgeComputerFormal_CechDeRham_KunnethMayerVietorisAPI
import Definitions.hex_26.hex_59.Def_HodgeComputerFormal_CechDeRham_SupportExcisionAPI

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace TensorProduct

namespace HodgeComputer.CechDeRham

universe u

section ExcisionHelpers

variable {K : Type u} [CommRing K]

/-- Pull back a finite affine cover along a scheme isomorphism `e : A ≅ B`. -/
private def coverPullbackIso {A B : Scheme.{u}} (e : A ≅ B) (CovB : FinAffineCover B) :
    FinAffineCover A where
  m := CovB.m
  open_ i := e.hom ⁻¹ᵁ CovB.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf]
    have hrange : e.hom.opensRange = ⊤ := by
      apply Opens.ext; ext x
      change x ∈ Set.range e.hom ↔ True
      exact ⟨fun _ => trivial, fun _ => ⟨e.inv x, by
        rw [← Scheme.Hom.comp_apply, e.inv_hom_id]; rfl⟩⟩
    rw [hrange, top_inf_eq]
    exact CovB.isAffine i
  covers := by
    apply Opens.ext; ext x
    change x ∈ ⨆ i, e.hom ⁻¹ᵁ CovB.open_ i ↔ True
    simp only [Opens.mem_iSup, iff_true]
    have hx : e.hom x ∈ ⨆ i, CovB.open_ i := by rw [CovB.covers]; trivial
    rw [Opens.mem_iSup] at hx; exact hx

/-- Pullback along a scheme isomorphism `e : A ≅ B` on the pulled-back cover is a quasi-iso. -/
private lemma pullbackChainMap_isQuasiIso_of_iso {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    (e : A ≅ B) (he : e.hom ≫ sB = sA) (CovB : FinAffineCover B) :
    (pullbackChainMap he (coverPullbackIso e CovB) CovB id (fun _ => le_refl _)).IsQuasiIso := by
  let CovA := coverPullbackIso e CovB
  have he' : e.inv ≫ sA = sB := by
    rw [← he, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  have hinv : ∀ i, CovB.open_ i ≤ e.inv ⁻¹ᵁ CovA.open_ i := fun i x hx => by
    change e.hom (e.inv x) ∈ CovB.open_ i
    rw [← Scheme.Hom.comp_apply, e.inv_hom_id]
    exact hx
  let φ := pullbackChainMap he CovA CovB id (fun _ => le_refl _)
  let ψ := pullbackChainMap he' CovB CovA id hinv
  have hψφ : ψ.comp φ = KChainMap.id (cechDeRhamComplex sB CovB) := by
    refine (pullbackChainMap_comp he' he CovB CovA CovB id hinv id (fun _ => le_refl _)).trans ?_
    exact (pullbackChainMap_congr e.inv_hom_id _ (Category.id_comp sB) CovB CovB rfl _
      (fun _ => le_refl _)).trans (refinementMap_id sB CovB)
  have hφψ : φ.comp ψ = KChainMap.id (cechDeRhamComplex sA CovA) := by
    refine (pullbackChainMap_comp he he' CovA CovB CovA id (fun _ => le_refl _) id hinv).trans ?_
    exact (pullbackChainMap_congr e.hom_inv_id _ (Category.id_comp sA) CovA CovA rfl _
      (fun _ => le_refl _)).trans (refinementMap_id sA CovA)
  intro n
  refine ⟨Function.LeftInverse.injective (g := ψ.mapH n) fun x => ?_,
    Function.RightInverse.surjective (g := ψ.mapH n) fun y => ?_⟩
  · have := LinearMap.congr_fun (KChainMap.mapH_comp ψ φ n).symm x
    rw [hψφ, KChainMap.mapH_id] at this
    exact this
  · have := LinearMap.congr_fun (KChainMap.mapH_comp φ ψ n).symm y
    rw [hφψ, KChainMap.mapH_id] at this
    exact this

/-- Equality of composed `pullbackChainMap`s from equal scheme compositions and index maps. -/
private lemma pullbackChainMap_sq_eq {A B₁ B₂ C : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB₁ : B₁ ⟶ Spec (CommRingCat.of K)}
    {sB₂ : B₂ ⟶ Spec (CommRingCat.of K)} {sC : C ⟶ Spec (CommRingCat.of K)}
    {f₁ : A ⟶ B₁} {g₁ : B₁ ⟶ C} {f₂ : A ⟶ B₂} {g₂ : B₂ ⟶ C}
    (hf₁ : f₁ ≫ sB₁ = sA) (hg₁ : g₁ ≫ sC = sB₁)
    (hf₂ : f₂ ≫ sB₂ = sA) (hg₂ : g₂ ≫ sC = sB₂)
    (hmor : f₁ ≫ g₁ = f₂ ≫ g₂)
    (CovA : FinAffineCover A) (CovB₁ : FinAffineCover B₁) (CovB₂ : FinAffineCover B₂)
    (CovC : FinAffineCover C)
    (ρ₁ : Fin CovA.m → Fin CovB₁.m) (hρ₁ : ∀ i, CovA.open_ i ≤ f₁ ⁻¹ᵁ CovB₁.open_ (ρ₁ i))
    (σ₁ : Fin CovB₁.m → Fin CovC.m) (hσ₁ : ∀ i, CovB₁.open_ i ≤ g₁ ⁻¹ᵁ CovC.open_ (σ₁ i))
    (ρ₂ : Fin CovA.m → Fin CovB₂.m) (hρ₂ : ∀ i, CovA.open_ i ≤ f₂ ⁻¹ᵁ CovB₂.open_ (ρ₂ i))
    (σ₂ : Fin CovB₂.m → Fin CovC.m) (hσ₂ : ∀ i, CovB₂.open_ i ≤ g₂ ⁻¹ᵁ CovC.open_ (σ₂ i))
    (hidx : σ₁ ∘ ρ₁ = σ₂ ∘ ρ₂) :
    (pullbackChainMap hf₁ CovA CovB₁ ρ₁ hρ₁).comp (pullbackChainMap hg₁ CovB₁ CovC σ₁ hσ₁) =
      (pullbackChainMap hf₂ CovA CovB₂ ρ₂ hρ₂).comp (pullbackChainMap hg₂ CovB₂ CovC σ₂ hσ₂) := by
  rw [pullbackChainMap_comp, pullbackChainMap_comp]
  exact pullbackChainMap_congr hmor _ _ CovA CovC hidx _ _

/-- Equality of a `pullbackChainMap` composed with a `refinementMap` and a single `pullbackChainMap`. -/
private lemma pullbackChainMap_comp_refinement {A B : Scheme.{u}}
    {sA : A ⟶ Spec (CommRingCat.of K)} {sB : B ⟶ Spec (CommRingCat.of K)}
    {f : A ⟶ B} (hf : f ≫ sB = sA)
    (CovA : FinAffineCover A) (CovB CovB' : FinAffineCover B)
    (ρ : Fin CovA.m → Fin CovB'.m) (hρ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB'.open_ (ρ i))
    (r : Fin CovB'.m → Fin CovB.m) (hr : ∀ i, CovB'.open_ i ≤ CovB.open_ (r i))
    (ρ₀ : Fin CovA.m → Fin CovB.m) (hρ₀ : ∀ i, CovA.open_ i ≤ f ⁻¹ᵁ CovB.open_ (ρ₀ i))
    (hidx : r ∘ ρ = ρ₀) :
    (pullbackChainMap hf CovA CovB' ρ hρ).comp (refinementMap sB CovB CovB' r hr) =
      pullbackChainMap hf CovA CovB ρ₀ hρ₀ := by
  refine (pullbackChainMap_comp hf (Category.id_comp sB) CovA CovB' CovB ρ hρ r
    (fun j => hr j)).trans ?_
  exact pullbackChainMap_congr (Category.comp_id f) _ hf CovA CovB hidx _ hρ₀

/-- Excision quasi-isomorphism for any two opens `W₁, W₂ ⊆ P` with `W := W₁ ⊔ W₂` and any
intersection model `W₁₂` embedded into `W₁` and `W₂` via open immersions `j₁, j₂` with common
range `W₁ ⊓ W₂` in `P`. -/
lemma openUnion_excision_isQuasiIso {P W₁₂ : Scheme.{u}} [P.IsSeparated]
    (sP : P ⟶ Spec (CommRingCat.of K)) (W₁ W₂ : P.Opens)
    (j₁ : W₁₂ ⟶ W₁.toScheme) (j₂ : W₁₂ ⟶ W₂.toScheme)
    [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (hcomm : j₂ ≫ W₂.ι = j₁ ≫ W₁.ι)
    (hrange : (j₁ ≫ W₁.ι).opensRange = W₁ ⊓ W₂)
    (CovW : FinAffineCover (W₁ ⊔ W₂).toScheme)
    (CovW₁ : FinAffineCover W₁.toScheme)
    (CovW₂ : FinAffineCover W₂.toScheme)
    (CovW₁₂ : FinAffineCover W₁₂)
    (i₁ : Fin CovW₁.m → Fin CovW.m)
    (hi₁ : ∀ k, CovW₁.open_ k ≤ (P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW.open_ (i₁ k))
    (i₂ : Fin CovW₂.m → Fin CovW.m)
    (hi₂ : ∀ k, CovW₂.open_ k ≤ (P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) ⁻¹ᵁ CovW.open_ (i₂ k))
    (ρ₁ : Fin CovW₁₂.m → Fin CovW₁.m) (hρ₁ : ∀ k, CovW₁₂.open_ k ≤ j₁ ⁻¹ᵁ CovW₁.open_ (ρ₁ k))
    (ρ₂ : Fin CovW₁₂.m → Fin CovW₂.m) (hρ₂ : ∀ k, CovW₁₂.open_ k ≤ j₂ ⁻¹ᵁ CovW₂.open_ (ρ₂ k))
    (hidx : i₂ ∘ ρ₂ = i₁ ∘ ρ₁)
    (hsq : (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₂ hρ₂).comp
      (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂) =
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁).comp
      (pullbackChainMap (f := P.homOfLE (le_sup_left : W₁ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₁ CovW i₁ hi₁)) :
    (KComplex.fibMap
      (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W₁ ⊔ W₂)) (sY := (W₁ ⊔ W₂).ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂)
      (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁)
      hsq).IsQuasiIso := by
  let W : P.Opens := W₁ ⊔ W₂
  let Ua : W.toScheme.Opens := W.ι ⁻¹ᵁ W₁
  let Va : W.toScheme.Opens := W.ι ⁻¹ᵁ W₂
  have hUVa : Ua ⊔ Va = ⊤ := by
    apply Opens.ext; ext x
    exact ⟨fun _ => trivial, fun _ => x.2⟩
  -- Canonical isomorphisms `Ua ≅ W₁`, `Va ≅ W₂`, `Ua ⊓ Va ≅ W₁₂` over `W.toScheme`:
  let e₁ : Ua.toScheme ≅ W₁.toScheme :=
    IsOpenImmersion.isoOfRangeEq (Ua.ι ≫ W.ι) W₁.ι (by
      have hr : (Ua.ι ≫ W.ι).opensRange = W₁.ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr le_sup_left]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun O : P.Opens => (O : Set P)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have he₁_P : e₁.hom ≫ W₁.ι = Ua.ι ≫ W.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he₁_W : e₁.hom ≫ P.homOfLE (le_sup_left : W₁ ≤ W) = Ua.ι := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, he₁_P]
  let e₂ : Va.toScheme ≅ W₂.toScheme :=
    IsOpenImmersion.isoOfRangeEq (Va.ι ≫ W.ι) W₂.ι (by
      have hr : (Va.ι ≫ W.ι).opensRange = W₂.ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
          Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          Scheme.Opens.opensRange_ι, inf_eq_right.mpr le_sup_right]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun O : P.Opens => (O : Set P)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have he₂_P : e₂.hom ≫ W₂.ι = Va.ι ≫ W.ι := IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he₂_W : e₂.hom ≫ P.homOfLE (le_sup_right : W₂ ≤ W) = Va.ι := by
    rw [← cancel_mono W.ι, Category.assoc, Scheme.homOfLE_ι, he₂_P]
  let e₁₂ : (Ua ⊓ Va).toScheme ≅ W₁₂ :=
    IsOpenImmersion.isoOfRangeEq ((Ua ⊓ Va).ι ≫ W.ι) (j₁ ≫ W₁.ι) (by
      have hr : ((Ua ⊓ Va).ι ≫ W.ι).opensRange = (j₁ ≫ W₁.ι).opensRange := by
        rw [hrange, Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
        have hpre : Ua ⊓ Va = W.ι ⁻¹ᵁ (W₁ ⊓ W₂) := rfl
        rw [hpre, Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
          inf_eq_right.mpr (inf_le_left.trans le_sup_left)]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun O : P.Opens => (O : Set P)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have he₁₂_P : e₁₂.hom ≫ j₁ ≫ W₁.ι = (Ua ⊓ Va).ι ≫ W.ι :=
    IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
  have he₁₂_1 : e₁₂.hom ≫ j₁ = W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua) ≫ e₁.hom := by
    rw [← cancel_mono W₁.ι, Category.assoc, Category.assoc, he₁₂_P, he₁_P, ← Category.assoc,
      Scheme.homOfLE_ι]
  have he₁₂_2 : e₁₂.hom ≫ j₂ = W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va) ≫ e₂.hom := by
    rw [← cancel_mono W₂.ι, Category.assoc, Category.assoc, hcomm, he₁₂_P, he₂_P, ← Category.assoc,
      Scheme.homOfLE_ι]
  -- Build the pulled-back `ExcisionCoverQuad Ua Va` on `W.toScheme`:
  let CovUa := coverPullbackIso e₁ CovW₁
  let CovVa := coverPullbackIso e₂ CovW₂
  let CovUVa := coverPullbackIso e₁₂ CovW₁₂
  let Q : ExcisionCoverQuad Ua Va := {
    CovX := CovW
    CovU := CovUa
    CovV := CovVa
    CovUV := CovUVa
    ρX := i₁
    hρX := fun k x hx => by
      have h1 := hi₁ k hx
      change Ua.ι x ∈ CovW.open_ (i₁ k)
      rw [← he₁_W]
      exact h1
    ρV := ρ₂
    hρV := fun k x hx => by
      have h1 := hρ₂ k hx
      change e₂.hom (W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va) x) ∈ CovW₂.open_ (ρ₂ k)
      rw [← Scheme.Hom.comp_apply, ← he₁₂_2, Scheme.Hom.comp_apply]
      exact h1
    πV := i₂
    hπV := fun k x hx => by
      have h1 := hi₂ k hx
      change Va.ι x ∈ CovW.open_ (i₂ k)
      rw [← he₂_W]
      exact h1
    πUV := ρ₁
    hπUV := fun k x hx => by
      have h1 := hρ₁ k hx
      change e₁.hom (W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua) x) ∈ CovW₁.open_ (ρ₁ k)
      rw [← Scheme.Hom.comp_apply, ← he₁₂_1, Scheme.Hom.comp_apply]
      exact h1
    hidx := hidx }
  have hQ_qis : (Q.map (W.ι ≫ sP)).IsQuasiIso :=
    ExcisionCoverQuad.isQuasiIso_of_sup_eq_top (W.ι ≫ sP) hUVa Q
  -- Compare `fibMap` with `Q.map` along the isomorphism chain maps `(id, φ₁, φ₂, φ₁₂)`:
  have he₁_s : e₁.hom ≫ W₁.ι ≫ sP = Ua.ι ≫ W.ι ≫ sP := by
    rw [← Category.assoc, he₁_P, Category.assoc]
  have he₂_s : e₂.hom ≫ W₂.ι ≫ sP = Va.ι ≫ W.ι ≫ sP := by
    rw [← Category.assoc, he₂_P, Category.assoc]
  have he₁₂_s : e₁₂.hom ≫ j₁ ≫ W₁.ι ≫ sP = (Ua ⊓ Va).ι ≫ W.ι ≫ sP := by
    rw [← Category.assoc j₁, ← Category.assoc, he₁₂_P, Category.assoc]
  let φ₁ := pullbackChainMap he₁_s CovUa CovW₁ id (fun _ => le_refl _)
  let φ₂ := pullbackChainMap he₂_s CovVa CovW₂ id (fun _ => le_refl _)
  let φ₁₂ := pullbackChainMap he₁₂_s CovUVa CovW₁₂ id (fun _ => le_refl _)
  have hφ₁ : φ₁.IsQuasiIso := pullbackChainMap_isQuasiIso_of_iso e₁ he₁_s CovW₁
  have hφ₂ : φ₂.IsQuasiIso := pullbackChainMap_isQuasiIso_of_iso e₂ he₂_s CovW₂
  have hφ₁₂ : φ₁₂.IsQuasiIso := pullbackChainMap_isQuasiIso_of_iso e₁₂ he₁₂_s CovW₁₂
  have hsq1 : (pullbackChainMap (f := Ua.ι) (sY := W.ι ≫ sP) rfl CovUa CovW i₁ Q.hρX).comp
      (KChainMap.id (cechDeRhamComplex (W.ι ≫ sP) CovW)) =
      φ₁.comp (pullbackChainMap (f := P.homOfLE (le_sup_left : W₁ ≤ W)) (sY := W.ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₁ CovW i₁ hi₁) := by
    refine (KChainMap.comp_id _).trans ?_
    refine ((pullbackChainMap_comp he₁_s (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovUa CovW₁ CovW id (fun _ => le_refl _) i₁ hi₁).trans ?_).symm
    exact pullbackChainMap_congr he₁_W _ rfl CovUa CovW rfl _ Q.hρX
  have hsq2 : (pullbackChainMap (f := W.toScheme.homOfLE (inf_le_right : Ua ⊓ Va ≤ Va))
      (sY := Va.ι ≫ W.ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovUVa CovVa ρ₂ Q.hρV).comp φ₂ =
      φ₁₂.comp (pullbackChainMap (f := j₂) (sY := W₂.ι ≫ sP)
        (by rw [← Category.assoc, hcomm, Category.assoc]) CovW₁₂ CovW₂ ρ₂ hρ₂) :=
    pullbackChainMap_sq_eq _ _ _ _ he₁₂_2.symm CovUVa CovVa CovW₁₂ CovW₂ _ _ _ _ _ _ _ _ rfl
  let αL := KComplex.fibMap (KChainMap.id (cechDeRhamComplex (W.ι ≫ sP) CovW)) φ₁ hsq1
  let αR := KComplex.fibMap φ₂ φ₁₂ hsq2
  have hαL : αL.IsQuasiIso :=
    KComplex.fibMap_isQuasiIso _ _ hsq1 (fun n => by rw [KChainMap.mapH_id]; exact Function.bijective_id) hφ₁
  have hαR : αR.IsQuasiIso := KComplex.fibMap_isQuasiIso _ _ hsq2 hφ₂ hφ₁₂
  have hsq_top : (pullbackChainMap (f := Va.ι) (sY := W.ι ≫ sP) rfl CovVa CovW i₂ Q.hπV).comp
      (KChainMap.id (cechDeRhamComplex (W.ι ≫ sP) CovW)) =
      φ₂.comp (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W)) (sY := W.ι ≫ sP)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂) := by
    refine (KChainMap.comp_id _).trans ?_
    refine ((pullbackChainMap_comp he₂_s (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovVa CovW₂ CovW id (fun _ => le_refl _) i₂ hi₂).trans ?_).symm
    exact pullbackChainMap_congr he₂_W _ rfl CovVa CovW rfl _ Q.hπV
  have hsq_bot : (pullbackChainMap (f := W.toScheme.homOfLE (inf_le_left : Ua ⊓ Va ≤ Ua))
      (sY := Ua.ι ≫ W.ι ≫ sP) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      CovUVa CovUa ρ₁ Q.hπUV).comp φ₁ =
      φ₁₂.comp (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁) :=
    pullbackChainMap_sq_eq _ _ _ _ he₁₂_1.symm CovUVa CovUa CovW₁₂ CovW₁ _ _ _ _ _ _ _ _ rfl
  have hsq_fib : αR.comp
      (KComplex.fibMap
        (pullbackChainMap (f := P.homOfLE (le_sup_right : W₂ ≤ W)) (sY := W.ι ≫ sP)
          (by rw [← Category.assoc, Scheme.homOfLE_ι]) CovW₂ CovW i₂ hi₂)
        (pullbackChainMap (f := j₁) (sY := W₁.ι ≫ sP) rfl CovW₁₂ CovW₁ ρ₁ hρ₁)
        hsq) =
      (Q.map (W.ι ≫ sP)).comp αL := by
    apply KChainMap.ext; intro n
    refine LinearMap.ext fun p => Prod.ext ?_ ?_
    · exact (LinearMap.congr_fun (congrArg (fun φ => φ.f n) hsq_top) p.1).symm
    · exact (LinearMap.congr_fun (congrArg (fun φ => φ.f (n - 1)) hsq_bot) p.2).symm
  exact KChainMap.isQuasiIso_of_square hsq_fib hαL hQ_qis hαR

end ExcisionHelpers

end HodgeComputer.CechDeRham

end

universe u

theorem solution : HodgeComputer.CechDeRham.PurityKunnethOpenUnionExcProp.{u} :=
  @HodgeComputer.CechDeRham.openUnion_excision_isQuasiIso.{u}
