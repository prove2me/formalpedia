-- Prove2me | Definitions.hex_21.hex_f1.Def_HodgeComputerFormal_CechDeRham_Support2b
-- name    : HodgeComputerFormal_CechDeRham_Support2b
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:15:18.263639+00:00
-- url     : https://prove2.me/theorems/21f1fa42-7d19-5868-9fba-db2a6fd01827
-- title:
--   HodgeComputer definitions: CechDeRham Support2b
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_Support2b` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_2d.hex_15.Def_HodgeComputerFormal_CechDeRham_Support2a

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section SupportedCohomologyB

variable {K : Type u} [CommRing K]

def supportRestrictChainMap {X U W : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (CovX : FinAffineCover X) (CovU : FinAffineCover U) (CovW : FinAffineCover W)
    (ρU : Fin CovU.m → Fin CovX.m) (hρU : ∀ i, CovU.open_ i ≤ jU ⁻¹ᵁ CovX.open_ (ρU i))
    (ρW : Fin CovW.m → Fin CovU.m) (hρW : ∀ i, CovW.open_ i ≤ jW ⁻¹ᵁ CovU.open_ (ρW i)) :
    KChainMap
      (supportComplex (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovX CovW (ρU ∘ ρW)
        (fun i => (hρW i).trans (fun _ hx => hρU (ρW i) hx)))
      (supportComplex hjW CovU CovW ρW hρW) :=
  KComplex.fibMap
    (φ₁ := pullbackChainMap (f := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) CovW CovX (ρU ∘ ρW)
      (fun i => (hρW i).trans (fun _ hx => hρU (ρW i) hx)))
    (φ₂ := pullbackChainMap hjW CovW CovU ρW hρW)
    (pullbackChainMap hjU CovU CovX ρU hρU)
    (KChainMap.id (cechDeRhamComplex sW CovW))
    (by
      rw [KChainMap.id_comp]
      exact pullbackChainMap_comp hjW hjU CovW CovU CovX ρW hρW ρU hρU)

/-- Closed-triple restriction map `H^n_{X \ W}(X) →ₗ[K] H^n_{U \ W}(U)` for `W ⟶ U ⟶ X`. -/
def H_dR_support_restrict {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ) :
    H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n →ₗ[K]
      H_dR_support hjW hU hW n :=
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  let e1 := H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
    CovX CovW (ρU ∘ ρW) hρWU n
  let e2 := H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n
  e2.toLinearMap ∘ₗ
    (supportRestrictChainMap hjU hjW CovX CovU CovW ρU hρU ρW hρW).mapH n ∘ₗ
    e1.symm.toLinearMap

/-- `H_dR_support_restrict` commutes with `H_dR_support_to_H_dR` and `H_dR_pullback jU`! -/
lemma H_dR_support_to_H_dR_restrict {X U W : Scheme.{u}}
    [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {sW : W ⟶ Spec (CommRingCat.of K)}
    {jU : U ⟶ X} {jW : W ⟶ U} (hjU : jU ≫ sX = sU) (hjW : jW ≫ sU = sW)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (hW : Nonempty (FinAffineCover W)) (n : ℤ)
    (z : H_dR_support (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n) :
    H_dR_support_to_H_dR hjW hU hW n (H_dR_support_restrict hjU hjW hX hU hW n z) =
      H_dR_pullback hjU hU hX n
        (H_dR_support_to_H_dR (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW n z) := by
  let CovX := Classical.choice hX
  let exU := FinAffineCover.exists_refining_preimage hU jU CovX
  let CovU := exU.choose
  let ρU := exU.choose_spec.choose
  let hρU := exU.choose_spec.choose_spec
  let exW := FinAffineCover.exists_refining_preimage hW jW CovU
  let CovW := exW.choose
  let ρW := exW.choose_spec.choose
  let hρW := exW.choose_spec.choose_spec
  let hρWU : ∀ i, CovW.open_ i ≤ (jW ≫ jU) ⁻¹ᵁ CovX.open_ ((ρU ∘ ρW) i) := fun i =>
    (hρW i).trans (fun _ hx => hρU (ρW i) hx)
  let e1 := H_dR_support_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
    CovX CovW (ρU ∘ ρW) hρWU n
  let e2 := H_dR_support_equiv hjW hU hW CovU CovW ρW hρW n
  let fComp := supportRestrictChainMap hjU hjW CovX CovU CovW ρU hρU ρW hρW
  set z' := e1.symm z
  have hz : e1 z' = z := e1.apply_symm_apply z
  have hres : H_dR_support_restrict hjU hjW hX hU hW n (e1 z') = e2 (fComp.mapH n z') := by
    change e2 (fComp.mapH n (e1.symm (e1 z'))) = e2 (fComp.mapH n z')
    rw [e1.symm_apply_apply]
  rw [← hz, hres,
      H_dR_support_to_H_dR_equiv hjW hU hW CovU CovW ρW hρW n,
      H_dR_support_to_H_dR_equiv (j := jW ≫ jU) (by rw [Category.assoc, hjU, hjW]) hX hW
        CovX CovW (ρU ∘ ρW) hρWU n,
      H_dR_pullback_eq_pullbackChainMap hjU hU hX CovU CovX ρU hρU n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  congr 1
  exact KComplex.fibMap_proj_mapH (pullbackChainMap hjU CovU CovX ρU hρU)
    (KChainMap.id (cechDeRhamComplex sW CovW)) _ n z'

def H_dR_support_of_ker_cocycle {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i))
    (n : ℤ) (c : (cechDeRhamComplex sX CovX).obj n)
    (hc : (cechDeRhamComplex sX CovX).d n c = 0)
    (hker : (pullbackChainMap hj CovU CovX ρ hρ).f n c = 0) :
    H_dR_support hj hX hU n :=
  let c0 : (KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).obj n :=
    ⟨c, LinearMap.mem_ker.mpr hker⟩
  H_dR_support_equiv hj hX hU CovX CovU ρ hρ n
    ((KComplex.kerToFib (pullbackChainMap hj CovU CovX ρ hρ)).mapH n
      ((KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).mkH n c0 (Subtype.ext hc)))

lemma H_dR_support_to_H_dR_of_ker_cocycle {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i))
    (n : ℤ) (c : (cechDeRhamComplex sX CovX).obj n)
    (hc : (cechDeRhamComplex sX CovX).d n c = 0)
    (hker : (pullbackChainMap hj CovU CovX ρ hρ).f n c = 0) :
    H_dR_support_to_H_dR hj hX hU n
        (H_dR_support_of_ker_cocycle hj hX hU CovX CovU ρ hρ n c hc hker) =
      H_dR_equiv sX hX CovX n ((cechDeRhamComplex sX CovX).mkH n c hc) := by
  let c0 : (KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).obj n :=
    ⟨c, LinearMap.mem_ker.mpr hker⟩
  let z0 : (supportComplex hj CovX CovU ρ hρ).H n :=
    (KComplex.kerToFib (pullbackChainMap hj CovU CovX ρ hρ)).mapH n
      ((KComplex.ker (pullbackChainMap hj CovU CovX ρ hρ)).mkH n c0 (Subtype.ext hc))
  change H_dR_support_to_H_dR hj hX hU n (H_dR_support_equiv hj hX hU CovX CovU ρ hρ n z0) = _
  rw [H_dR_support_to_H_dR_equiv hj hX hU CovX CovU ρ hρ n z0]
  rfl

def H_dR_support_iso {X₁ X₂ U₁ U₂ : Scheme.{u}}
    [X₁.IsSeparated] [X₂.IsSeparated] [U₁.IsSeparated] [U₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    {sU₁ : U₁ ⟶ Spec (CommRingCat.of K)} {sU₂ : U₂ ⟶ Spec (CommRingCat.of K)}
    {j₁ : U₁ ⟶ X₁} {j₂ : U₂ ⟶ X₂} (hj₁ : j₁ ≫ sX₁ = sU₁) (hj₂ : j₂ ≫ sX₂ = sU₂)
    (eX : X₁ ≅ X₂) (eU : U₁ ≅ U₂) (heX : eX.hom ≫ sX₂ = sX₁) (heU : eU.hom ≫ sU₂ = sU₁)
    (hsq : eU.hom ≫ j₂ = j₁ ≫ eX.hom)
    (hX₁ : Nonempty (FinAffineCover X₁)) (hX₂ : Nonempty (FinAffineCover X₂))
    (hU₁ : Nonempty (FinAffineCover U₁)) (hU₂ : Nonempty (FinAffineCover U₂)) (n : ℤ) :
    H_dR_support hj₂ hX₂ hU₂ n ≃ₗ[K] H_dR_support hj₁ hX₁ hU₁ n :=
  let CovX₂ := Classical.choice hX₂
  let exU₂ := FinAffineCover.exists_refining_preimage hU₂ j₂ CovX₂
  let CovU₂ := exU₂.choose
  let ρ₂ := exU₂.choose_spec.choose
  let hρ₂ := exU₂.choose_spec.choose_spec
  -- Pull back `CovX₂` along `eX.hom` and `CovU₂` along `eU.hom` (isos preserve `IsAffineOpen`!):
  let CovX₁ : FinAffineCover X₁ :=
    { m := CovX₂.m
      open_ := fun i => eX.hom ⁻¹ᵁ CovX₂.open_ i
      isAffine := fun i => by
        rw [← eX.hom.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf]
        have hrange : eX.hom.opensRange = ⊤ := by
          apply Opens.ext; ext x
          change x ∈ Set.range eX.hom ↔ True
          exact ⟨fun _ => trivial, fun _ => ⟨eX.inv x, by
            rw [← Scheme.Hom.comp_apply, eX.inv_hom_id]; rfl⟩⟩
        rw [hrange, top_inf_eq]
        exact CovX₂.isAffine i
      covers := by
        apply Opens.ext; ext x
        change x ∈ ⨆ i, eX.hom ⁻¹ᵁ CovX₂.open_ i ↔ True
        simp only [Opens.mem_iSup, iff_true]
        have hx : eX.hom x ∈ ⨆ i, CovX₂.open_ i := by rw [CovX₂.covers]; trivial
        rw [Opens.mem_iSup] at hx; exact hx }
  let CovU₁ : FinAffineCover U₁ :=
    { m := CovU₂.m
      open_ := fun i => eU.hom ⁻¹ᵁ CovU₂.open_ i
      isAffine := fun i => by
        rw [← eU.hom.isAffineOpen_iff_of_isOpenImmersion,
            Scheme.Hom.image_preimage_eq_opensRange_inf]
        have hrange : eU.hom.opensRange = ⊤ := by
          apply Opens.ext; ext x
          change x ∈ Set.range eU.hom ↔ True
          exact ⟨fun _ => trivial, fun _ => ⟨eU.inv x, by
            rw [← Scheme.Hom.comp_apply, eU.inv_hom_id]; rfl⟩⟩
        rw [hrange, top_inf_eq]
        exact CovU₂.isAffine i
      covers := by
        apply Opens.ext; ext x
        change x ∈ ⨆ i, eU.hom ⁻¹ᵁ CovU₂.open_ i ↔ True
        simp only [Opens.mem_iSup, iff_true]
        have hx : eU.hom x ∈ ⨆ i, CovU₂.open_ i := by rw [CovU₂.covers]; trivial
        rw [Opens.mem_iSup] at hx; exact hx }
  let hρ₁ : ∀ i, CovU₁.open_ i ≤ j₁ ⁻¹ᵁ CovX₁.open_ (ρ₂ i) := fun i x hx => by
    change eX.hom (j₁ x) ∈ CovX₂.open_ (ρ₂ i)
    have hpt : eX.hom (j₁ x) = j₂ (eU.hom x) := by
      rw [← Scheme.Hom.comp_apply, ← hsq, Scheme.Hom.comp_apply]
    rw [hpt]
    exact hρ₂ i hx
  let pX := pullbackChainMap heX CovX₁ CovX₂ id (fun _ => le_refl _)
  let pU := pullbackChainMap heU CovU₁ CovU₂ id (fun _ => le_refl _)
  have hpX_qis : pX.IsQuasiIso := fun d => by
    have hinv : eX.inv ≫ sX₁ = sX₂ := by
      rw [← heX, ← Category.assoc, eX.inv_hom_id, Category.id_comp]
    have hbi : Function.Bijective (H_dR_pullback heX hX₁ hX₂ d) := by
      refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv hX₂ hX₁ d) fun x => ?_,
        Function.RightInverse.surjective (g := H_dR_pullback hinv hX₂ hX₁ d) fun y => ?_⟩
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : X₂ ⟶ X₂) (hg : g = 𝟙 X₂) (hgs : g ≫ sX₂ = sX₂),
            H_dR_pullback hgs hX₂ hX₂ d x = x := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eX.inv ≫ eX.hom) eX.inv_hom_id _
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : X₁ ⟶ X₁) (hg : g = 𝟙 X₁) (hgs : g ≫ sX₁ = sX₁),
            H_dR_pullback hgs hX₁ hX₁ d y = y := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eX.hom ≫ eX.inv) eX.hom_inv_id _
    rw [H_dR_pullback_eq_pullbackChainMap heX hX₁ hX₂ CovX₁ CovX₂ id (fun _ => le_refl _) d] at hbi
    have h1 := (Function.Bijective.of_comp_iff' (H_dR_equiv sX₁ hX₁ CovX₁ d).bijective _).mp hbi
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sX₂ hX₂ CovX₂ d).symm.bijective).mp h1
  have hpU_qis : pU.IsQuasiIso := fun d => by
    have hinv : eU.inv ≫ sU₁ = sU₂ := by
      rw [← heU, ← Category.assoc, eU.inv_hom_id, Category.id_comp]
    have hbi : Function.Bijective (H_dR_pullback heU hU₁ hU₂ d) := by
      refine ⟨Function.LeftInverse.injective (g := H_dR_pullback hinv hU₂ hU₁ d) fun x => ?_,
        Function.RightInverse.surjective (g := H_dR_pullback hinv hU₂ hU₁ d) fun y => ?_⟩
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : U₂ ⟶ U₂) (hg : g = 𝟙 U₂) (hgs : g ≫ sU₂ = sU₂),
            H_dR_pullback hgs hU₂ hU₂ d x = x := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eU.inv ≫ eU.hom) eU.inv_hom_id _
      · rw [← LinearMap.comp_apply, ← H_dR_pullback_comp]
        have haux : ∀ (g : U₁ ⟶ U₁) (hg : g = 𝟙 U₁) (hgs : g ≫ sU₁ = sU₁),
            H_dR_pullback hgs hU₁ hU₁ d y = y := by
          intro g hg hgs; subst hg; rw [H_dR_pullback_id]; rfl
        exact haux (eU.hom ≫ eU.inv) eU.hom_inv_id _
    rw [H_dR_pullback_eq_pullbackChainMap heU hU₁ hU₂ CovU₁ CovU₂ id (fun _ => le_refl _) d] at hbi
    have h1 := (Function.Bijective.of_comp_iff' (H_dR_equiv sU₁ hU₁ CovU₁ d).bijective _).mp hbi
    exact (Function.Bijective.of_comp_iff _ (H_dR_equiv sU₂ hU₂ CovU₂ d).symm.bijective).mp h1
  have hsq_chain : (pullbackChainMap hj₁ CovU₁ CovX₁ ρ₂ hρ₁).comp pX =
      pU.comp (pullbackChainMap hj₂ CovU₂ CovX₂ ρ₂ hρ₂) := by
    apply KChainMap.ext; intro d; cases d with
    | negSucc _ => exact LinearMap.ext fun _ => rfl
    | ofNat deg =>
      refine LinearMap.ext fun c => ?_; funext p q h α
      change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
        deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
      rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
      refine congrArg (fun φ => deRhamMap φ p _) ?_
      ext a
      change (eX.hom.appLE _ _ _ ≫ j₁.appLE _ _ _).hom a =
        (j₂.appLE _ _ _ ≫ eU.hom.appLE _ _ _).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have haux : ∀ (f₁ f₂ : U₁ ⟶ X₂) (hf : f₁ = f₂)
          (p1 : CovU₁.inter α ≤ f₁ ⁻¹ᵁ CovX₂.inter (ρ₂ ∘ α))
          (p2 : CovU₁.inter α ≤ f₂ ⁻¹ᵁ CovX₂.inter (ρ₂ ∘ α)),
          (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
        intro f₁ f₂ hf p1 p2; subst hf; rfl
      exact haux _ _ hsq.symm _ _
  let q := KComplex.fibMap_isQuasiIso pX pU hsq_chain hpX_qis hpU_qis
  (H_dR_support_equiv hj₂ hX₂ hU₂ CovX₂ CovU₂ ρ₂ hρ₂ n).symm.trans
    ((q.equiv n).trans (H_dR_support_equiv hj₁ hX₁ hU₁ CovX₁ CovU₁ ρ₂ hρ₁ n))

end SupportedCohomologyB

/-- Bundled exactness, restriction, stratification, and isomorphism vanishing theorems for `H_dR_support`. -/
structure SupportPropsBundle : Prop where
  H_dR_pullback_bijective_of_support_vanish :
    ∀ {K : Type u} [CommRing K] {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
      {j : U ⟶ X} (hj : j ≫ sX = sU)
      (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ),
      Subsingleton (H_dR_support hj hX hU n) →
      Subsingleton (H_dR_support hj hX hU (n + 1)) →
      Function.Bijective (H_dR_pullback hj hU hX n)
  H_dR_support_restrict_bijective :
    ∀ {K : Type u} [CommRing K] {X U W : Scheme.{u}}
      [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
      {sW : W ⟶ Spec (CommRingCat.of K)}
      {j : U ⟶ X} {i : W ⟶ U} (hj : j ≫ sX = sU) (hi : i ≫ sU = sW)
      (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
      (hW : Nonempty (FinAffineCover W)) (n : ℤ),
      Subsingleton (H_dR_support hj hX hU n) →
      Subsingleton (H_dR_support hj hX hU (n + 1)) →
      Function.Bijective (H_dR_support_restrict hj hi hX hU hW n)
  H_dR_support_vanish_of_strat :
    ∀ {K : Type u} [CommRing K] {X U W : Scheme.{u}}
      [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
      {sW : W ⟶ Spec (CommRingCat.of K)}
      {j : U ⟶ X} {i : W ⟶ U} (hj : j ≫ sX = sU) (hi : i ≫ sU = sW)
      (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
      (hW : Nonempty (FinAffineCover W)) (n : ℤ),
      Subsingleton (H_dR_support hj hX hU n) →
      Subsingleton (H_dR_support hi hU hW n) →
      Subsingleton (H_dR_support (j := i ≫ j) (by rw [Category.assoc, hj, hi]) hX hW n)
  H_dR_support_vanish_left_of_strat :
    ∀ {K : Type u} [CommRing K] {X U W : Scheme.{u}}
      [X.IsSeparated] [U.IsSeparated] [W.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
      {sW : W ⟶ Spec (CommRingCat.of K)}
      {j : U ⟶ X} {i : W ⟶ U} (hj : j ≫ sX = sU) (hi : i ≫ sU = sW)
      (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
      (hW : Nonempty (FinAffineCover W)) (n : ℤ),
      Subsingleton (H_dR_support (j := i ≫ j) (by rw [Category.assoc, hj, hi]) hX hW n) →
      Subsingleton (H_dR_support hi hU hW (n - 1)) →
      Subsingleton (H_dR_support hj hX hU n)
  H_dR_support_vanish_of_isIso :
    ∀ {K : Type u} [CommRing K] {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
      {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
      {j : U ⟶ X} [IsIso j] (hj : j ≫ sX = sU)
      (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ),
      Subsingleton (H_dR_support hj hX hU n)

end HodgeComputer.CechDeRham


