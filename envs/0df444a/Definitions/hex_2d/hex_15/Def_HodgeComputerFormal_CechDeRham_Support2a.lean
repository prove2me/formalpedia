-- Prove2me | Definitions.hex_2d.hex_15.Def_HodgeComputerFormal_CechDeRham_Support2a
-- name    : HodgeComputerFormal_CechDeRham_Support2a
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:14:02.160056+00:00
-- url     : https://prove2.me/theorems/2d15cab1-69b8-5327-bd81-57201c52f19d
-- title:
--   HodgeComputer definitions: CechDeRham Support2a
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_Support2a` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_be.hex_55.Def_HodgeComputerFormal_CechDeRham_Support1API

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section SupportedCohomologyA

variable {K : Type u} [CommRing K]

/-- Supported Čech–de Rham complex `Fib(j^* : C(CovX) → C(CovU))` for a compatible pair of
covers `(CovX, CovU, ρ, hρ)` along a `K`-morphism `j : U ⟶ X`. -/
def supportComplex {X U : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i)) :
    KComplex.{u, u} K :=
  KComplex.fib (pullbackChainMap hj CovU CovX ρ hρ)

/-- Helper: `pullbackChainMap` commutes with `refinementMap` whenever the refinement indices
intertwine (`rX ∘ ρ' = ρ ∘ rU`). -/
private lemma pullback_refinement_sq {X U : Scheme.{u}}
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX CovX' : FinAffineCover X) (CovU CovU' : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i))
    (ρ' : Fin CovU'.m → Fin CovX'.m) (hρ' : ∀ i, CovU'.open_ i ≤ j ⁻¹ᵁ CovX'.open_ (ρ' i))
    (rX : Fin CovX'.m → Fin CovX.m) (hrX : ∀ i, CovX'.open_ i ≤ CovX.open_ (rX i))
    (rU : Fin CovU'.m → Fin CovU.m) (hrU : ∀ i, CovU'.open_ i ≤ CovU.open_ (rU i))
    (hidx : rX ∘ ρ' = ρ ∘ rU) :
    (pullbackChainMap hj CovU' CovX' ρ' hρ').comp (refinementMap sX CovX CovX' rX hrX) =
      (refinementMap sU CovU CovU' rU hrU).comp (pullbackChainMap hj CovU CovX ρ hρ) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat m =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    have hcomp_idx : rX ∘ (ρ' ∘ α) = ρ ∘ (rU ∘ α) := congrArg (· ∘ α) hidx
    change deRhamMap (secPullback hj _) p (deRhamMap (secPullback (Category.id_comp sX) _) p _) =
      deRhamMap (secPullback (Category.id_comp sU) _) p (deRhamMap (secPullback hj _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin CovX.m) (hγ : γ₁ = γ₂)
        (h1 : CovU'.inter α ≤ j ⁻¹ᵁ CovX'.inter (ρ' ∘ α))
        (h2 : CovX'.inter (ρ' ∘ α) ≤ (𝟙 X) ⁻¹ᵁ CovX.inter γ₁)
        (h3 : CovU'.inter α ≤ (𝟙 U) ⁻¹ᵁ CovU.inter (rU ∘ α))
        (h4 : CovU.inter (rU ∘ α) ≤ j ⁻¹ᵁ CovX.inter γ₂),
        deRhamMap ((secPullback hj h1).comp (secPullback (Category.id_comp sX) h2)) p (c p q h γ₁) =
        deRhamMap ((secPullback (Category.id_comp sU) h3).comp (secPullback hj h4)) p (c p q h γ₂) := by
      intro γ₁ γ₂ hγ h1 h2 h3 h4; subst hγ
      refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
      ext a
      change (Scheme.Hom.appLE (𝟙 X) _ _ h2 ≫ j.appLE _ _ h1).hom a =
        (j.appLE _ _ h4 ≫ Scheme.Hom.appLE (𝟙 U) _ _ h3).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have hfm : ∀ (f₁ f₂ : U ⟶ X) (hf : f₁ = f₂)
          (p1 : CovU'.inter α ≤ f₁ ⁻¹ᵁ CovX.inter γ₁)
          (p2 : CovU'.inter α ≤ f₂ ⁻¹ᵁ CovX.inter γ₁),
          (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
        intro f₁ f₂ hf p1 p2; subst hf; rfl
      exact hfm _ _ (by simp) _ _
    exact haux _ _ hcomp_idx _ _ _ _

private def supportCoverRho12 {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) :
    Fin (CovU₁.interCover CovU₂).m → Fin (CovX₁.interCover CovX₂).m := fun k =>
  let ab := finProdFinEquiv.symm k
  finProdFinEquiv (ρ₁ ab.1, ρ₂ ab.2)

private lemma supportCoverHRho12 {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated] {j : U ⟶ X}
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i)) :
    ∀ k, (CovU₁.interCover CovU₂).open_ k ≤
      j ⁻¹ᵁ (CovX₁.interCover CovX₂).open_ (supportCoverRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ ρ₂ k) :=
  fun k => by
    dsimp only [supportCoverRho12, FinAffineCover.interCover]
    simp only [Equiv.symm_apply_apply]
    intro x hx
    exact ⟨hρ₁ _ hx.1, hρ₂ _ hx.2⟩

private lemma supportCoverHsq1 {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i)) :
    (pullbackChainMap hj (CovU₁.interCover CovU₂) (CovX₁.interCover CovX₂)
        (supportCoverRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ ρ₂)
        (supportCoverHRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)).comp
      (refinementMap sX CovX₁ (CovX₁.interCover CovX₂)
        (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂)) =
    (refinementMap sU CovU₁ (CovU₁.interCover CovU₂)
        (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂)).comp
      (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁) :=
  pullback_refinement_sq hj CovX₁ (CovX₁.interCover CovX₂) CovU₁ (CovU₁.interCover CovU₂)
    ρ₁ hρ₁ (supportCoverRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ ρ₂)
    (supportCoverHRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)
    (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂)
    (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂)
    (funext fun _ => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))

private lemma supportCoverHsq2 {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i)) :
    (pullbackChainMap hj (CovU₁.interCover CovU₂) (CovX₁.interCover CovX₂)
        (supportCoverRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ ρ₂)
        (supportCoverHRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)).comp
      (refinementMap sX CovX₂ (CovX₁.interCover CovX₂)
        (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂)) =
    (refinementMap sU CovU₂ (CovU₁.interCover CovU₂)
        (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂)).comp
      (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂) :=
  pullback_refinement_sq hj CovX₂ (CovX₁.interCover CovX₂) CovU₂ (CovU₁.interCover CovU₂)
    ρ₂ hρ₂ (supportCoverRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ ρ₂)
    (supportCoverHRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)
    (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂)
    (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂)
    (funext fun _ => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))

private lemma supportCoverQ1 {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i)) :
    (KComplex.fibMap
      (refinementMap sX CovX₁ (CovX₁.interCover CovX₂)
        (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂))
      (refinementMap sU CovU₁ (CovU₁.interCover CovU₂)
        (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂))
      (supportCoverHsq1 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₁ (CovX₁.interCover CovX₂)
      (CovX₁.interCoverLeft CovX₂) (CovX₁.interCoverLeft_le CovX₂))
    (refinementMap sU CovU₁ (CovU₁.interCover CovU₂)
      (CovU₁.interCoverLeft CovU₂) (CovU₁.interCoverLeft_le CovU₂))
    (supportCoverHsq1 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)
    (refinementMap_isQuasiIso sX CovX₁ (CovX₁.interCover CovX₂) _ _)
    (refinementMap_isQuasiIso sU CovU₁ (CovU₁.interCover CovU₂) _ _)

private lemma supportCoverQ2 {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i)) :
    (KComplex.fibMap
      (refinementMap sX CovX₂ (CovX₁.interCover CovX₂)
        (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂))
      (refinementMap sU CovU₂ (CovU₁.interCover CovU₂)
        (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂))
      (supportCoverHsq2 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)).IsQuasiIso :=
  KComplex.fibMap_isQuasiIso
    (refinementMap sX CovX₂ (CovX₁.interCover CovX₂)
      (CovX₁.interCoverRight CovX₂) (CovX₁.interCoverRight_le CovX₂))
    (refinementMap sU CovU₂ (CovU₁.interCover CovU₂)
      (CovU₁.interCoverRight CovU₂) (CovU₁.interCoverRight_le CovU₂))
    (supportCoverHsq2 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)
    (refinementMap_isQuasiIso sX CovX₂ (CovX₁.interCover CovX₂) _ _)
    (refinementMap_isQuasiIso sU CovU₂ (CovU₁.interCover CovU₂) _ _)

/-- Canonical refinement isomorphism between `supportComplex` for any two compatible cover pairs
`(CovX₁, CovU₁, ρ₁)` and `(CovX₂, CovU₂, ρ₂)` along `j : U ⟶ X`. -/
def supportCoverIso {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i))
    (n : ℤ) :
    (supportComplex hj CovX₁ CovU₁ ρ₁ hρ₁).H n ≃ₗ[K]
      (supportComplex hj CovX₂ CovU₂ ρ₂ hρ₂).H n :=
  ((supportCoverQ1 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂).equiv n).trans
    ((supportCoverQ2 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂).equiv n).symm

/-- `supportCoverIso` intertwines `fibProj` with `coverIso` on the common refinement! -/
private lemma supportCoverIso_fibProj {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (CovX₁ CovX₂ : FinAffineCover X) (CovU₁ CovU₂ : FinAffineCover U)
    (ρ₁ : Fin CovU₁.m → Fin CovX₁.m) (hρ₁ : ∀ i, CovU₁.open_ i ≤ j ⁻¹ᵁ CovX₁.open_ (ρ₁ i))
    (ρ₂ : Fin CovU₂.m → Fin CovX₂.m) (hρ₂ : ∀ i, CovU₂.open_ i ≤ j ⁻¹ᵁ CovX₂.open_ (ρ₂ i))
    (n : ℤ) (z : (supportComplex hj CovX₁ CovU₁ ρ₁ hρ₁).H n) :
    coverIso sX CovX₂ (CovX₁.interCover CovX₂) n
        ((KComplex.fibProj (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂)).mapH n
          (supportCoverIso hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂ n z)) =
      coverIso sX CovX₁ (CovX₁.interCover CovX₂) n
        ((KComplex.fibProj (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁)).mapH n z) := by
  let q₁ := supportCoverQ1 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂
  let q₂ := supportCoverQ2 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂
  let z0 : (KComplex.fib (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁)).H n := z
  let y := (q₂.equiv n).symm (q₁.equiv n z0)
  have hy : q₂.equiv n y = q₁.equiv n z0 := (q₂.equiv n).apply_symm_apply _
  have hp1 : (KComplex.fibProj (pullbackChainMap hj (CovU₁.interCover CovU₂) (CovX₁.interCover CovX₂)
        (supportCoverRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ ρ₂)
        (supportCoverHRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂))).mapH n
        (q₁.equiv n z0) =
      coverIso sX CovX₁ (CovX₁.interCover CovX₂) n
        ((KComplex.fibProj (pullbackChainMap hj CovU₁ CovX₁ ρ₁ hρ₁)).mapH n z0) := by
    change (KComplex.fibProj _).mapH n
      ((KComplex.fibMap _ _ (supportCoverHsq1 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)).mapH n z0) = _
    rw [KComplex.fibMap_proj_mapH, refinementMap_mapH_eq_coverIso]; rfl
  have hp2 : (KComplex.fibProj (pullbackChainMap hj (CovU₁.interCover CovU₂) (CovX₁.interCover CovX₂)
        (supportCoverRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ ρ₂)
        (supportCoverHRho12 CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂))).mapH n
        (q₂.equiv n y) =
      coverIso sX CovX₂ (CovX₁.interCover CovX₂) n
        ((KComplex.fibProj (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂)).mapH n y) := by
    change (KComplex.fibProj _).mapH n
      ((KComplex.fibMap _ _ (supportCoverHsq2 hj CovX₁ CovX₂ CovU₁ CovU₂ ρ₁ hρ₁ ρ₂ hρ₂)).mapH n y) = _
    rw [KComplex.fibMap_proj_mapH, refinementMap_mapH_eq_coverIso]; rfl
  change coverIso sX CovX₂ (CovX₁.interCover CovX₂) n
      ((KComplex.fibProj (pullbackChainMap hj CovU₂ CovX₂ ρ₂ hρ₂)).mapH n y) = _
  rw [← hp2, hy, hp1]

attribute [irreducible] supportCoverIso

/-- Canonical supported de Rham cohomology `H^n_{X \ U}(X, Ω•)` along `j : U ⟶ X`. -/
def H_dR_support {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) : Type u :=
  (supportComplex hj (Classical.choice hX)
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec).H n

instance {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    AddCommGroup (H_dR_support hj hX hU n) :=
  inferInstanceAs (AddCommGroup ((supportComplex hj (Classical.choice hX)
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec).H n))

instance {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    Module K (H_dR_support hj hX hU n) :=
  inferInstanceAs (Module K ((supportComplex hj (Classical.choice hX)
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec).H n))

/-- Canonical isomorphism identifying `H^n(supportComplex hj CovX CovU ρ hρ)` with
`H_dR_support hj hX hU n` for ANY compatible cover pair `(CovX, CovU, ρ, hρ)`. -/
def H_dR_support_equiv {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i)) (n : ℤ) :
    (supportComplex hj CovX CovU ρ hρ).H n ≃ₗ[K] H_dR_support hj hX hU n :=
  supportCoverIso hj CovX (Classical.choice hX) CovU
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose
    ρ hρ
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec n

/-- Forget-support linear map `H^n_{X \ U}(X, Ω•) →ₗ[K] H^n_{dR}(X/K)`. -/
def H_dR_support_to_H_dR {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ) :
    H_dR_support hj hX hU n →ₗ[K] H_dR sX hX n :=
  (KComplex.fibProj (pullbackChainMap hj
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose
    (Classical.choice hX)
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec)).mapH n

private lemma coverIso_H_dR_equiv_eq {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (hX : Nonempty (FinAffineCover X))
    (CovX : FinAffineCover X) (n : ℤ) (w : (cechDeRhamComplex sX CovX).H n) :
    coverIso sX (Classical.choice hX) (CovX.interCover (Classical.choice hX)) n
        (H_dR_equiv sX hX CovX n w) =
      coverIso sX CovX (CovX.interCover (Classical.choice hX)) n w :=
  LinearEquiv.congr_fun (coverIso_trans sX CovX (Classical.choice hX)
    (CovX.interCover (Classical.choice hX)) n) w

private lemma H_dR_support_to_H_dR_apply {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i)) (n : ℤ)
    (z : (supportComplex hj CovX CovU ρ hρ).H n) :
    H_dR_support_to_H_dR hj hX hU n (H_dR_support_equiv hj hX hU CovX CovU ρ hρ n z) =
      (KComplex.fibProj (pullbackChainMap hj
        (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose
        (Classical.choice hX)
        (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
        (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec)).mapH n
        (supportCoverIso hj CovX (Classical.choice hX) CovU
          (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose ρ hρ
          (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
          (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec n z) :=
  rfl

/-- `H_dR_support_to_H_dR` commutes with `H_dR_support_equiv` and `H_dR_equiv` on ANY compatible
cover pair `(CovX, CovU, ρ, hρ)`. -/
lemma H_dR_support_to_H_dR_equiv {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U))
    (CovX : FinAffineCover X) (CovU : FinAffineCover U)
    (ρ : Fin CovU.m → Fin CovX.m) (hρ : ∀ i, CovU.open_ i ≤ j ⁻¹ᵁ CovX.open_ (ρ i)) (n : ℤ)
    (z : (supportComplex hj CovX CovU ρ hρ).H n) :
    H_dR_support_to_H_dR hj hX hU n (H_dR_support_equiv hj hX hU CovX CovU ρ hρ n z) =
      H_dR_equiv sX hX CovX n ((KComplex.fibProj (pullbackChainMap hj CovU CovX ρ hρ)).mapH n z) := by
  apply (coverIso sX (Classical.choice hX) (CovX.interCover (Classical.choice hX)) n).injective
  refine (congrArg (coverIso sX (Classical.choice hX) (CovX.interCover (Classical.choice hX)) n)
    (H_dR_support_to_H_dR_apply hj hX hU CovX CovU ρ hρ n z)).trans ?_
  exact (supportCoverIso_fibProj hj CovX (Classical.choice hX) CovU
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose ρ hρ
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose
    (FinAffineCover.exists_refining_preimage hU j (Classical.choice hX)).choose_spec.choose_spec n z).trans
    (coverIso_H_dR_equiv_eq sX hX CovX n _).symm

/-- Pair exactness: `H_dR_pullback hj (H_dR_support_to_H_dR z) = 0`! -/
lemma H_dR_pullback_support_to_H_dR {X U : Scheme.{u}} [X.IsSeparated] [U.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {sU : U ⟶ Spec (CommRingCat.of K)}
    {j : U ⟶ X} (hj : j ≫ sX = sU)
    (hX : Nonempty (FinAffineCover X)) (hU : Nonempty (FinAffineCover U)) (n : ℤ)
    (z : H_dR_support hj hX hU n) :
    H_dR_pullback hj hU hX n (H_dR_support_to_H_dR hj hX hU n z) = 0 := by
  let CovX₀ := Classical.choice hX
  let hex := FinAffineCover.exists_refining_preimage hU j CovX₀
  rw [H_dR_pullback_eq_pullbackChainMap hj hU hX hex.choose CovX₀
      hex.choose_spec.choose hex.choose_spec.choose_spec n]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe]
  have hsymm : (H_dR_equiv sX hX CovX₀ n).symm (H_dR_support_to_H_dR hj hX hU n z) =
      H_dR_support_to_H_dR hj hX hU n z := by
    have : H_dR_equiv sX hX CovX₀ n = LinearEquiv.refl K _ := coverIso_self sX CovX₀ n
    rw [this]; rfl
  rw [hsymm]
  have h0 : (pullbackChainMap hj hex.choose CovX₀ hex.choose_spec.choose
      hex.choose_spec.choose_spec).mapH n (H_dR_support_to_H_dR hj hX hU n z) = 0 :=
    (KComplex.fib_exact_at_A _ n _).mpr ⟨z, rfl⟩
  rw [h0, map_zero]

end SupportedCohomologyA

end HodgeComputer.CechDeRham


