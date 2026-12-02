-- Prove2me | Definitions.hex_92.hex_33.Def_HodgeComputerFormal_CechDeRham_SupportExcision
-- name    : HodgeComputerFormal_CechDeRham_SupportExcision
-- status  : Definition
-- author  : @benediamond
-- created : 2026-12-02T16:20:42.52882+00:00
-- url     : https://prove2.me/theorems/92335d70-9489-5b1b-bb68-4c5236e978ad
-- title:
--   HodgeComputer definitions: CechDeRham SupportExcision
-- statement:
--   Formal Lean 4 definitions for `HodgeComputerFormal_CechDeRham_SupportExcision` supporting the algebraic Čech–de Rham cohomology and `four-plus-two-residual` Hodge certificate construction.
-- source:
--   https://github.com/hodge-computer/sextics/blob/028bdf3f410da6b0aace0c3af585c0cac51413ea/formal/lean/HodgeComputer/Constructions/CechDeRham/Support.lean

import Definitions.hex_36.hex_52.Def_HodgeComputerFormal_CechDeRham_Support2API

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

namespace HodgeComputer.CechDeRham

universe u

section ExcisionCore

variable {K : Type u} [CommRing K]

def openImmersionSecEquiv {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    (U W : X.Opens) (hWU : W ≤ U) :
    Sec sX W ≃ₐ[K] Sec (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) :=
  let hImg : U.ι ''ᵁ (U.ι ⁻¹ᵁ W) = W := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hWU]
  have hcomp : ∀ a : Sec sX W,
      (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a = (X.presheaf.map (eqToHom hImg).op).hom a := by
    intro a
    rw [Scheme.Opens.ι_appLE]
    rfl
  have hinvL : X.presheaf.map (eqToHom hImg).op ≫ X.presheaf.map (eqToHom hImg.symm).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  have hinvR : X.presheaf.map (eqToHom hImg.symm).op ≫ X.presheaf.map (eqToHom hImg).op = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        CategoryTheory.Functor.map_id]
  AlgEquiv.ofAlgHom
    (secPullback (f := U.ι) rfl (le_refl (U.ι ⁻¹ᵁ W)))
    { toRingHom := (X.presheaf.map (eqToHom hImg.symm).op).hom
      commutes' := fun k => by
        have hc := (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))).commutes k
        have h1 := congrArg (X.presheaf.map (eqToHom hImg.symm).op).hom hc
        have h2 : (X.presheaf.map (eqToHom hImg.symm).op).hom
            ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom (algebraMap K (Sec sX W) k)) =
            algebraMap K (Sec sX W) k := by
          rw [hcomp]
          change (X.presheaf.map (eqToHom hImg).op ≫
            X.presheaf.map (eqToHom hImg.symm).op).hom _ = _
          rw [hinvL]; rfl
        exact h1.symm.trans h2 }
    (by
      ext a
      let a' : Sec sX W := (X.presheaf.map (eqToHom hImg.symm).op).hom a
      change (U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a' = a
      rw [hcomp a']
      change (X.presheaf.map (eqToHom hImg.symm).op ≫
        X.presheaf.map (eqToHom hImg).op).hom a = a
      rw [hinvR]; rfl)
    (by
      ext a
      change (X.presheaf.map (eqToHom hImg.symm).op).hom
          ((U.ι.appLE W (U.ι ⁻¹ᵁ W) (le_refl _)).hom a) = a
      rw [hcomp]
      change (X.presheaf.map (eqToHom hImg).op ≫
        X.presheaf.map (eqToHom hImg.symm).op).hom a = a
      rw [hinvL]; rfl)

/-- Consequently, `deRhamMap` of `secPullback` along `U.ι` from `W ≤ U` to `U.ι ⁻¹ᵁ W` is
bijective! -/
lemma deRhamMap_openImmersion_bijective {X : Scheme.{u}}
    (sX : X ⟶ Spec (CommRingCat.of K)) (U W : X.Opens) (hWU : W ≤ U) (p : ℕ) :
    Function.Bijective
      (deRhamMap (secPullback (f := U.ι) (sY := sX) rfl (le_refl (U.ι ⁻¹ᵁ W))) p) := by
  let e := openImmersionSecEquiv sX U W hWU
  refine ⟨?_, ?_⟩
  · intro x₁ x₂ hEq
    have h := congrArg (deRhamMap e.symm.toAlgHom p) hEq
    change ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) x₁ =
      ((deRhamMap e.symm.toAlgHom p).comp (deRhamMap e.toAlgHom p)) x₂ at h
    rw [← deRhamMap_comp, AlgEquiv.symm_comp, deRhamMap_id] at h
    exact h
  · intro y
    refine ⟨deRhamMap e.symm.toAlgHom p y, ?_⟩
    change ((deRhamMap e.toAlgHom p).comp (deRhamMap e.symm.toAlgHom p)) y = y
    rw [← deRhamMap_comp, AlgEquiv.comp_symm, deRhamMap_id]; rfl

/-- A compatible cover quadruple for Excision on `X` with opens `U, V : X.Opens`:
covers of `X`, `U`, `V`, `U ⊓ V` with strictly commuting refinement indices `πV ∘ ρV = ρX ∘ πUV`. -/
structure ExcisionCoverQuad {X : Scheme.{u}} (U V : X.Opens) where
  CovX : FinAffineCover X
  CovU : FinAffineCover U.toScheme
  CovV : FinAffineCover V.toScheme
  CovUV : FinAffineCover (U ⊓ V).toScheme
  ρX : Fin CovU.m → Fin CovX.m
  hρX : ∀ i, CovU.open_ i ≤ U.ι ⁻¹ᵁ CovX.open_ (ρX i)
  ρV : Fin CovUV.m → Fin CovV.m
  hρV : ∀ i, CovUV.open_ i ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ CovV.open_ (ρV i)
  πV : Fin CovV.m → Fin CovX.m
  hπV : ∀ i, CovV.open_ i ≤ V.ι ⁻¹ᵁ CovX.open_ (πV i)
  πUV : Fin CovUV.m → Fin CovU.m
  hπUV : ∀ i, CovUV.open_ i ≤ (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ⁻¹ᵁ CovU.open_ (πUV i)
  hidx : πV ∘ ρV = ρX ∘ πUV

/-- Strictly commuting square induced by an `ExcisionCoverQuad`. -/
lemma ExcisionCoverQuad.comm_sq {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (Q : ExcisionCoverQuad U V) :
    (pullbackChainMap (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovV Q.ρV Q.hρV).comp
      (pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV) =
    (pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV).comp
      (pullbackChainMap (f := U.ι) (sY := sX) rfl Q.CovU Q.CovX Q.ρX Q.hρX) := by
  apply KChainMap.ext; intro d; cases d with
  | negSucc _ => exact LinearMap.ext fun _ => rfl
  | ofNat deg =>
    refine LinearMap.ext fun c => ?_
    funext p q h α
    change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
      deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
    rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
    have hα : (Q.πV ∘ Q.ρV) ∘ α = (Q.ρX ∘ Q.πUV) ∘ α := congrArg (· ∘ α) Q.hidx
    have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin Q.CovX.m) (hγ : γ₁ = γ₂)
        (q1 : Q.CovUV.inter α ≤ (X.homOfLE (inf_le_right : U ⊓ V ≤ V)) ⁻¹ᵁ Q.CovV.inter (Q.ρV ∘ α))
        (q2 : Q.CovV.inter (Q.ρV ∘ α) ≤ V.ι ⁻¹ᵁ Q.CovX.inter γ₁)
        (q3 : Q.CovUV.inter α ≤ (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ⁻¹ᵁ Q.CovU.inter (Q.πUV ∘ α))
        (q4 : Q.CovU.inter (Q.πUV ∘ α) ≤ U.ι ⁻¹ᵁ Q.CovX.inter γ₂),
        deRhamMap ((secPullback (f := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sY := V.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) q1).comp
          (secPullback (f := V.ι) (sY := sX) rfl q2)) p (c p q h γ₁) =
        deRhamMap ((secPullback (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
            (by rw [← Category.assoc, Scheme.homOfLE_ι]) q3).comp
          (secPullback (f := U.ι) (sY := sX) rfl q4)) p (c p q h γ₂) := by
      intro γ₁ γ₂ hγ q1 q2 q3 q4; subst hγ
      refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
      ext a
      change (V.ι.appLE _ _ q2 ≫ (X.homOfLE inf_le_right).appLE _ _ q1).hom a =
        (U.ι.appLE _ _ q4 ≫ (X.homOfLE inf_le_left).appLE _ _ q3).hom a
      rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
      have h1 : X.homOfLE (inf_le_right : U ⊓ V ≤ V) ≫ V.ι = (U ⊓ V).ι := Scheme.homOfLE_ι X _
      have h2 : X.homOfLE (inf_le_left : U ⊓ V ≤ U) ≫ U.ι = (U ⊓ V).ι := Scheme.homOfLE_ι X _
      have hf : ∀ (f₁ f₂ : (U ⊓ V).toScheme ⟶ X) (hfeq : f₁ = f₂)
          (r1 : Q.CovUV.inter α ≤ f₁ ⁻¹ᵁ Q.CovX.inter γ₁)
          (r2 : Q.CovUV.inter α ≤ f₂ ⁻¹ᵁ Q.CovX.inter γ₁),
          (f₁.appLE _ _ r1).hom a = (f₂.appLE _ _ r2).hom a := by
        intro f₁ f₂ hfeq r1 r2; subst hfeq; rfl
      exact hf _ _ (h1.trans h2.symm) _ _
    exact haux _ _ hα _ _ _ _

/-- The excision chain map `Fib(C(CovX) → C(CovU)) → Fib(C(CovV) → C(CovUV))` of a quadruple. -/
def ExcisionCoverQuad.map {X : Scheme.{u}} (sX : X ⟶ Spec (CommRingCat.of K))
    {U V : X.Opens} (Q : ExcisionCoverQuad U V) :
    KChainMap
      (supportComplex (j := U.ι) (sX := sX) rfl Q.CovX Q.CovU Q.ρX Q.hρX)
      (supportComplex (j := X.homOfLE (inf_le_right : U ⊓ V ≤ V)) (sX := V.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovV Q.CovUV Q.ρV Q.hρV) :=
  KComplex.fibMap
    (pullbackChainMap (f := V.ι) (sY := sX) rfl Q.CovV Q.CovX Q.πV Q.hπV)
    (pullbackChainMap (f := X.homOfLE (inf_le_left : U ⊓ V ≤ U)) (sY := U.ι ≫ sX)
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q.CovU Q.πUV Q.hπUV)
    (Q.comm_sq sX)

/-- Common refinement of two `ExcisionCoverQuad`s. -/
def ExcisionCoverQuad.inter {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (Q₁ Q₂ : ExcisionCoverQuad U V) : ExcisionCoverQuad U V where
  CovX := Q₁.CovX.interCover Q₂.CovX
  CovU := Q₁.CovU.interCover Q₂.CovU
  CovV := Q₁.CovV.interCover Q₂.CovV
  CovUV := Q₁.CovUV.interCover Q₂.CovUV
  ρX k := finProdFinEquiv (Q₁.ρX (finProdFinEquiv.symm k).1, Q₂.ρX (finProdFinEquiv.symm k).2)
  hρX k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hρX _ hx.1, Q₂.hρX _ hx.2⟩
  ρV k := finProdFinEquiv (Q₁.ρV (finProdFinEquiv.symm k).1, Q₂.ρV (finProdFinEquiv.symm k).2)
  hρV k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hρV _ hx.1, Q₂.hρV _ hx.2⟩
  πV k := finProdFinEquiv (Q₁.πV (finProdFinEquiv.symm k).1, Q₂.πV (finProdFinEquiv.symm k).2)
  hπV k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hπV _ hx.1, Q₂.hπV _ hx.2⟩
  πUV k := finProdFinEquiv (Q₁.πUV (finProdFinEquiv.symm k).1, Q₂.πUV (finProdFinEquiv.symm k).2)
  hπUV k x hx := by
    dsimp only [FinAffineCover.interCover] at hx ⊢
    simp only [Equiv.symm_apply_apply]
    exact ⟨Q₁.hπUV _ hx.1, Q₂.hπUV _ hx.2⟩
  hidx := by
    funext k
    change finProdFinEquiv (Q₁.πV (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.ρV (finProdFinEquiv.symm k).1, Q₂.ρV (finProdFinEquiv.symm k).2))).1,
      Q₂.πV (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.ρV (finProdFinEquiv.symm k).1, Q₂.ρV (finProdFinEquiv.symm k).2))).2) =
      finProdFinEquiv (Q₁.ρX (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.πUV (finProdFinEquiv.symm k).1, Q₂.πUV (finProdFinEquiv.symm k).2))).1,
      Q₂.ρX (finProdFinEquiv.symm (finProdFinEquiv
        (Q₁.πUV (finProdFinEquiv.symm k).1, Q₂.πUV (finProdFinEquiv.symm k).2))).2)
    simp only [Equiv.symm_apply_apply]
    congr 1
    exact Prod.ext (congrFun Q₁.hidx (finProdFinEquiv.symm k).1)
      (congrFun Q₂.hidx (finProdFinEquiv.symm k).2)

/-- Being a quasi-isomorphism for `Q.map sX` is independent of the choice of `ExcisionCoverQuad`! -/
lemma ExcisionCoverQuad.isQuasiIso_iff {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) {U V : X.Opens}
    (Q₁ Q₂ : ExcisionCoverQuad U V) :
    (Q₁.map sX).IsQuasiIso ↔ (Q₂.map sX).IsQuasiIso := by
  let Q₁₂ := Q₁.inter Q₂
  -- Helper: refinement from `Q` to `Q'` along commuting index projections gives a commuting square of `fibMap`s!
  have href : ∀ (Q Q' : ExcisionCoverQuad U V)
      (rX : Fin Q'.CovX.m → Fin Q.CovX.m) (hrX : ∀ i, Q'.CovX.open_ i ≤ Q.CovX.open_ (rX i))
      (rU : Fin Q'.CovU.m → Fin Q.CovU.m) (hrU : ∀ i, Q'.CovU.open_ i ≤ Q.CovU.open_ (rU i))
      (rV : Fin Q'.CovV.m → Fin Q.CovV.m) (hrV : ∀ i, Q'.CovV.open_ i ≤ Q.CovV.open_ (rV i))
      (rUV : Fin Q'.CovUV.m → Fin Q.CovUV.m) (hrUV : ∀ i, Q'.CovUV.open_ i ≤ Q.CovUV.open_ (rUV i))
      (h1 : rX ∘ Q'.ρX = Q.ρX ∘ rU) (h2 : rV ∘ Q'.ρV = Q.ρV ∘ rUV)
      (h3 : rX ∘ Q'.πV = Q.πV ∘ rV) (h4 : rU ∘ Q'.πUV = Q.πUV ∘ rUV),
      (Q.map sX).IsQuasiIso ↔ (Q'.map sX).IsQuasiIso := by
    intro Q Q' rX hrX rU hrU rV hrV rUV hrUV h1 h2 h3 h4
    have hsq_pull : ∀ {Y₁ Y₂ : Scheme.{u}} {s₁ : Y₁ ⟶ Spec (CommRingCat.of K)}
        {s₂ : Y₂ ⟶ Spec (CommRingCat.of K)} {f : Y₁ ⟶ Y₂} (hf : f ≫ s₂ = s₁)
        (C₁ C₁' : FinAffineCover Y₁) (C₂ C₂' : FinAffineCover Y₂)
        (ρ : Fin C₁.m → Fin C₂.m) (hρ : ∀ i, C₁.open_ i ≤ f ⁻¹ᵁ C₂.open_ (ρ i))
        (ρ' : Fin C₁'.m → Fin C₂'.m) (hρ' : ∀ i, C₁'.open_ i ≤ f ⁻¹ᵁ C₂'.open_ (ρ' i))
        (a₁ : Fin C₁'.m → Fin C₁.m) (ha₁ : ∀ i, C₁'.open_ i ≤ C₁.open_ (a₁ i))
        (a₂ : Fin C₂'.m → Fin C₂.m) (ha₂ : ∀ i, C₂'.open_ i ≤ C₂.open_ (a₂ i))
        (ha : a₂ ∘ ρ' = ρ ∘ a₁),
        (pullbackChainMap hf C₁' C₂' ρ' hρ').comp (refinementMap s₂ C₂ C₂' a₂ ha₂) =
        (refinementMap s₁ C₁ C₁' a₁ ha₁).comp (pullbackChainMap hf C₁ C₂ ρ hρ) := by
      intro Y₁ Y₂ s₁ s₂ f hf C₁ C₁' C₂ C₂' ρ hρ ρ' hρ' a₁ ha₁ a₂ ha₂ ha
      apply KChainMap.ext; intro d; cases d with
      | negSucc _ => exact LinearMap.ext fun _ => rfl
      | ofNat deg =>
        refine LinearMap.ext fun c => ?_; funext p q h α
        change deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _) =
          deRhamMap (secPullback _ _) p (deRhamMap (secPullback _ _) p _)
        rw [← deRhamMap_comp_apply, ← deRhamMap_comp_apply]
        have hα : (a₂ ∘ ρ') ∘ α = (ρ ∘ a₁) ∘ α := congrArg (· ∘ α) ha
        have haux : ∀ (γ₁ γ₂ : Fin (q + 1) → Fin C₂.m) (hγ : γ₁ = γ₂)
            (q1 : C₁'.inter α ≤ f ⁻¹ᵁ C₂'.inter (ρ' ∘ α))
            (q2 : C₂'.inter (ρ' ∘ α) ≤ (𝟙 Y₂) ⁻¹ᵁ C₂.inter γ₁)
            (q3 : C₁'.inter α ≤ (𝟙 Y₁) ⁻¹ᵁ C₁.inter (a₁ ∘ α))
            (q4 : C₁.inter (a₁ ∘ α) ≤ f ⁻¹ᵁ C₂.inter γ₂),
            deRhamMap ((secPullback hf q1).comp (secPullback (Category.id_comp s₂) q2)) p (c p q h γ₁) =
            deRhamMap ((secPullback (Category.id_comp s₁) q3).comp (secPullback hf q4)) p (c p q h γ₂) := by
          intro γ₁ γ₂ hγ q1 q2 q3 q4; subst hγ
          refine congrArg (fun φ => deRhamMap φ p (c p q h γ₁)) ?_
          ext a
          change (Scheme.Hom.appLE (𝟙 Y₂) _ _ q2 ≫ f.appLE _ _ q1).hom a =
            (f.appLE _ _ q4 ≫ Scheme.Hom.appLE (𝟙 Y₁) _ _ q3).hom a
          rw [Scheme.Hom.appLE_comp_appLE, Scheme.Hom.appLE_comp_appLE]
          have hfm : ∀ (f₁ f₂ : Y₁ ⟶ Y₂) (hfeq : f₁ = f₂)
              (p1 : C₁'.inter α ≤ f₁ ⁻¹ᵁ C₂.inter γ₁)
              (p2 : C₁'.inter α ≤ f₂ ⁻¹ᵁ C₂.inter γ₁),
              (f₁.appLE _ _ p1).hom a = (f₂.appLE _ _ p2).hom a := by
            intro f₁ f₂ hfeq p1 p2; subst hfeq; rfl
          exact hfm _ _ (by simp) _ _
        exact haux _ _ hα _ _ _ _
    let rL := KComplex.fibMap (refinementMap sX Q.CovX Q'.CovX rX hrX)
      (refinementMap (U.ι ≫ sX) Q.CovU Q'.CovU rU hrU)
      (hsq_pull rfl Q.CovU Q'.CovU Q.CovX Q'.CovX Q.ρX Q.hρX Q'.ρX Q'.hρX rU hrU rX hrX h1)
    let rR := KComplex.fibMap (refinementMap (V.ι ≫ sX) Q.CovV Q'.CovV rV hrV)
      (refinementMap ((U ⊓ V).ι ≫ sX) Q.CovUV Q'.CovUV rUV hrUV)
      (hsq_pull (by rw [← Category.assoc, Scheme.homOfLE_ι]) Q.CovUV Q'.CovUV Q.CovV Q'.CovV
        Q.ρV Q.hρV Q'.ρV Q'.hρV rUV hrUV rV hrV h2)
    have hrL_qis : rL.IsQuasiIso := KComplex.fibMap_isQuasiIso _ _ _
      (refinementMap_isQuasiIso sX Q.CovX Q'.CovX rX hrX)
      (refinementMap_isQuasiIso (U.ι ≫ sX) Q.CovU Q'.CovU rU hrU)
    have hrR_qis : rR.IsQuasiIso := KComplex.fibMap_isQuasiIso _ _ _
      (refinementMap_isQuasiIso (V.ι ≫ sX) Q.CovV Q'.CovV rV hrV)
      (refinementMap_isQuasiIso ((U ⊓ V).ι ≫ sX) Q.CovUV Q'.CovUV rUV hrUV)
    have hsq_fib : (Q'.map sX).comp rL = rR.comp (Q.map sX) := by
      have hVsq := hsq_pull (s₁ := V.ι ≫ sX) (s₂ := sX) rfl
        Q.CovV Q'.CovV Q.CovX Q'.CovX Q.πV Q.hπV Q'.πV Q'.hπV rV hrV rX hrX h3
      have hUVsq := hsq_pull (s₁ := (U ⊓ V).ι ≫ sX) (s₂ := U.ι ≫ sX)
        (by rw [← Category.assoc, Scheme.homOfLE_ι])
        Q.CovUV Q'.CovUV Q.CovU Q'.CovU Q.πUV Q.hπUV Q'.πUV Q'.hπUV rUV hrUV rU hrU h4
      apply KChainMap.ext; intro d
      refine LinearMap.ext fun p => Prod.ext ?_ ?_
      · exact LinearMap.congr_fun (congrArg (fun φ => φ.f d) hVsq) p.1
      · exact LinearMap.congr_fun (congrArg (fun φ => φ.f (d - 1)) hUVsq) p.2
    constructor
    · intro hQ n
      have hcomp : (Q'.map sX).mapH n ∘ rL.mapH n = rR.mapH n ∘ (Q.map sX).mapH n :=
        congrArg DFunLike.coe ((KChainMap.mapH_comp (Q'.map sX) rL n).symm.trans
          ((congrArg (fun φ => φ.mapH n) hsq_fib).trans (KChainMap.mapH_comp rR (Q.map sX) n)))
      exact (Function.Bijective.of_comp_iff _ (hrL_qis n)).mp
        (hcomp ▸ (hrR_qis n).comp (hQ n))
    · intro hQ' n
      have hcomp : rR.mapH n ∘ (Q.map sX).mapH n = (Q'.map sX).mapH n ∘ rL.mapH n :=
        congrArg DFunLike.coe ((KChainMap.mapH_comp rR (Q.map sX) n).symm.trans
          ((congrArg (fun φ => φ.mapH n) hsq_fib.symm).trans (KChainMap.mapH_comp (Q'.map sX) rL n)))
      exact (Function.Bijective.of_comp_iff' (hrR_qis n) _).mp
        (hcomp ▸ (hQ' n).comp (hrL_qis n))
  have h1 := href Q₁ Q₁₂ (Q₁.CovX.interCoverLeft Q₂.CovX) (Q₁.CovX.interCoverLeft_le Q₂.CovX)
    (Q₁.CovU.interCoverLeft Q₂.CovU) (Q₁.CovU.interCoverLeft_le Q₂.CovU)
    (Q₁.CovV.interCoverLeft Q₂.CovV) (Q₁.CovV.interCoverLeft_le Q₂.CovV)
    (Q₁.CovUV.interCoverLeft Q₂.CovUV) (Q₁.CovUV.interCoverLeft_le Q₂.CovUV)
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.fst (Equiv.symm_apply_apply finProdFinEquiv _))
  have h2 := href Q₂ Q₁₂ (Q₁.CovX.interCoverRight Q₂.CovX) (Q₁.CovX.interCoverRight_le Q₂.CovX)
    (Q₁.CovU.interCoverRight Q₂.CovU) (Q₁.CovU.interCoverRight_le Q₂.CovU)
    (Q₁.CovV.interCoverRight Q₂.CovV) (Q₁.CovV.interCoverRight_le Q₂.CovV)
    (Q₁.CovUV.interCoverRight Q₂.CovUV) (Q₁.CovUV.interCoverRight_le Q₂.CovUV)
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
    (funext fun k => congrArg Prod.snd (Equiv.symm_apply_apply finProdFinEquiv _))
  exact h1.trans h2.symm

/-- Canonical `ExcisionCoverQuad` built from any finite affine covers of `U` and `V` (`U ⊔ V = ⊤`)
via nested block covers `{CovUV, CovU, CovV}`. -/
def ExcisionCoverQuad.ofCovers {X : Scheme.{u}} [X.IsSeparated] {U V : X.Opens}
    (hUV : U ⊔ V = ⊤) (CovU : FinAffineCover U.toScheme) (CovV : FinAffineCover V.toScheme) :
    ExcisionCoverQuad U V :=
  let CovUV := CovU.interOpens CovV
  let n0 := CovUV.m
  let n1 := CovU.m
  let n2 := CovV.m
  let fUV : Fin n0 → X.Opens := CovUV.toAmbient
  let fU : Fin n1 → X.Opens := CovU.toAmbient
  let fV : Fin n2 → X.Opens := CovV.toAmbient
  let CovU' : FinAffineCover U.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fUV fU)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact (CovUV.toAmbient_le i).trans inf_le_left
      · rw [Fin.append_right]; exact CovU.toAmbient_le j)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact CovUV.toAmbient_isAffine i
      · rw [Fin.append_right]; exact CovU.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fUV fU k ↔ x ∈ U
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
        · rw [Fin.append_left] at hk; exact (CovUV.toAmbient_le i hk).1
        · rw [Fin.append_right] at hk; exact CovU.toAmbient_le j hk
      · intro hx
        have h' : x ∈ ⨆ j, fU j := by rw [CovU.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by rw [Fin.append_right]; exact hj⟩)
  let CovV' : FinAffineCover V.toScheme := FinAffineCover.ofOpensFamily
    (Fin.append fUV fV)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact (CovUV.toAmbient_le i).trans inf_le_right
      · rw [Fin.append_right]; exact CovV.toAmbient_le j)
    (fun k => by
      refine Fin.addCases (fun i => ?_) (fun j => ?_) k
      · rw [Fin.append_left]; exact CovUV.toAmbient_isAffine i
      · rw [Fin.append_right]; exact CovV.toAmbient_isAffine j)
    (by
      apply Opens.ext; ext x
      change x ∈ ⨆ k, Fin.append fUV fV k ↔ x ∈ V
      simp only [Opens.mem_iSup]
      constructor
      · rintro ⟨k, hk⟩
        revert hk
        refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
        · rw [Fin.append_left] at hk; exact (CovUV.toAmbient_le i hk).2
        · rw [Fin.append_right] at hk; exact CovV.toAmbient_le j hk
      · intro hx
        have h' : x ∈ ⨆ j, fV j := by rw [CovV.toAmbient_iSup]; exact hx
        rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
        exact ⟨Fin.natAdd n0 j, by rw [Fin.append_right]; exact hj⟩)
  let CovX' : FinAffineCover X :=
    { m := (n0 + n1) + n2
      open_ := Fin.append (Fin.append fUV fU) fV
      isAffine := fun k => by
        refine Fin.addCases (fun i => ?_) (fun j => ?_) k
        · rw [Fin.append_left]
          refine Fin.addCases (fun a => ?_) (fun b => ?_) i
          · rw [Fin.append_left]; exact CovUV.toAmbient_isAffine a
          · rw [Fin.append_right]; exact CovU.toAmbient_isAffine b
        · rw [Fin.append_right]; exact CovV.toAmbient_isAffine j
      covers := by
        rw [← hUV]
        apply Opens.ext; ext x
        change x ∈ ⨆ k, Fin.append (Fin.append fUV fU) fV k ↔ x ∈ U ⊔ V
        simp only [Opens.mem_iSup, Opens.mem_sup]
        constructor
        · rintro ⟨k, hk⟩
          revert hk
          refine Fin.addCases (fun i hk => ?_) (fun j hk => ?_) k
          · rw [Fin.append_left] at hk
            revert hk
            refine Fin.addCases (fun a hk => ?_) (fun b hk => ?_) i
            · rw [Fin.append_left] at hk; exact Or.inl (CovUV.toAmbient_le a hk).1
            · rw [Fin.append_right] at hk; exact Or.inl (CovU.toAmbient_le b hk)
          · rw [Fin.append_right] at hk; exact Or.inr (CovV.toAmbient_le j hk)
        · rintro (hx | hx)
          · have h' : x ∈ ⨆ j, fU j := by rw [CovU.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
            exact ⟨Fin.castAdd n2 (Fin.natAdd n0 j), by rw [Fin.append_left, Fin.append_right]; exact hj⟩
          · have h' : x ∈ ⨆ j, fV j := by rw [CovV.toAmbient_iSup]; exact hx
            rw [Opens.mem_iSup] at h'; obtain ⟨j, hj⟩ := h'
            exact ⟨Fin.natAdd (n0 + n1) j, by rw [Fin.append_right]; exact hj⟩ }
  { CovX := CovX'
    CovU := CovU'
    CovV := CovV'
    CovUV := CovUV
    ρX := Fin.castAdd n2
    hρX := fun i x hx => by
      let i' : Fin (n0 + n1) := i
      change U.ι x ∈ Fin.append (Fin.append fUV fU) fV (Fin.castAdd n2 i')
      rw [Fin.append_left]; exact hx
    ρV := Fin.castAdd n2
    hρV := fun i x hx => by
      change V.ι (X.homOfLE (inf_le_right : U ⊓ V ≤ V) x) ∈ Fin.append fUV fV (Fin.castAdd n2 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Fin.append_left]
      exact ⟨x, hx, rfl⟩
    πV := Fin.addCases (fun a => Fin.castAdd n2 (Fin.castAdd n1 a)) (fun j => Fin.natAdd (n0 + n1) j)
    hπV := fun k x hx => by
      let k' : Fin (n0 + n2) := k
      change V.ι x ∈ Fin.append fUV fV k' at hx
      change V.ι x ∈ Fin.append (Fin.append fUV fU) fV
        (Fin.addCases (fun a => Fin.castAdd n2 (Fin.castAdd n1 a))
          (fun j => Fin.natAdd (n0 + n1) j) k')
      revert hx
      refine Fin.addCases (fun a hx => ?_) (fun j hx => ?_) k'
      · simp only [Fin.addCases_left, Fin.append_left]
        rwa [Fin.append_left] at hx
      · simp only [Fin.addCases_right, Fin.append_right]
        rwa [Fin.append_right] at hx
    πUV := Fin.castAdd n1
    hπUV := fun i x hx => by
      change U.ι (X.homOfLE (inf_le_left : U ⊓ V ≤ U) x) ∈ Fin.append fUV fU (Fin.castAdd n1 i)
      rw [← Scheme.Hom.comp_apply, Scheme.homOfLE_ι, Fin.append_left]
      exact ⟨x, hx, rfl⟩
    hidx := by
      funext i
      change Fin.addCases (fun a => Fin.castAdd n2 (Fin.castAdd n1 a))
          (fun j => Fin.natAdd (n0 + n1) j) (Fin.castAdd n2 i) =
        Fin.castAdd n2 (Fin.castAdd n1 i)
      simp [Fin.addCases_left] }

end ExcisionCore

end HodgeComputer.CechDeRham


