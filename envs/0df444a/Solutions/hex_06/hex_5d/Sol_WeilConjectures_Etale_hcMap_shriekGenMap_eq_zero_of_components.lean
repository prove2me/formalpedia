-- Prove2me | solution 1 for WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_components
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:04:55.014057+00:00
-- url     : https://prove2.me/submissions/a601e7a4-1799-4caf-bfe7-f6f4c5ef93a8

import Mathlib
import Definitions.hex_39.hex_3c.Def_WeilConjectures_PoincareDuality_FundCurve

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.hcMap_shriekGenMap_eq_zero_of_components`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

attribute [local instance] WeilConjectures.PoincareDuality.finite_Lam

section Disj

attribute [local instance] WeilConjectures.PoincareDuality.hasFiniteBiproducts_sheafGen

variable {U : Scheme.{0}} (N : ℕ)

theorem isIso_genHomOf_desc {T : U.Etale} {n : ℕ} {Tk : Fin n → U.Etale} (m : ∀ k, Tk k ⟶ T)
    (hcov : ⋃ k, Set.range (m k).left = Set.univ) (hmono : ∀ k, Mono (m k))
    (hdisj : ∀ k l, k ≠ l → ∀ (Y : U.Etale) (a : Y ⟶ Tk k) (b : Y ⟶ Tk l),
      a ≫ m k = b ≫ m l → IsEmpty Y.left) :
    IsIso (biproduct.desc fun k ↦ genHomOf N (m k)) := by
  classical
  have hD := bijective_restrict_of_disjoint m
    (isSheaf_forget (⨁ fun k ↦ genSheaf (Tk k) N)) hcov hmono hdisj
  have hT := bijective_restrict_of_disjoint m (isSheaf_forget (genSheaf T N)) hcov hmono hdisj
  obtain ⟨σ, hσ⟩ := hD.2
    (fun k ↦ (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k).hom.app _ (eSec (Tk k) N))
  have hσ' : ∀ k, (⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op σ =
      (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k).hom.app _ (eSec (Tk k) N) :=
    fun k ↦ congr_fun hσ k
  have hNσ : N • σ = 0 := by
    apply hD.1
    funext k
    refine (map_nsmul (ConcreteCategory.hom
      ((⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op)) N σ).trans ?_
    refine Eq.trans ?_ (map_zero (ConcreteCategory.hom
      ((⨁ fun k ↦ genSheaf (Tk k) N).obj.map (m k).op))).symm
    rw [hσ' k, ← map_nsmul, nsmul_eSec, map_zero]
  obtain ⟨ψ, hψ⟩ : ∃ ψ : genSheaf T N ⟶ ⨁ fun k ↦ genSheaf (Tk k) N,
      ψ.hom.app (op T) (eSec T N) = σ := ⟨gen σ hNσ, gen_app_eSec σ hNσ⟩
  obtain ⟨φ, hφ⟩ : ∃ φ : (⨁ fun k ↦ genSheaf (Tk k) N) ⟶ genSheaf T N,
      φ = biproduct.desc fun k ↦ genHomOf N (m k) := ⟨_, rfl⟩
  have hιφ : ∀ k, biproduct.ι (fun k ↦ genSheaf (Tk k) N) k ≫ φ = genHomOf N (m k) := by
    intro k
    rw [hφ, biproduct.ι_desc]
  have hφσ : φ.hom.app (op T) σ = eSec T N := by
    apply hT.1
    funext k
    show (genSheaf T N).obj.map (m k).op (φ.hom.app (op T) σ) =
      (genSheaf T N).obj.map (m k).op (eSec T N)
    rw [← NatTrans.naturality_apply φ.hom, hσ' k]
    change (biproduct.ι (fun k ↦ genSheaf (Tk k) N) k ≫ φ).hom.app _ (eSec (Tk k) N) = _
    rw [hιφ, genHomOf_app_eSec]
  rw [← hφ]
  refine ⟨ψ, ?_, ?_⟩
  · refine biproduct.hom_ext' _ _ fun k ↦ ?_
    rw [← Category.assoc, hιφ, Category.comp_id]
    apply hom_ext_eSec
    change ψ.hom.app (op (Tk k)) ((genHomOf N (m k)).hom.app (op (Tk k)) (eSec (Tk k) N)) = _
    rw [genHomOf_app_eSec, NatTrans.naturality_apply ψ.hom, hψ, hσ' k]
  · apply hom_ext_eSec
    rw [id_app_apply]
    change φ.hom.app (op T) (ψ.hom.app (op T) (eSec T N)) = eSec T N
    rw [hψ, hφσ]

end Disj

section Sigma

variable {U V : Scheme.{0}} (j : V ⟶ U) [Etale j] (ν : ℕ) {n : ℕ} (Wk : Fin n → Scheme.{0})
  (hk : ∀ k, Wk k ⟶ V) [∀ k, Etale (hk k)]

lemma shriekGenMap_eq (W : Scheme.{0}) (h : W ⟶ V) [Etale h] :
    shriekGenMap ℓ j h ν = (shriekGenIso ℓ (h ≫ j) ν).hom ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv := rfl

end Sigma

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section Hc

variable {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]

lemma hcMap_comp {F G H : SmallEtaleAbelianSheaf (openCompl i).toScheme} (f : F ⟶ G) (g : G ⟶ H)
    (r : ℕ) : hcMap i (f ≫ g) r = (hcMap i g r).comp (hcMap i f r) := by
  ext x
  show x.comp (Ext.mk₀ ((shriek (jCompl i)).map (f ≫ g))) (add_zero r) =
    (x.comp (Ext.mk₀ ((shriek (jCompl i)).map f)) (add_zero r)).comp
      (Ext.mk₀ ((shriek (jCompl i)).map g)) (add_zero r)
  rw [CategoryTheory.Functor.map_comp, ← Ext.mk₀_comp_mk₀, Ext.comp_assoc_of_third_deg_zero]

end Hc

section Dual

variable {Xb Zc : Scheme.{0}}
  (i : Zc ⟶ Xb)
  [IsClosedImmersion i]

end Dual

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section Zero

variable {C : Type*} [Category C] [Abelian C] [HasExt C]

lemma comp_mk₀_comp {Z A B B' : C} {n : ℕ} (x : Ext Z A n) (a : A ⟶ B) (b : B ⟶ B') :
    x.comp (Ext.mk₀ (a ≫ b)) (add_zero n) =
      (x.comp (Ext.mk₀ a) (add_zero n)).comp (Ext.mk₀ b) (add_zero n) := by
  rw [Ext.comp_assoc_of_third_deg_zero, Ext.mk₀_comp_mk₀]

lemma hcMap_eq_zero_iff {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {F G : SmallEtaleAbelianSheaf (openCompl i).toScheme} (p : F ⟶ G) (r : ℕ) :
    hcMap i p r = 0 ↔ ∀ x : SmallEtaleCohomology Xb ((shriek (jCompl i)).obj F) r,
      x.comp (Ext.mk₀ ((shriek (jCompl i)).map p)) (add_zero r) = 0 := by
  rw [AddMonoidHom.ext_iff]
  rfl

end Zero

end WeilConjectures.PoincareDuality
end

end

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

section FundCurve

variable {K : Type} [Field K] [IsAlgClosed K] {Xb Zc : Scheme.{0}} (g : Xb ⟶ Spec (.of K))
  (i : Zc ⟶ Xb) [IsClosedImmersion i] [IsProper g]

section Functoriality

set_option backward.isDefEq.respectTransparency false

variable {U V V₁ W : Scheme.{0}} (j : V ⟶ U) [AlgebraicGeometry.Etale j] (h₁ : V₁ ⟶ V)
  [AlgebraicGeometry.Etale h₁] (h₂ : W ⟶ V₁) [AlgebraicGeometry.Etale h₂] (ν : ℕ)

theorem shriekGenMap_comp_eq :
    shriekGenMap ℓ j (h₂ ≫ h₁) ν =
      reassocMap ℓ j h₁ h₂ ν ≫ shriekGenMap ℓ (h₁ ≫ j) h₂ ν ≫ shriekGenMap ℓ j h₁ ν := by
  have key : genHomOf (ℓ ^ (ν + 1)) (reassocObjHom j h₁ h₂) ≫
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom (h₁ ≫ j) h₂) ≫
        genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j h₁) =
      genHomOf (ℓ ^ (ν + 1)) (shriekGenObjHom j (h₂ ≫ h₁)) := by
    rw [genHomOf_comp, genHomOf_comp]
    congr 1
  rw [reassocMap, shriekGenMap_eq, shriekGenMap_eq, shriekGenMap_eq]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [reassoc_of% key]

end Functoriality

theorem hcMap_shriekGenMap_comp {V V₀ W : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme)
    [AlgebraicGeometry.Etale j] (h₀ : V₀ ⟶ V) [AlgebraicGeometry.Etale h₀] (h : W ⟶ V₀)
    [AlgebraicGeometry.Etale h] (ν r : ℕ) (H : hcMap i (shriekGenMap ℓ (h₀ ≫ j) h ν) r = 0) :
    hcMap i (shriekGenMap ℓ j (h ≫ h₀) ν) r = 0 := by
  rw [shriekGenMap_comp_eq, hcMap_comp, hcMap_comp, H, AddMonoidHom.comp_zero,
    AddMonoidHom.zero_comp]

end FundCurve

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.RSE3s

local instance hasFiniteBiproducts_sheaf (X : Scheme.{0}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

theorem comp_eq_zero_of_biproduct_iso {X : Scheme.{0}} {Y : Scheme.{0}} (a : Y ⟶ X)
    [AlgebraicGeometry.Etale a] {n : ℕ} {f : Fin n → SmallEtaleAbelianSheaf Y}
    {B C : SmallEtaleAbelianSheaf Y} (φ : (⨁ f) ⟶ B) [IsIso φ] (P : B ⟶ C) {Z : SmallEtaleAbelianSheaf X}
    {q : ℕ} (x : Ext Z ((shriek a).obj B) q)
    (hx : ∀ k, ∀ y : Ext Z ((shriek a).obj (f k)) q,
      y.comp (Ext.mk₀ ((shriek a).map (biproduct.ι f k ≫ φ ≫ P))) (add_zero q) = 0) :
    x.comp (Ext.mk₀ ((shriek a).map P)) (add_zero q) = 0 := by
  classical
  let Φ : ((shriek a).obj B ⟶ (shriek a).obj C) →+ Ext Z ((shriek a).obj C) q :=
    AddMonoidHom.mk' (fun g ↦ x.comp (Ext.mk₀ g) (add_zero q))
      (fun g₁ g₂ ↦ by rw [Ext.mk₀_add, Ext.comp_add])
  have e : P = ∑ k, (inv φ ≫ biproduct.π f k) ≫ (biproduct.ι f k ≫ φ ≫ P) := by
    calc P = inv φ ≫ 𝟙 _ ≫ φ ≫ P := by rw [Category.id_comp, IsIso.inv_hom_id_assoc]
      _ = _ := by
        rw [← biproduct.total, Preadditive.sum_comp, Preadditive.comp_sum]
        simp only [Category.assoc]
  have h2 : Φ ((shriek a).map P) = 0 := by
    rw [e, Functor.map_sum, map_sum]
    refine Finset.sum_eq_zero fun k _hk ↦ ?_
    show x.comp (Ext.mk₀ ((shriek a).map ((inv φ ≫ biproduct.π f k) ≫
      (biproduct.ι f k ≫ φ ≫ P)))) (add_zero q) = 0
    rw [CategoryTheory.Functor.map_comp, comp_mk₀_comp, hx k]
  exact h2

end WeilConjectures.Etale.RSE3s

open WeilConjectures.Etale.RSE3s WeilConjectures.Etale.TorsionColim in
open WeilConjectures WeilConjectures.Etale in

/-- Vanishing of compactly supported generator maps, componentwise -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] {Xb Zc : Scheme.{0}} (i : Zc ⟶ Xb) [IsClosedImmersion i]
    {V W : Scheme.{0}} (j : V ⟶ (openCompl i).toScheme) [AlgebraicGeometry.Etale j] (h : W ⟶ V)
    [AlgebraicGeometry.Etale h] (ν q : ℕ) {n : ℕ} (Vk : Fin n → Scheme.{0})
    (o : ∀ k, Vk k ⟶ V) [∀ k, IsOpenImmersion (o k)] (r : ∀ k, V ⟶ Vk k)
    (hr : ∀ k, o k ≫ r k = 𝟙 _) (Wk : Fin n → Scheme.{0}) (w : ∀ k, Wk k ⟶ W)
    [∀ k, IsOpenImmersion (w k)] (hcov : ⋃ k, Set.range (w k) = Set.univ)
    (hdisj : ∀ k l, k ≠ l → Disjoint (Set.range (w k)) (Set.range (w l)))
    (hk : ∀ k, Wk k ⟶ Vk k) [∀ k, AlgebraicGeometry.Etale (hk k)] (hsq : ∀ k, w k ≫ h = hk k ≫ o k)
    (S : Set ℕ) (hE : ∀ s ∈ S, ∀ z : Hfin ℓ V ν s, pullbackFin ℓ h ν s z = 0)
    (H : ∀ k, (∀ s ∈ S, ∀ z : Hfin ℓ (Vk k) ν s, pullbackFin ℓ (hk k) ν s z = 0) →
      hcMap i (shriekGenMap ℓ (o k ≫ j) (hk k) ν) q = 0) :
    hcMap i (shriekGenMap ℓ j h ν) q = 0 := by
  classical
  set N := ℓ ^ (ν + 1)

  have Hk : ∀ k, hcMap i (shriekGenMap ℓ j (w k ≫ h) ν) q = 0 := by
    intro k
    have hEk : ∀ s ∈ S, ∀ z : Hfin ℓ (Vk k) ν s, pullbackFin ℓ (hk k) ν s z = 0 := by
      intro s hs z
      have hz : pullbackFin ℓ (o k) ν s (pullbackFin ℓ (r k) ν s z) = z :=
        (pullbackH_comp (r k) (o k) (Lam.{0} ℓ ν) s z).symm.trans
          ((congrArg (fun g ↦ pullbackH g (Lam.{0} ℓ ν) s z) (hr k)).trans
            (pullbackH_id (Lam.{0} ℓ ν) s z))
      rw [← hz]
      refine (pullbackH_comp (o k) (hk k) (Lam.{0} ℓ ν) s _).symm.trans ?_
      refine (congrArg (fun g ↦ pullbackH g (Lam.{0} ℓ ν) s
        (pullbackFin ℓ (r k) ν s z)) (hsq k).symm).trans ?_
      refine (pullbackH_comp h (w k) (Lam.{0} ℓ ν) s _).trans ?_
      rw [show pullbackH h (Lam.{0} ℓ ν) s (pullbackFin ℓ (r k) ν s z) = 0 from hE s hs _]
      exact map_zero _
    have h1 := hcMap_shriekGenMap_comp ℓ i j (o k) (hk k) ν q (H k hEk)
    have key : ∀ (f : Wk k ⟶ V) [AlgebraicGeometry.Etale f], f = w k ≫ h →
        hcMap i (shriekGenMap ℓ j f ν) q = 0 → hcMap i (shriekGenMap ℓ j (w k ≫ h) ν) q = 0 := by
      intro f _ hf H'
      subst hf
      exact H'
    exact key _ (hsq k).symm h1

  let T := shriekGenObj (h ≫ j)
  let Tk := fun k ↦ shriekGenObj ((w k ≫ h) ≫ j)
  let m : ∀ k, Tk k ⟶ T := fun k ↦
    MorphismProperty.Over.homMk (w k) (Category.assoc _ _ _).symm trivial
  have hmono : ∀ k, Mono (m k) := fun k ↦
    ⟨fun {Y} a b hab ↦ MorphismProperty.Over.Hom.ext
      ((cancel_mono (w k)).1 (congrArg (fun φ ↦ φ.left) hab))⟩
  have hdisj' : ∀ k l, k ≠ l → ∀ (Y : (openCompl i).toScheme.Etale) (a : Y ⟶ Tk k)
      (b : Y ⟶ Tk l), a ≫ m k = b ≫ m l → IsEmpty Y.left := by
    intro k l hkl Y a b hab
    refine ⟨fun y ↦ ?_⟩
    have e := congrArg (fun φ ↦ φ.left) hab
    have e' : w k (a.left y) = w l (b.left y) :=
      congrArg (fun g : Y.left ⟶ W ↦ g y) e
    exact Set.disjoint_left.1 (hdisj k l hkl) ⟨a.left y, rfl⟩ ⟨b.left y, e'.symm⟩
  have := isIso_genHomOf_desc N m hcov hmono hdisj'
  let φ := biproduct.desc fun k ↦ genHomOf N (m k)
  have hgk : ∀ k, biproduct.ι (fun k ↦ genSheaf (Tk k) N) k ≫ φ ≫
      (genHomOf N (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv) =
      (shriekGenIso ℓ ((w k ≫ h) ≫ j) ν).inv ≫ shriekGenMap ℓ j (w k ≫ h) ν := by
    intro k
    have hm : m k ≫ shriekGenObjHom j h = shriekGenObjHom j (w k ≫ h) :=
      MorphismProperty.Over.Hom.ext rfl
    rw [shriekGenMap_eq, Iso.inv_hom_id_assoc, biproduct.ι_desc_assoc]
    change genHomOf N (m k) ≫ genHomOf N (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv =
      genHomOf N (shriekGenObjHom j (w k ≫ h)) ≫ (shriekGenIso ℓ j ν).inv
    have e := reassoc_of% (genHomOf_comp N (m k) (shriekGenObjHom j h))
    rw [hm] at e
    exact e _
  rw [hcMap_eq_zero_iff]
  intro x
  change x.comp (Ext.mk₀ ((shriek (jCompl i)).map ((shriekGenIso ℓ (h ≫ j) ν).hom ≫
    genHomOf N (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv))) (add_zero q) = 0
  rw [CategoryTheory.Functor.map_comp, comp_mk₀_comp]
  refine comp_eq_zero_of_biproduct_iso (jCompl i) φ
    (genHomOf N (shriekGenObjHom j h) ≫ (shriekGenIso ℓ j ν).inv) _ (fun k y ↦ ?_)
  erw [hgk, CategoryTheory.Functor.map_comp, comp_mk₀_comp]
  exact (hcMap_eq_zero_iff i _ q).1 (Hk k) _
end

end
