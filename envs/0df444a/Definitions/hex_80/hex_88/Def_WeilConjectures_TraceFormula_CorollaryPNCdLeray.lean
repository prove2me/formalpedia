-- Prove2me | Definitions.hex_80.hex_88.Def_WeilConjectures_TraceFormula_CorollaryPNCdLeray
-- name    : WeilConjectures_TraceFormula_CorollaryPNCdLeray
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T23:10:00.217449+00:00
-- url     : https://prove2.me/theorems/8088fae1-d5f2-5822-b1dc-3a4ddc2fc54d
-- title:
--   Vanishing of morphisms into shifts, and the Leray argument for cohomological dimension
-- statement:
--   - `VanGood V D X`: in a pretriangulated category, $\mathrm{Hom}(V,X[k])=0$ for all $k>D$; stable under isomorphism (`VanGood.of_iso`), extensions in distinguished triangles (`VanGood.of_triangle`) and checked on single complexes for objects concentrated in one degree (`VanGood.of_single`).
--   - `HHomEquiv`, `subsingleton_H_iff_hom`: $H^q(X,F)\cong\mathrm{Hom}(\mathbb Z_X,F[q])$ in the derived category.
--   - `vanGood_single`, `subsingleton_hom_of_push`, `subsingleton_H_of_vanGood_push`: vanishing of $H^q(Y,F)$ deduced from vanishing for the pushed-forward complex along $f:Y\to X$.
--   - `subsingleton_hom_of_iso`, `subsingleton_hom_of_iso_source`: transport along isomorphisms.
-- source:
--   Stacks Project, chapter Cohomology on Sites (chapter PDF compiled 2026-07-14), Lemma 14.6 (tag 0733), p. 23 (if $R^qf_*F=0$ for $q>0$ then $H^p(C,F)=H^p(D,f_*F)$). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_36.hex_2b.Def_WeilConjectures_TraceFormula_CorollaryModEllLeray

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Vanishing of morphisms into shifts, and the Leray argument for cohomological dimension -/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian CategoryTheory.Pretriangulated AlgebraicGeometry Opposite FiniteFields.Etale DerivedCategory

namespace WeilConjectures.TraceFormula.ModEll.PNCd

open WeilConjectures.Etale WeilConjectures.TraceFormula.Proj WeilConjectures.TraceFormula.ModEll

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section General

variable {𝒞 : Type*} [Category* 𝒞]

lemma subsingleton_hom_of_iso {W X Y : 𝒞} (e : X ≅ Y) (h : Subsingleton (W ⟶ X)) :
    Subsingleton (W ⟶ Y) :=
  ((Iso.refl W).homCongr e).symm.subsingleton

lemma subsingleton_hom_of_iso_source {W W' X : 𝒞} (e : W ≅ W') (h : Subsingleton (W ⟶ X)) :
    Subsingleton (W' ⟶ X) :=
  (e.homCongr (Iso.refl X)).symm.subsingleton

end General

section Triang

variable {𝒞 : Type*} [Category* 𝒞] [HasZeroObject 𝒞] [HasShift 𝒞 ℤ] [Preadditive 𝒞]
  [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive] [Pretriangulated 𝒞] (V : 𝒞)

/-- `Hom(V, X⟦k⟧)` is trivial for all `k > D`. -/
def VanGood (D : ℤ) (X : 𝒞) : Prop := ∀ k : ℤ, D < k → Subsingleton (V ⟶ X⟦k⟧)

variable {V}

omit [HasZeroObject 𝒞] [Preadditive 𝒞] [∀ n : ℤ, (shiftFunctor 𝒞 n).Additive]
  [Pretriangulated 𝒞] in
theorem VanGood.of_iso {D : ℤ} {X Y : 𝒞} (e : X ≅ Y) (h : VanGood V D X) : VanGood V D Y :=
  fun k hk ↦ subsingleton_hom_of_iso ((shiftFunctor 𝒞 k).mapIso e) (h k hk)

theorem VanGood.of_triangle {D : ℤ} (T : Triangle 𝒞) (hT : T ∈ distTriang 𝒞)
    (h₁ : VanGood V D T.obj₁) (h₃ : VanGood V D T.obj₃) : VanGood V D T.obj₂ := by
  intro k hk
  let S := (Triangle.shiftFunctor 𝒞 k).obj T
  have hS : S ∈ distTriang 𝒞 := Triangle.shift_distinguished T hT k
  have s₁ : Subsingleton (V ⟶ S.obj₁) := h₁ k hk
  have s₃ : Subsingleton (V ⟶ S.obj₃) := h₃ k hk
  refine ⟨fun y y' ↦ ?_⟩
  have key : ∀ y : V ⟶ S.obj₂, y = 0 := by
    intro y
    obtain ⟨x, hx⟩ := Triangle.coyoneda_exact₂ S hS y (Subsingleton.elim _ _)
    rw [hx, Subsingleton.elim x 0, zero_comp]
  rw [key y, key y']

end Triang

section Bounded

variable {𝒜 : Type*} [Category* 𝒜] [Abelian 𝒜] [HasDerivedCategory 𝒜]
  (V : DerivedCategory 𝒜) (D : ℤ) (P : ℤ → 𝒜 → Prop)

theorem VanGood.of_single (hPi : ∀ {A B : 𝒜} (n : ℤ), (A ≅ B) → P n A → P n B)
    (hP : ∀ (A : 𝒜) (n : ℤ), P n A → VanGood V D ((singleFunctor 𝒜 n).obj A))
    (X : DerivedCategory 𝒜) (a : ℤ) [X.IsGE a] [X.IsLE a]
    (hX : P a ((homologyFunctor 𝒜 a).obj X)) : VanGood V D X := by
  obtain ⟨Y, ⟨e⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE X a
  have hY : P a Y := hPi a ((homologyFunctor 𝒜 a).mapIso e ≪≫
    (singleFunctorCompHomologyFunctorIso 𝒜 a).app Y) hX
  exact (hP Y a hY).of_iso e.symm

end Bounded

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

section Hom

variable {X : Scheme.{0}}

/-- `H^q(X, F) ≃ Hom(ℤ_X, F⟦q⟧)` in the derived category. -/
def HHomEquiv (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    F.H q ≃ (VT (topEtale X) ⟶ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :=
  let A := freeSheaf (smallEtaleSiteTopology X) (topEtale X)
  let e₁ : Ext A F q ≃ ((singleFunctor _ 0).obj A ⟶ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :=
    Ext.homEquiv
  let e₂ := (((singleFunctorIsoCompQ (SmallEtaleAbelianSheaf X) 0).app A).homCongr
    (Iso.refl (((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧)))
  ((extTopEquiv F q).symm.trans e₁).trans e₂

theorem subsingleton_H_iff_hom (F : SmallEtaleAbelianSheaf X) (q : ℕ) :
    Subsingleton (F.H q) ↔
      Subsingleton (VT (topEtale X) ⟶ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧) :=
  (HHomEquiv F q).subsingleton_congr

theorem vanGood_single {A : SmallEtaleAbelianSheaf X} (D n : ℤ)
    (hA : ∀ m : ℕ, D < m + n → Subsingleton (A.H m)) :
    VanGood (VT (topEtale X)) D ((singleFunctor _ n).obj A) := by
  intro k hk
  let e : ((singleFunctor _ n).obj A)⟦k⟧ ≅ ((singleFunctor _ 0).obj A)⟦k - n⟧ :=
    (shiftFunctor _ k).mapIso (((singleFunctors _).shiftIso (-n) n 0 (by omega)).app A).symm ≪≫
      ((shiftFunctorAdd' _ (-n) k (k - n) (by omega)).app _).symm
  refine subsingleton_hom_of_iso e.symm ?_
  rcases lt_or_ge (k - n) 0 with h | h
  · have : (((singleFunctor _ 0).obj A)⟦k - n⟧).IsGE (n - k) :=
      TStructure.t.isGE_shift _ 0 (k - n) (n - k) (by omega)
    exact subsingleton_hom_of_isLE_of_isGE (VT (topEtale X))
      (((singleFunctor _ 0).obj A)⟦k - n⟧) 0 (n - k) (by omega)
  · obtain ⟨m, hm⟩ : ∃ m : ℕ, (m : ℤ) = k - n := ⟨(k - n).toNat, by omega⟩
    rw [← hm]
    exact (subsingleton_H_iff_hom A m).1 (hA m (by omega))

end Hom

section Leray

variable {X Y : Scheme.{0}} (f : Y ⟶ X)

theorem subsingleton_hom_of_push (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ) (d : ℤ)
    [I.IsStrictlyGE d] [∀ n, Injective (I.X n)]
    (h : Subsingleton (VT (topEtale X) ⟶ Q.obj ((cxPush f).obj I))) :
    Subsingleton (VT (topEtale Y) ⟶ Q.obj I) := by
  have : I.IsKInjective := CochainComplex.isKInjective_of_injective I d
  have : ∀ n, Injective (((cxPush f).obj I).X n) := fun n ↦ injective_pushforward f (I.X n)
  have : CochainComplex.IsKInjective ((cxPush f).obj I) :=
    CochainComplex.isKInjective_of_injective _ d
  let T := topEtale X
  let adjf := smallEtalePullbackPushforwardAdjunction f
  let AX := freeSheaf (smallEtaleSiteTopology X) T
  let AY := freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj T)
  let m := fun (a : (qt Y).obj (sg AY) ⟶ (qt Y).obj I) ↦ hoTrans adjf ((qt Y).map (eY T) ≫ a)
  have hm : Function.Bijective m :=
    (hoTrans_bijective adjf).comp (bijective_precomp ((qt Y).map (eY T)))
  have h₁ : Subsingleton ((qt X).obj (sg AX) ⟶ (qt X).obj ((cxPush f).obj I)) :=
    (toD_bijective (sg AX) ((cxPush f).obj I)).1.subsingleton
  have h₂ : Subsingleton ((qt Y).obj (sg AY) ⟶ (qt Y).obj I) := hm.1.subsingleton
  have h₃ : Subsingleton (VT ((smallEtaleBaseChange f).obj T) ⟶ Q.obj I) :=
    (toD_bijective (sg AY) I).2.subsingleton
  have hT : IsTerminal T := termIsTerminal X
  let u : (smallEtaleBaseChange f).obj T ≅ topEtale Y :=
    (IsTerminal.isTerminalObj _ _ hT).uniqueUpToIso (termIsTerminal Y)
  let eS : VT ((smallEtaleBaseChange f).obj T) ≅ VT (topEtale Y) :=
    Q.mapIso ((HomologicalComplex.single _ _ 0).mapIso ((freeSheafFunctor _).mapIso u))
  exact subsingleton_hom_of_iso_source eS h₃

theorem subsingleton_H_of_vanGood_push {F : SmallEtaleAbelianSheaf Y} (R : InjectiveResolution F)
    (D : ℤ) (h : VanGood (VT (topEtale X)) D (Q.obj ((cxPush f).obj R.cochainComplex))) (q : ℕ)
    (hq : D < q) : Subsingleton (F.H q) := by
  let I := R.cochainComplex⟦(q : ℤ)⟧
  have : I.IsStrictlyGE (-q) := R.cochainComplex.isStrictlyGE_shift 0 q (-q) (by omega)
  have : ∀ n, Injective (I.X n) := fun n ↦
    inferInstanceAs (Injective (R.cochainComplex.X (n + q)))
  let e : (Q.obj ((cxPush f).obj R.cochainComplex))⟦(q : ℤ)⟧ ≅ Q.obj ((cxPush f).obj I) :=
    (Q.commShiftIso (q : ℤ)).symm.app _ ≪≫
      Q.mapIso (((cxPush f).commShiftIso (q : ℤ)).symm.app _)
  have hY := subsingleton_hom_of_push f I (-q) (subsingleton_hom_of_iso e (h q hq))
  let eT : Q.obj I ≅ ((singleFunctor _ 0).obj F)⟦(q : ℤ)⟧ :=
    (Q.commShiftIso (q : ℤ)).app R.cochainComplex ≪≫ (shiftFunctor _ (q : ℤ)).mapIso
      ((asIso (Q.map R.ι')).symm ≪≫ ((singleFunctorIsoCompQ _ 0).app F).symm)
  exact (subsingleton_H_iff_hom F q).2 (subsingleton_hom_of_iso eT hY)

end Leray

end WeilConjectures.TraceFormula.ModEll.PNCd


