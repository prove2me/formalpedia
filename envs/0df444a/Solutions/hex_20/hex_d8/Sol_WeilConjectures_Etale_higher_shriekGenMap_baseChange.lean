-- Prove2me | solution 1 for WeilConjectures.Etale.higher_shriekGenMap_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T17:51:36.131006+00:00
-- url     : https://prove2.me/submissions/82a4c9ae-8917-41b7-aff5-8591de75681f

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_6c.hex_62.Def_WeilConjectures_PoincareDuality_ShriekGenTransport
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_43.hex_ae.Thm_WeilConjectures_Etale_pullback_genHomOf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higher_shriekGenMap_baseChange`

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

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.PoincareDuality

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false

section GenNat

variable {U V : Scheme.{0}} (g : V ⟶ U) [AlgebraicGeometry.Etale g] (N : ℕ)

lemma restrCompIso_inv_app_apply {W : Scheme.{0}} (a : W ⟶ V) [AlgebraicGeometry.Etale a]
    (F : SmallEtaleAbelianSheaf U) (T : W.Etale)
    (x : ToType (F.obj.obj (op ((etaleMap g).obj ((etaleMap a).obj T))))) :
    ((restrCompIso a g).inv.app F).hom.app (op T) x =
      F.obj.map ((etaleMapCompIso a g).hom.app T).op x := rfl

lemma genShriekIso_eSec (A : V.Etale) :
    (genShriekIso g N A).hom.hom.app (op ((etaleMap g).obj A)) (eSec ((etaleMap g).obj A) N) =
      ((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N) := by
  have hU : (shriekAdj (A.hom ≫ g)).unit.app (const A.left (zmodAb N)) ≫
      (restr (A.hom ≫ g)).map (genShriekIso g N A).hom =
      (((shriekAdj A.hom).comp (shriekAdj g)).ofNatIsoRight (restrCompIso A.hom g).symm).unit.app
        (const A.left (zmodAb N)) :=
    Adjunction.unit_leftAdjointUniq_hom_app _ _ _
  rw [TraceFormula.Glue.unit_ofNatIsoRight_app, Adjunction.comp_unit_app] at hU
  have h1 := congrArg (fun φ ↦ φ.hom.app (op (termObj A.left))
    ((cAdj A).unit.app (zmodAb N) (ULift.up 1))) hU
  change (genShriekIso g N A).hom.hom.app
      (op ((etaleMap ((etaleMap g).obj A).hom).obj (termObj ((etaleMap g).obj A).left)))
      (eSec' ((etaleMap g).obj A) N) =
    ((restrCompIso A.hom g).inv.app ((shriek g).obj (genSheaf A N))).hom.app (op (termObj A.left))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app
        (op ((etaleMap A.hom).obj (termObj A.left))) (eSec' A N)) at h1
  rw [restrCompIso_inv_app_apply] at h1
  have hmor : ((etaleMapCompIso A.hom g).hom.app (termObj A.left)).op ≫
      (isoTop ((etaleMap g).obj A)).inv.op = ((etaleMap g).map (isoTop A).inv).op := by
    apply Quiver.Hom.unop_inj
    apply MorphismProperty.Over.Hom.ext
    simp [isoTop, etaleMapCompIso]
    rfl
  rw [eSec, eSec, NatTrans.naturality_apply, h1]
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf A N)).hom]
  change _ = ((shriek g).obj (genSheaf A N)).obj.map ((etaleMap g).map (isoTop A).inv).op
    (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op ((etaleMap A.hom).obj (termObj A.left)))
      (eSec' A N))
  rw [← hmor, Functor.map_comp, ConcreteCategory.comp_apply]
  rfl

lemma genHomOf_etaleMap {A B : V.Etale} (m : A ⟶ B) :
    genHomOf N ((etaleMap g).map m) ≫ (genShriekIso g N B).hom =
      (genShriekIso g N A).hom ≫ (shriek g).map (genHomOf N m) := by
  apply hom_ext_eSec
  change (genShriekIso g N B).hom.hom.app _ ((genHomOf N ((etaleMap g).map m)).hom.app _
      (eSec _ N)) = ((shriek g).map (genHomOf N m)).hom.app _
      ((genShriekIso g N A).hom.hom.app _ (eSec _ N))
  rw [genHomOf_app_eSec, NatTrans.naturality_apply, genShriekIso_eSec, genShriekIso_eSec]
  have hu := congrArg (fun φ ↦ φ.hom.app (op A) (eSec A N))
    ((shriekAdj g).unit_naturality (genHomOf N m))
  change ((shriek g).map (genHomOf N m)).hom.app (op ((etaleMap g).obj A))
      (((shriekAdj g).unit.app (genSheaf A N)).hom.app (op A) (eSec A N)) =
    ((shriekAdj g).unit.app (genSheaf B N)).hom.app (op A)
      ((genHomOf N m).hom.app (op A) (eSec A N)) at hu
  rw [genHomOf_app_eSec] at hu
  erw [NatTrans.naturality_apply ((shriekAdj g).unit.app (genSheaf B N)).hom] at hu
  exact hu.symm

end GenNat

section Decomp

variable (ℓ : ℕ) [Fact ℓ.Prime]

lemma shriekGenObjHom_eq {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] :
    shriekGenObjHom g h = (etaleMap g).map (overObjHom h) ≫ (termIso g).hom := by
  apply MorphismProperty.Over.Hom.ext
  exact (Category.comp_id h).symm

theorem exists_shriekGenMap_eq {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g]
    (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] (ν : ℕ) :
    ∃ (α : shriekGen ℓ (h ≫ g) ν ≅ (shriek g).obj (genSheaf (overObj h) (ℓ ^ (ν + 1))))
      (β : (shriek g).obj (genSheaf (termObj V₁) (ℓ ^ (ν + 1))) ≅ shriekGen ℓ g ν),
      shriekGenMap ℓ g h ν =
        α.hom ≫ (shriek g).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h)) ≫ β.hom := by
  refine ⟨shriekGenIso ℓ (h ≫ g) ν ≪≫ genShriekIso g _ (overObj h),
    (genShriekIso g _ (termObj V₁)).symm ≪≫ genHomOfIso _ (termIso g) ≪≫
      (shriekGenIso ℓ g ν).symm, ?_⟩
  have key := genHomOf_etaleMap g (ℓ ^ (ν + 1)) (overObjHom h)
  rw [shriekGenMap_eq, shriekGenObjHom_eq, ← genHomOf_comp]
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, genHomOfIso]
  rw [← reassoc_of% key, Iso.hom_inv_id_assoc]

end Decomp

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale

namespace RSLs5b

open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

private def Conj {C : Type*} [Category C] {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') : Prop :=
  ∃ (α : X ≅ X') (β : Y' ≅ Y), f = α.hom ≫ g ≫ β.hom

private theorem conj_trans {C : Type*} [Category C] {X Y X' Y' X'' Y'' : C} {f : X ⟶ Y}
    {g : X' ⟶ Y'} {k : X'' ⟶ Y''} (h₁ : Conj f g) (h₂ : Conj g k) : Conj f k := by
  obtain ⟨α₁, β₁, e₁⟩ := h₁
  obtain ⟨α₂, β₂, e₂⟩ := h₂
  exact ⟨α₁ ≪≫ α₂, β₂ ≪≫ β₁, by rw [e₁, e₂]; simp⟩

private theorem conj_symm {C : Type*} [Category C] {X Y X' Y' : C} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Conj f g) : Conj g f := by
  obtain ⟨α, β, e⟩ := h
  exact ⟨α.symm, β.symm, by rw [e]; simp⟩

private theorem conj_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y X' Y' : C}
    {f : X ⟶ Y} {g : X' ⟶ Y'} (h : Conj f g) : Conj (F.map f) (F.map g) := by
  obtain ⟨α, β, e⟩ := h
  exact ⟨F.mapIso α, F.mapIso β, by rw [e]; simp⟩

private theorem conj_of_comp {C : Type*} [Category C] {X Y X' Y' : C} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (eA : X ≅ X') (eB : Y ≅ Y') (h : f ≫ eB.hom = eA.hom ≫ g) : Conj f g :=
  ⟨eA, eB.symm, by rw [← Category.assoc, ← h]; simp⟩

private theorem conj_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G)
    {X Y : C} (f : X ⟶ Y) : Conj (F.map f) (G.map f) :=
  conj_of_comp (e.app X) (e.app Y) (e.hom.naturality f)

private theorem conj_natTrans {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (c : F ⟶ G)
    [IsIso c] {X Y : C} (f : X ⟶ Y) : Conj (F.map f) (G.map f) :=
  conj_natIso (asIso c) f

private def bcOverIso {W₀ W₀' V V' : Scheme.{0}} (h : V ⟶ W₀) [AlgebraicGeometry.Etale h]
    (h' : V' ⟶ W₀') [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hH : IsPullback x h' h w) :
    (smallEtaleBaseChange w).obj (overObj h) ≅ overObj h' :=
  MorphismProperty.Over.isoMk hH.isoPullback.symm (hH.isoPullback_inv_snd)

private def bcTermIso {W₀ W₀' : Scheme.{0}} (w : W₀' ⟶ W₀) :
    (smallEtaleBaseChange w).obj (termObj W₀) ≅ termObj W₀' :=
  MorphismProperty.Over.isoMk (IsPullback.of_id_snd (f := w)).isoPullback.symm
    (IsPullback.of_id_snd (f := w)).isoPullback_inv_snd

private theorem bc_overObjHom {W₀ W₀' V V' : Scheme.{0}} (h : V ⟶ W₀) [AlgebraicGeometry.Etale h]
    (h' : V' ⟶ W₀') [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hH : IsPullback x h' h w) :
    (smallEtaleBaseChange w).map (overObjHom h) =
      (bcOverIso h h' hH).hom ≫ overObjHom h' ≫ (bcTermIso w).inv :=
  (IsTerminal.ofIso (termIsTerminal W₀') (bcTermIso w).symm).hom_ext _ _

private theorem conj_genHomOf_bc (N : ℕ) {W₀ W₀' V V' : Scheme.{0}} (h : V ⟶ W₀)
    [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₀') [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀}
    {x : V' ⟶ V} (hH : IsPullback x h' h w) :
    Conj (genHomOf N ((smallEtaleBaseChange w).map (overObjHom h))) (genHomOf N (overObjHom h')) :=
  ⟨genHomOfIso N (bcOverIso h h' hH), genHomOfIso N (bcTermIso w).symm, by
    rw [bc_overObjHom h h' hH, ← genHomOf_comp, ← genHomOf_comp]
    rfl⟩

private theorem conj_pullback_shriekGenMap (ℓ : ℕ) [Fact ℓ.Prime] {U U' W₀ W₀' V V' : Scheme.{0}}
    {u : U' ⟶ U} (a : W₀ ⟶ U) [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U')
    [AlgebraicGeometry.Etale a'] (h : V ⟶ W₀) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₀')
    [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hA : IsPullback w a' a u) (hH : IsPullback x h' h w) (ν : ℕ) :
    Conj ((smallEtalePullback u).map (shriekGenMap ℓ a h ν)) (shriekGenMap ℓ a' h' ν) := by
  obtain ⟨α, β, e⟩ := exists_shriekGenMap_eq ℓ a h ν
  obtain ⟨α', β', e'⟩ := exists_shriekGenMap_eq ℓ a' h' ν
  obtain ⟨eA, eB, eg⟩ := WeilConjectures.Etale.pullback_genHomOf w (ℓ ^ (ν + 1)) (overObjHom h)
  have c₁ : Conj ((smallEtalePullback u).map (shriekGenMap ℓ a h ν))
      ((smallEtalePullback u).map ((shriek a).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h)))) :=
    conj_map _ ⟨α, β, by rw [e]⟩
  have c₂ : Conj ((smallEtalePullback u).map ((shriek a).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))))
      ((shriek a').map ((smallEtalePullback w).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h)))) :=
    conj_natIso (shriekCartesianIso a u w a' hA) _
  have c₃ : Conj ((shriek a').map ((smallEtalePullback w).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))))
      ((shriek a').map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h'))) :=
    conj_map _ (conj_trans (conj_of_comp eA eB eg) (conj_genHomOf_bc _ h h' hH))
  have c₄ : Conj ((shriek a').map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h'))) (shriekGenMap ℓ a' h' ν) :=
    conj_symm ⟨α', β', by rw [e']⟩
  exact conj_trans c₁ (conj_trans c₂ (conj_trans c₃ c₄))

end RSLs5b

open RSLs5b in

/-- Base change of generator maps -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {U P Y U' P' Y' : Scheme.{0}}
    (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y') [IsOpenImmersion j]
    [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
    (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v) (q : ℕ)
    [IsIso (higherShriekBaseChange j p j' p' hJ hP q)] {W₀ W₀' V V' : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U')
    [AlgebraicGeometry.Etale a'] (h : V ⟶ W₀) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₀')
    [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hA : IsPullback w a' a u) (hH : IsPullback x h' h w) (ν : ℕ) :
    ∃ (α : (RfShriek.higher j' p' q).obj (shriekGen ℓ (h' ≫ a') ν) ≅
        (smallEtalePullback v).obj ((RfShriek.higher j p q).obj (shriekGen ℓ (h ≫ a) ν)))
      (β : (smallEtalePullback v).obj ((RfShriek.higher j p q).obj (shriekGen ℓ a ν)) ≅
        (RfShriek.higher j' p' q).obj (shriekGen ℓ a' ν)),
      (RfShriek.higher j' p' q).map (shriekGenMap ℓ a' h' ν) =
        α.hom ≫ (smallEtalePullback v).map ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν)) ≫
          β.hom := by
  have c₁ : Conj ((RfShriek.higher j' p' q).map (shriekGenMap ℓ a' h' ν))
      ((RfShriek.higher j' p' q).map ((smallEtalePullback u).map (shriekGenMap ℓ a h ν))) :=
    conj_map _ (conj_symm (conj_pullback_shriekGenMap ℓ a a' h h' hA hH ν))
  have c₂ : Conj ((RfShriek.higher j' p' q).map ((smallEtalePullback u).map (shriekGenMap ℓ a h ν)))
      ((smallEtalePullback v).map ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν))) :=
    conj_symm (conj_natTrans (higherShriekBaseChange j p j' p' hJ hP q) (shriekGenMap ℓ a h ν))
  obtain ⟨α, β, e⟩ := conj_trans c₁ c₂
  exact ⟨α, β, e⟩

end WeilConjectures.Etale
end

end
