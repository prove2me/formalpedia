-- Prove2me | solution 1 for WeilConjectures.Etale.higher_shriekGen_baseChange_cocycle
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T23:19:55.055983+00:00
-- url     : https://prove2.me/submissions/d9ed7cca-3704-47d5-9e9c-64dc6cb226e4

import Mathlib
import Definitions.hex_ac.hex_d3.Def_WeilConjectures_Etale_HigherShriekBaseChange
import Definitions.hex_a7.hex_e0.Def_WeilConjectures_CurveTrace_TraceConjugate
import Theorems.hex_8b.hex_59.Thm_WeilConjectures_Etale_etaleAug_baseChange_etale
import Theorems.hex_41.hex_a8.Thm_WeilConjectures_Etale_genSheaf_pullback_paste
import Theorems.hex_62.hex_59.Thm_WeilConjectures_Etale_genTermIso_pullback
import Theorems.hex_95.hex_a8.Thm_WeilConjectures_Etale_higherDirectImageBaseChange_paste
import Theorems.hex_c5.hex_88.Thm_WeilConjectures_Etale_shriekCartesianIso_paste

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.higher_shriekGen_baseChange_cocycle`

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

end Decomp

end WeilConjectures.PoincareDuality
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

universe u

namespace WeilConjectures.Etale

variable {U P Y U' P' Y' : Scheme.{u}} (j : U ⟶ P) (p : P ⟶ Y) (j' : U' ⟶ P') (p' : P' ⟶ Y')
  [IsOpenImmersion j] [IsOpenImmersion j'] {i : P' ⟶ P} {u : U' ⟶ U} {v : Y' ⟶ Y}
  (hJ : IsPullback u j' j i) (hP : IsPullback i p' p v)

theorem higherShriekBaseChange_app (q : ℕ) (F : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j' p' hJ hP q).app F =
      higherDirectImageBaseChange hP q ((shriek j).obj F) ≫
        (higherDirectImage p' q).map ((shriekCartesianIso j i u j' hJ).hom.app F) := by
  simp [higherShriekBaseChange, higherDirectImageBaseChangeNat]

end WeilConjectures.Etale
end

end

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality

namespace WeilConjectures.Etale.RScrivG

open WeilConjectures.Etale.TorsionColim WeilConjectures.PoincareDuality

set_option backward.isDefEq.respectTransparency.types false

variable {X X' : Scheme.{0}} (u : X' ⟶ X) (N : ℕ)

private lemma pb_additive : (smallEtalePullback u).Additive :=
  rightExactFunctor_le_additiveFunctor _ _ _ (by
    simp only [rightExactFunctor_iff]
    infer_instance)

private lemma pb_nsmul_id (Z : SmallEtaleAbelianSheaf X) :
    (smallEtalePullback u).map (N • 𝟙 Z) = N • 𝟙 _ := by
  have := pb_additive u
  rw [Functor.map_nsmul, CategoryTheory.Functor.map_id]

private def pbIsColimit (A : X.Etale) :=
  isColimitCoforkMapOfIsColimit' (smallEtalePullback u) _ (freeToGenIsColimit N A)

private lemma cond_hom (A : X.Etale) :
    (smallEtalePullback u).map (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X) A)) ≫
      (pullbackFreeIso u A).hom ≫ freeToGen N ((smallEtaleBaseChange u).obj A) = 0 := by
  rw [pb_nsmul_id, Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul,
    ← Category.id_comp (freeToGen N _), ← Preadditive.nsmul_comp, nsmul_comp_freeToGen,
    Limits.comp_zero]

private lemma cond_inv (A : X.Etale) :
    (N • 𝟙 (freeSheaf (smallEtaleSiteTopology X') ((smallEtaleBaseChange u).obj A))) ≫
      (pullbackFreeIso u A).inv ≫ (smallEtalePullback u).map (freeToGen N A) = 0 := by
  rw [Preadditive.nsmul_comp, Category.id_comp, ← Preadditive.comp_nsmul,
    ← Category.id_comp ((smallEtalePullback u).map (freeToGen N A)), ← Preadditive.nsmul_comp,
    ← pb_nsmul_id, ← Functor.map_comp, nsmul_comp_freeToGen, Functor.map_zero, Limits.comp_zero]

private def eHom (A : X.Etale) :
    (smallEtalePullback u).obj (genSheaf A N) ⟶ genSheaf ((smallEtaleBaseChange u).obj A) N :=
  Cofork.IsColimit.desc (pbIsColimit u N A)
    ((pullbackFreeIso u A).hom ≫ freeToGen N ((smallEtaleBaseChange u).obj A))
    (by rw [Limits.zero_comp]; exact cond_hom u N A)

private def eInv (A : X.Etale) :
    genSheaf ((smallEtaleBaseChange u).obj A) N ⟶ (smallEtalePullback u).obj (genSheaf A N) :=
  Cofork.IsColimit.desc (freeToGenIsColimit N ((smallEtaleBaseChange u).obj A))
    ((pullbackFreeIso u A).inv ≫ (smallEtalePullback u).map (freeToGen N A))
    (by rw [Limits.zero_comp]; exact cond_inv u N A)

private lemma eHom_fac (A : X.Etale) :
    (smallEtalePullback u).map (freeToGen N A) ≫ eHom u N A =
      (pullbackFreeIso u A).hom ≫ freeToGen N ((smallEtaleBaseChange u).obj A) :=
  Cofork.IsColimit.π_desc (pbIsColimit u N A)

private lemma eInv_fac (A : X.Etale) :
    freeToGen N ((smallEtaleBaseChange u).obj A) ≫ eInv u N A =
      (pullbackFreeIso u A).inv ≫ (smallEtalePullback u).map (freeToGen N A) :=
  Cofork.IsColimit.π_desc (freeToGenIsColimit N ((smallEtaleBaseChange u).obj A))

private lemma epi_pb (A : X.Etale) : Epi ((smallEtalePullback u).map (freeToGen N A)) := by
  have := epi_freeToGen N A
  infer_instance

def eIso (A : X.Etale) :
    (smallEtalePullback u).obj (genSheaf A N) ≅ genSheaf ((smallEtaleBaseChange u).obj A) N where
  hom := eHom u N A
  inv := eInv u N A
  hom_inv_id := by
    have := epi_pb u N A
    rw [← cancel_epi ((smallEtalePullback u).map (freeToGen N A)), reassoc_of% (eHom_fac u N A),
      eInv_fac, Iso.hom_inv_id_assoc, Category.comp_id]
  inv_hom_id := by
    have := epi_freeToGen N ((smallEtaleBaseChange u).obj A)
    rw [← cancel_epi (freeToGen N ((smallEtaleBaseChange u).obj A)), reassoc_of% (eInv_fac u N A),
      eHom_fac, Iso.inv_hom_id_assoc, Category.comp_id]

lemma eIso_naturality {A B : X.Etale} (m : A ⟶ B) :
    (smallEtalePullback u).map (genHomOf N m) ≫ (eIso u N B).hom =
      (eIso u N A).hom ≫ genHomOf N ((smallEtaleBaseChange u).map m) := by
  have := epi_pb u N A
  rw [← cancel_epi ((smallEtalePullback u).map (freeToGen N A)), ← Functor.map_comp_assoc,
    ← freeToGen_naturality, Functor.map_comp_assoc]
  change _ ≫ (smallEtalePullback u).map (freeToGen N B) ≫ eHom u N B =
    (smallEtalePullback u).map (freeToGen N A) ≫ eHom u N A ≫ _
  rw [eHom_fac, reassoc_of% (eHom_fac u N A), ← freeToGen_naturality]
  have hn := leftAdjFreeIso_hom_naturality (smallEtaleSiteTopology X') (smallEtaleSiteTopology X)
    (smallEtaleBaseChange u) (smallEtalePullbackPushforwardAdjunction u) m
  erw [reassoc_of% hn]

end WeilConjectures.Etale.RScrivG

namespace WeilConjectures.Etale.RScriv

open WeilConjectures.Etale.TorsionColim
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.Etale.RScrivG (eIso eIso_naturality)

set_option backward.isDefEq.respectTransparency.types false

def ConjR {C : Type*} [Category C] {X Y X' Y' : C} (f : X ⟶ Y) (g : X' ⟶ Y') (β : Y' ≅ Y) : Prop :=
  ∃ α : X ≅ X', f = α.hom ≫ g ≫ β.hom

theorem cr_trans {C : Type*} [Category C] {X Y X' Y' X'' Y'' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} {k : X'' ⟶ Y''}
    {β₁ : Y' ≅ Y} {β₂ : Y'' ≅ Y'} (h₁ : ConjR f g β₁) (h₂ : ConjR g k β₂) : ConjR f k (β₂ ≪≫ β₁) := by
  obtain ⟨α₁, e₁⟩ := h₁
  obtain ⟨α₂, e₂⟩ := h₂
  exact ⟨α₁ ≪≫ α₂, by rw [e₁, e₂]; simp⟩

theorem cr_symm {C : Type*} [Category C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} {β : Y' ≅ Y}
    (h : ConjR f g β) : ConjR g f β.symm := by
  obtain ⟨α, e⟩ := h
  exact ⟨α.symm, by rw [e]; simp⟩

theorem cr_map {C D : Type*} [Category C] [Category D] (F : C ⥤ D) {X Y X' Y' : C} {f : X ⟶ Y}
    {g : X' ⟶ Y'} {β : Y' ≅ Y} (h : ConjR f g β) : ConjR (F.map f) (F.map g) (F.mapIso β) := by
  obtain ⟨α, e⟩ := h
  exact ⟨F.mapIso α, by rw [e]; simp⟩

theorem cr_of_comp {C : Type*} [Category C] {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (eA : X ≅ X')
    (eB : Y ≅ Y') (h : f ≫ eB.hom = eA.hom ≫ g) : ConjR f g eB.symm :=
  ⟨eA, by rw [← Category.assoc, ← h]; simp⟩

theorem cr_natIso {C D : Type*} [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G) {X Y : C}
    (f : X ⟶ Y) : ConjR (F.map f) (G.map f) (e.app Y).symm :=
  cr_of_comp (e.app X) (e.app Y) (e.hom.naturality f)

def bcOverIso {W₀ W₀' V V' : Scheme.{0}} (h : V ⟶ W₀) [AlgebraicGeometry.Etale h]
    (h' : V' ⟶ W₀') [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hH : IsPullback x h' h w) :
    (smallEtaleBaseChange w).obj (overObj h) ≅ overObj h' :=
  MorphismProperty.Over.isoMk hH.isoPullback.symm (hH.isoPullback_inv_snd)

def bcTermIso {W₀ W₀' : Scheme.{0}} (w : W₀' ⟶ W₀) :
    (smallEtaleBaseChange w).obj (termObj W₀) ≅ termObj W₀' :=
  MorphismProperty.Over.isoMk (IsPullback.of_id_snd (f := w)).isoPullback.symm
    (IsPullback.of_id_snd (f := w)).isoPullback_inv_snd

theorem bc_overObjHom {W₀ W₀' V V' : Scheme.{0}} (h : V ⟶ W₀) [AlgebraicGeometry.Etale h]
    (h' : V' ⟶ W₀') [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hH : IsPullback x h' h w) :
    (smallEtaleBaseChange w).map (overObjHom h) =
      (bcOverIso h h' hH).hom ≫ overObjHom h' ≫ (bcTermIso w).inv :=
  (IsTerminal.ofIso (termIsTerminal W₀') (bcTermIso w).symm).hom_ext _ _

def βe (ℓ : ℕ) [Fact ℓ.Prime] {U V₁ : Scheme.{0}} (g : V₁ ⟶ U) [AlgebraicGeometry.Etale g] (ν : ℕ) :
    (shriek g).obj (genSheaf (termObj V₁) (ℓ ^ (ν + 1))) ≅ shriekGen ℓ g ν :=
  (genShriekIso g _ (termObj V₁)).symm ≪≫ genHomOfIso _ (termIso g) ≪≫ (shriekGenIso ℓ g ν).symm

set_option backward.isDefEq.respectTransparency false in
theorem shriekGenMap_eq_explicit (ℓ : ℕ) [Fact ℓ.Prime] {U V₁ W : Scheme.{0}} (g : V₁ ⟶ U)
    [AlgebraicGeometry.Etale g] (h : W ⟶ V₁) [AlgebraicGeometry.Etale h] (ν : ℕ) :
    ConjR (shriekGenMap ℓ g h ν) ((shriek g).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))) (βe ℓ g ν) := by
  refine ⟨shriekGenIso ℓ (h ≫ g) ν ≪≫ genShriekIso g _ (overObj h), ?_⟩
  have key := genHomOf_etaleMap g (ℓ ^ (ν + 1)) (overObjHom h)
  rw [shriekGenMap_eq, shriekGenObjHom_eq, ← genHomOf_comp]
  simp only [βe, Iso.trans_hom, Iso.symm_hom, Category.assoc, genHomOfIso]
  rw [← reassoc_of% key, Iso.hom_inv_id_assoc]

def βp (ℓ : ℕ) [Fact ℓ.Prime] {U U' W₀ W₀' : Scheme.{0}} {u : U' ⟶ U} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U') [AlgebraicGeometry.Etale a'] {w : W₀' ⟶ W₀}
    (hA : IsPullback w a' a u) (ν : ℕ) :
    shriekGen ℓ a' ν ≅ (smallEtalePullback u).obj (shriekGen ℓ a ν) :=
  (((βe ℓ a' ν).symm ≪≫ (shriek a').mapIso ((genHomOfIso (ℓ ^ (ν + 1)) (bcTermIso w).symm ≪≫
      (eIso w (ℓ ^ (ν + 1)) (termObj W₀)).symm))) ≪≫
    ((shriekCartesianIso a u w a' hA).app (genSheaf (termObj W₀) (ℓ ^ (ν + 1)))).symm) ≪≫
    (smallEtalePullback u).mapIso (βe ℓ a ν)

theorem conj_pullback (ℓ : ℕ) [Fact ℓ.Prime] {U U' W₀ W₀' V V' : Scheme.{0}}
    {u : U' ⟶ U} (a : W₀ ⟶ U) [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U')
    [AlgebraicGeometry.Etale a'] (h : V ⟶ W₀) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₀')
    [AlgebraicGeometry.Etale h'] {w : W₀' ⟶ W₀} {x : V' ⟶ V}
    (hA : IsPullback w a' a u) (hH : IsPullback x h' h w) (ν : ℕ) :
    ConjR ((smallEtalePullback u).map (shriekGenMap ℓ a h ν)) (shriekGenMap ℓ a' h' ν) (βp ℓ a a' hA ν) := by
  have c₁ : ConjR ((smallEtalePullback u).map (shriekGenMap ℓ a h ν))
      ((smallEtalePullback u).map ((shriek a).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))))
      ((smallEtalePullback u).mapIso (βe ℓ a ν)) :=
    cr_map (smallEtalePullback u) (shriekGenMap_eq_explicit ℓ a h ν)
  have c₂ : ConjR ((smallEtalePullback u).map ((shriek a).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))))
      ((shriek a').map ((smallEtalePullback w).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))))
      ((shriekCartesianIso a u w a' hA).app (genSheaf (termObj W₀) (ℓ ^ (ν + 1)))).symm :=
    cr_natIso (shriekCartesianIso a u w a' hA) (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))
  have c₃a : ConjR ((smallEtalePullback w).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h)))
      (genHomOf (ℓ ^ (ν + 1)) ((smallEtaleBaseChange w).map (overObjHom h)))
      (eIso w (ℓ ^ (ν + 1)) (termObj W₀)).symm :=
    cr_of_comp (eIso w (ℓ ^ (ν + 1)) (overObj h)) (eIso w (ℓ ^ (ν + 1)) (termObj W₀))
      (eIso_naturality w (ℓ ^ (ν + 1)) (overObjHom h))
  have c₃b : ConjR (genHomOf (ℓ ^ (ν + 1)) ((smallEtaleBaseChange w).map (overObjHom h)))
      (genHomOf (ℓ ^ (ν + 1)) (overObjHom h')) (genHomOfIso (ℓ ^ (ν + 1)) (bcTermIso w).symm) :=
    ⟨genHomOfIso (ℓ ^ (ν + 1)) (bcOverIso h h' hH), by
      rw [bc_overObjHom h h' hH, ← genHomOf_comp, ← genHomOf_comp]
      rfl⟩
  have c₃ : ConjR ((shriek a').map ((smallEtalePullback w).map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h))))
      ((shriek a').map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h')))
      ((shriek a').mapIso (genHomOfIso (ℓ ^ (ν + 1)) (bcTermIso w).symm ≪≫ (eIso w (ℓ ^ (ν + 1)) (termObj W₀)).symm)) :=
    cr_map (shriek a') (cr_trans c₃a c₃b)
  have c₄ : ConjR ((shriek a').map (genHomOf (ℓ ^ (ν + 1)) (overObjHom h'))) (shriekGenMap ℓ a' h' ν)
      (βe ℓ a' ν).symm :=
    cr_symm (shriekGenMap_eq_explicit ℓ a' h' ν)
  exact cr_trans c₁ (cr_trans c₂ (cr_trans c₃ c₄))

end WeilConjectures.Etale.RScriv

namespace WeilConjectures.Etale.RScrivC

open WeilConjectures.Etale.TorsionColim
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)
open WeilConjectures.Etale.RScrivG (eIso eIso_naturality)
open WeilConjectures.Etale.RScriv
open WeilConjectures.Etale.CohPb (bcComp)
open WeilConjectures.PoincareDuality.FundSucc (genTermIso)
open WeilConjectures.PoincareDuality.TraceFK (etaleAug)
open WeilConjectures.Etale.TorsionColim (zmodAb)

set_option backward.isDefEq.respectTransparency.types false

theorem eIso_fac {X X' : Scheme.{0}} (u : X' ⟶ X) (N : ℕ) (A : X.Etale) :
    (smallEtalePullback u).map (freeToGen N A) ≫ (eIso u N A).hom =
      (pullbackFreeIso u A).hom ≫ freeToGen N ((smallEtaleBaseChange u).obj A) :=
  WeilConjectures.Etale.RScrivG.eHom_fac u N A

theorem epi_pb' {X X' : Scheme.{0}} (u : X' ⟶ X) (N : ℕ) (A : X.Etale) :
    Epi ((smallEtalePullback u).map (freeToGen N A)) := by
  have := epi_freeToGen N A
  infer_instance

theorem eIso_comp {X X' X'' : Scheme.{0}} (w₂ : X'' ⟶ X') (w₁ : X' ⟶ X) (N : ℕ) (A : X.Etale) :
    (eIso (w₂ ≫ w₁) N A).hom = (smallEtalePullbackComp w₂ w₁).hom.app _ ≫
      (smallEtalePullback w₂).map (eIso w₁ N A).hom ≫ (eIso w₂ N ((smallEtaleBaseChange w₁).obj A)).hom ≫
        genHomOf N ((bcComp w₂ w₁).inv.app A) := by
  have := epi_pb' (w₂ ≫ w₁) N A
  rw [← cancel_epi ((smallEtalePullback (w₂ ≫ w₁)).map (freeToGen N A)), eIso_fac]
  exact (genSheaf_pullback_paste w₂ w₁ N A _ (eIso_fac w₁ N A) _ (eIso_fac w₂ N _)).symm

theorem genKey {W₀ W₁ W₂ : Scheme.{0}} (w₁ : W₁ ⟶ W₀) (w₂ : W₂ ⟶ W₁) (N : ℕ) :
    (smallEtalePullbackComp w₂ w₁).inv.app (genSheaf (termObj W₀) N) ≫
        (eIso (w₂ ≫ w₁) N (termObj W₀)).hom ≫ genHomOf N (bcTermIso (w₂ ≫ w₁)).hom =
      (smallEtalePullback w₂).map ((eIso w₁ N (termObj W₀)).hom ≫ genHomOf N (bcTermIso w₁).hom) ≫
        (eIso w₂ N (termObj W₁)).hom ≫ genHomOf N (bcTermIso w₂).hom := by
  rw [eIso_comp]
  simp only [Category.assoc]
  rw [Iso.inv_hom_id_app_assoc, Functor.map_comp, Category.assoc, reassoc_of% (eIso_naturality w₂ N
    (bcTermIso w₁).hom), genHomOf_comp, genHomOf_comp]
  congr 3
  exact (termIsTerminal W₂).hom_ext _ _

theorem βp_inv_eq (ℓ : ℕ) [Fact ℓ.Prime] {U U' W₀ W₀' : Scheme.{0}} {u : U' ⟶ U} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U') [AlgebraicGeometry.Etale a'] {w : W₀' ⟶ W₀}
    (hA : IsPullback w a' a u) (ν : ℕ) :
    (βp ℓ a a' hA ν).inv = (smallEtalePullback u).map (βe ℓ a ν).inv ≫
      (shriekCartesianIso a u w a' hA).hom.app (genSheaf (termObj W₀) (ℓ ^ (ν + 1))) ≫
      (shriek a').map ((eIso w (ℓ ^ (ν + 1)) (termObj W₀)).hom ≫ genHomOf (ℓ ^ (ν + 1)) (bcTermIso w).hom) ≫
      (βe ℓ a' ν).hom := by
  simp only [βp, Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, Functor.mapIso_hom, Iso.app_hom,
    Category.assoc, genHomOfIso, Iso.symm_hom]

theorem βp_cocycle (ℓ : ℕ) [Fact ℓ.Prime] {U U₁ U₂ W₀ W₁ W₂ : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a₁ : W₁ ⟶ U₁) [AlgebraicGeometry.Etale a₁] (a₂ : W₂ ⟶ U₂)
    [AlgebraicGeometry.Etale a₂] {u₁ : U₁ ⟶ U} {u₂ : U₂ ⟶ U₁} {w₁ : W₁ ⟶ W₀} {w₂ : W₂ ⟶ W₁}
    (hA₁ : IsPullback w₁ a₁ a u₁) (hA₂ : IsPullback w₂ a₂ a₁ u₂) (hA : IsPullback (w₂ ≫ w₁) a₂ a (u₂ ≫ u₁))
    (ν : ℕ) :
    (βp ℓ a a₂ hA ν).inv = (smallEtalePullbackComp u₂ u₁).hom.app _ ≫
      (smallEtalePullback u₂).map (βp ℓ a a₁ hA₁ ν).inv ≫ (βp ℓ a₁ a₂ hA₂ ν).inv := by
  rw [βp_inv_eq, βp_inv_eq, βp_inv_eq]
  have hp := shriekCartesianIso_paste a hA₁ hA₂ (genSheaf (termObj W₀) (ℓ ^ (ν + 1)))
  have n1 := (smallEtalePullbackComp u₂ u₁).hom.naturality (βe ℓ a ν).inv
  have n2 := (shriekCartesianIso a₁ u₂ w₂ a₂ hA₂).hom.naturality
    ((eIso w₁ (ℓ ^ (ν + 1)) (termObj W₀)).hom ≫ genHomOf (ℓ ^ (ν + 1)) (bcTermIso w₁).hom)
  simp only [Functor.comp_map, Functor.comp_obj] at n1 n2
  rw [(smallEtalePullback u₂).map_comp, (smallEtalePullback u₂).map_comp, (smallEtalePullback u₂).map_comp]
  simp only [Category.assoc]
  rw [← reassoc_of% n1, ← Functor.map_comp_assoc (smallEtalePullback u₂) (βe ℓ a₁ ν).hom, Iso.hom_inv_id,
    CategoryTheory.Functor.map_id, Category.id_comp, reassoc_of% n2]
  erw [hp]
  simp only [Category.assoc]
  rw [← (shriek a₂).map_comp_assoc, ← (shriek a₂).map_comp_assoc, genKey]

theorem hSBC_cocycle {U P Y U₁ P₁ Y₁ U₂ P₂ Y₂ : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j]
    (j₁ : U₁ ⟶ P₁) (p₁ : P₁ ⟶ Y₁) [IsOpenImmersion j₁] (j₂ : U₂ ⟶ P₂) (p₂ : P₂ ⟶ Y₂) [IsOpenImmersion j₂]
    {i₁ : P₁ ⟶ P} {u₁ : U₁ ⟶ U} {v₁ : Y₁ ⟶ Y} (hJ₁ : IsPullback u₁ j₁ j i₁) (hP₁ : IsPullback i₁ p₁ p v₁)
    {i₂ : P₂ ⟶ P₁} {u₂ : U₂ ⟶ U₁} {v₂ : Y₂ ⟶ Y₁} (hJ₂ : IsPullback u₂ j₂ j₁ i₂)
    (hP₂ : IsPullback i₂ p₂ p₁ v₂) (hJ : IsPullback (u₂ ≫ u₁) j₂ j (i₂ ≫ i₁))
    (hP : IsPullback (i₂ ≫ i₁) p₂ p (v₂ ≫ v₁)) (q : ℕ) (G : SmallEtaleAbelianSheaf U) :
    (higherShriekBaseChange j p j₂ p₂ hJ hP q).app G =
      (smallEtalePullbackComp v₂ v₁).hom.app _ ≫
        (smallEtalePullback v₂).map ((higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q).app G) ≫
        (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q).app ((smallEtalePullback u₁).obj G) ≫
        (RfShriek.higher j₂ p₂ q).map ((smallEtalePullbackComp u₂ u₁).inv.app G) := by
  rw [higherShriekBaseChange_app, higherShriekBaseChange_app, higherShriekBaseChange_app]
  have hd := higherDirectImageBaseChange_paste hP₁ hP₂ q ((shriek j).obj G)
  have hs := shriekCartesianIso_paste j hJ₁ hJ₂ G
  have nat : (smallEtalePullback v₂).map ((higherDirectImage p₁ q).map
        ((shriekCartesianIso j i₁ u₁ j₁ hJ₁).hom.app G)) ≫
        higherDirectImageBaseChange hP₂ q ((shriek j₁).obj ((smallEtalePullback u₁).obj G)) =
      higherDirectImageBaseChange hP₂ q ((smallEtalePullback i₁).obj ((shriek j).obj G)) ≫
        (higherDirectImage p₂ q).map ((smallEtalePullback i₂).map ((shriekCartesianIso j i₁ u₁ j₁ hJ₁).hom.app G)) :=
    (higherDirectImageBaseChangeNat hP₂ q).naturality ((shriekCartesianIso j i₁ u₁ j₁ hJ₁).hom.app G)
  erw [hd, hs]
  simp only [Functor.map_comp, Category.assoc]
  rw [← Functor.map_comp_assoc (higherDirectImage p₂ q), Iso.inv_hom_id_app]
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  rw [← reassoc_of% nat]
  rfl

theorem inv_of_hom_eq {C : Type*} [Category C] {X Y Z W : C} (β : X ≅ W) (c : X ≅ Y) (b₁ : Y ≅ Z) (b₂ : Z ≅ W)
    (h : β.hom = c.hom ≫ b₁.hom ≫ b₂.hom) : β.inv = b₂.inv ≫ b₁.inv ≫ c.inv := by
  have : β = c ≪≫ b₁ ≪≫ b₂ := Iso.ext h
  subst this
  simp

abbrev augG (ℓ : ℕ) [Fact ℓ.Prime] {U W₀ : Scheme.{0}} (a : W₀ ⟶ U) [AlgebraicGeometry.Etale a] (ν : ℕ) :
    shriekGen ℓ a ν ⟶ const U (zmodAb (ℓ ^ (ν + 1))) :=
  (βe ℓ a ν).inv ≫ (shriek a).map (genTermIso W₀ (ℓ ^ (ν + 1))).hom ≫ etaleAug a (zmodAb (ℓ ^ (ν + 1)))

theorem βp_aug (ℓ : ℕ) [Fact ℓ.Prime] {U U' W₀ W₀' : Scheme.{0}} {u : U' ⟶ U} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a' : W₀' ⟶ U') [AlgebraicGeometry.Etale a'] {w : W₀' ⟶ W₀}
    (hA : IsPullback w a' a u) (ν : ℕ) :
    (βp ℓ a a' hA ν).hom ≫ (smallEtalePullback u).map (augG ℓ a ν) ≫
      (constIso u (zmodAb (ℓ ^ (ν + 1)))).hom = augG ℓ a' ν := by
  rw [← Iso.eq_inv_comp]
  have hc := etaleAug_baseChange_etale a u w a' hA (zmodAb (ℓ ^ (ν + 1)))
  have hg := genTermIso_pullback w (ℓ ^ (ν + 1)) (eIso w (ℓ ^ (ν + 1)) (termObj W₀)).hom
    (eIso_fac w (ℓ ^ (ν + 1)) _) (bcTermIso w).hom
  have hn : (smallEtalePullback u).map ((shriek a).map (genTermIso W₀ (ℓ ^ (ν + 1))).hom) ≫
      (shriekCartesianIso a u w a' hA).hom.app (const W₀ (zmodAb (ℓ ^ (ν + 1)))) =
      (shriekCartesianIso a u w a' hA).hom.app (genSheaf (termObj W₀) (ℓ ^ (ν + 1))) ≫
        (shriek a').map ((smallEtalePullback w).map (genTermIso W₀ (ℓ ^ (ν + 1))).hom) :=
    (shriekCartesianIso a u w a' hA).hom.naturality _
  rw [βp_inv_eq]
  simp only [augG, Functor.map_comp, Category.assoc]
  rw [hc, ← Category.assoc ((smallEtalePullback u).map ((shriek a).map _)), hn, Category.assoc,
    Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc (shriek a'), hg]
  simp only [Functor.map_comp, Category.assoc]

end WeilConjectures.Etale.RScrivC

open WeilConjectures.Etale.RScriv WeilConjectures.Etale.RScrivC in
open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso) in
open WeilConjectures.PoincareDuality.FundSucc (genTermIso) in
open WeilConjectures.PoincareDuality.TraceFK (etaleAug) in
open WeilConjectures.Etale.TorsionColim (zmodAb) in
open WeilConjectures WeilConjectures.Etale in

/-- Cocycle property of the base change isomorphisms of generators -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {U P Y U₂ P₂ Y₂ : Scheme.{0}} (j : U ⟶ P) (p : P ⟶ Y) [IsOpenImmersion j]
    (j₂ : U₂ ⟶ P₂) (p₂ : P₂ ⟶ Y₂) [IsOpenImmersion j₂] {i : P₂ ⟶ P} {u : U₂ ⟶ U} {v : Y₂ ⟶ Y}
    (hJ : IsPullback u j₂ j i) (hP : IsPullback i p₂ p v) (q : ℕ)
    [IsIso (higherShriekBaseChange j p j₂ p₂ hJ hP q)] {W₀ W₂ : Scheme.{0}} (a : W₀ ⟶ U)
    [AlgebraicGeometry.Etale a] (a₂ : W₂ ⟶ U₂) [AlgebraicGeometry.Etale a₂] {w : W₂ ⟶ W₀}
    (hA : IsPullback w a₂ a u) (ν : ℕ) :
    ∃ β : (smallEtalePullback v).obj ((RfShriek.higher j p q).obj (shriekGen ℓ a ν)) ≅
        (RfShriek.higher j₂ p₂ q).obj (shriekGen ℓ a₂ ν),
      ∀ {U₁ P₁ Y₁ W₁ : Scheme.{0}} (j₁ : U₁ ⟶ P₁) (p₁ : P₁ ⟶ Y₁) [IsOpenImmersion j₁]
        {i₁ : P₁ ⟶ P} {u₁ : U₁ ⟶ U} {v₁ : Y₁ ⟶ Y} (hJ₁ : IsPullback u₁ j₁ j i₁) (hP₁ : IsPullback i₁ p₁ p v₁)
        {i₂ : P₂ ⟶ P₁} {u₂ : U₂ ⟶ U₁} {v₂ : Y₂ ⟶ Y₁} (hJ₂ : IsPullback u₂ j₂ j₁ i₂)
        (hP₂ : IsPullback i₂ p₂ p₁ v₂) (_ : u₂ ≫ u₁ = u) (_ : i₂ ≫ i₁ = i) (_ : v₂ ≫ v₁ = v)
        [IsIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q)]
        [IsIso (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q)]
        (a₁ : W₁ ⟶ U₁) [AlgebraicGeometry.Etale a₁] {w₁ : W₁ ⟶ W₀} {w₂ : W₂ ⟶ W₁}
        (hA₁ : IsPullback w₁ a₁ a u₁) (hA₂ : IsPullback w₂ a₂ a₁ u₂) (_ : w₂ ≫ w₁ = w),
        ∃ (β₁ : (smallEtalePullback v₁).obj ((RfShriek.higher j p q).obj (shriekGen ℓ a ν)) ≅
              (RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ a₁ ν))
          (β₂ : (smallEtalePullback v₂).obj ((RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ a₁ ν)) ≅
              (RfShriek.higher j₂ p₂ q).obj (shriekGen ℓ a₂ ν)),

          (∃ γ₁ : shriekGen ℓ a₁ ν ≅ (smallEtalePullback u₁).obj (shriekGen ℓ a ν),
            β₁ = (asIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q)).app (shriekGen ℓ a ν) ≪≫
              (RfShriek.higher j₁ p₁ q).mapIso γ₁.symm ∧
            γ₁.hom ≫ (smallEtalePullback u₁).map ((shriekGenIso ℓ a ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a).inv ≫
                (genShriekIso a (ℓ ^ (ν + 1)) (termObj W₀)).hom ≫
                (shriek a).map (genTermIso W₀ (ℓ ^ (ν + 1))).hom ≫ etaleAug a (zmodAb (ℓ ^ (ν + 1)))) ≫
              (constIso u₁ (zmodAb (ℓ ^ (ν + 1)))).hom = ((shriekGenIso ℓ a₁ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a₁).inv ≫
                (genShriekIso a₁ (ℓ ^ (ν + 1)) (termObj W₁)).hom ≫
                (shriek a₁).map (genTermIso W₁ (ℓ ^ (ν + 1))).hom ≫ etaleAug a₁ (zmodAb (ℓ ^ (ν + 1))))) ∧
          (∃ γ₂ : shriekGen ℓ a₂ ν ≅ (smallEtalePullback u₂).obj (shriekGen ℓ a₁ ν),
            β₂ = (asIso (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q)).app (shriekGen ℓ a₁ ν) ≪≫
              (RfShriek.higher j₂ p₂ q).mapIso γ₂.symm ∧
            γ₂.hom ≫ (smallEtalePullback u₂).map ((shriekGenIso ℓ a₁ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a₁).inv ≫
                (genShriekIso a₁ (ℓ ^ (ν + 1)) (termObj W₁)).hom ≫
                (shriek a₁).map (genTermIso W₁ (ℓ ^ (ν + 1))).hom ≫ etaleAug a₁ (zmodAb (ℓ ^ (ν + 1)))) ≫
              (constIso u₂ (zmodAb (ℓ ^ (ν + 1)))).hom = ((shriekGenIso ℓ a₂ ν).hom ≫ genHomOf (ℓ ^ (ν + 1)) (termIso a₂).inv ≫
                (genShriekIso a₂ (ℓ ^ (ν + 1)) (termObj W₂)).hom ≫
                (shriek a₂).map (genTermIso W₂ (ℓ ^ (ν + 1))).hom ≫ etaleAug a₂ (zmodAb (ℓ ^ (ν + 1))))) ∧

          (∀ {V V' : Scheme.{0}} (h : V ⟶ W₀) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₁)
            [AlgebraicGeometry.Etale h'] {x : V' ⟶ V} (_ : IsPullback x h' h w₁),
            ∃ α : (RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ (h' ≫ a₁) ν) ≅
                (smallEtalePullback v₁).obj ((RfShriek.higher j p q).obj (shriekGen ℓ (h ≫ a) ν)),
              (RfShriek.higher j₁ p₁ q).map (shriekGenMap ℓ a₁ h' ν) =
                α.hom ≫ (smallEtalePullback v₁).map ((RfShriek.higher j p q).map (shriekGenMap ℓ a h ν)) ≫
                  β₁.hom) ∧
          (∀ {V V' : Scheme.{0}} (h : V ⟶ W₁) [AlgebraicGeometry.Etale h] (h' : V' ⟶ W₂)
            [AlgebraicGeometry.Etale h'] {x : V' ⟶ V} (_ : IsPullback x h' h w₂),
            ∃ α : (RfShriek.higher j₂ p₂ q).obj (shriekGen ℓ (h' ≫ a₂) ν) ≅
                (smallEtalePullback v₂).obj ((RfShriek.higher j₁ p₁ q).obj (shriekGen ℓ (h ≫ a₁) ν)),
              (RfShriek.higher j₂ p₂ q).map (shriekGenMap ℓ a₂ h' ν) =
                α.hom ≫ (smallEtalePullback v₂).map ((RfShriek.higher j₁ p₁ q).map (shriekGenMap ℓ a₁ h ν)) ≫
                  β₂.hom) ∧

          ∀ (A : Ab.{1}) (t : (RfShriek.higher j p q).obj (shriekGen ℓ a ν) ⟶ const Y A),
            β.inv ≫ (smallEtalePullback v).map t ≫ (constIso v A).hom =
              β₂.inv ≫ (smallEtalePullback v₂).map (β₁.inv ≫ (smallEtalePullback v₁).map t ≫
                (constIso v₁ A).hom) ≫ (constIso v₂ A).hom := by
  refine ⟨(asIso (higherShriekBaseChange j p j₂ p₂ hJ hP q)).app (shriekGen ℓ a ν) ≪≫
    (RfShriek.higher j₂ p₂ q).mapIso (βp ℓ a a₂ hA ν).symm, ?_⟩
  intro U₁ P₁ Y₁ W₁ j₁ p₁ _ i₁ u₁ v₁ hJ₁ hP₁ i₂ u₂ v₂ hJ₂ hP₂ hu hi hv _ _ a₁ _ w₁ w₂ hA₁ hA₂ hw
  subst hu hi hv hw
  refine ⟨(asIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q)).app (shriekGen ℓ a ν) ≪≫
      (RfShriek.higher j₁ p₁ q).mapIso (βp ℓ a a₁ hA₁ ν).symm,
    (asIso (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q)).app (shriekGen ℓ a₁ ν) ≪≫
      (RfShriek.higher j₂ p₂ q).mapIso (βp ℓ a₁ a₂ hA₂ ν).symm,
    ⟨_, rfl, βp_aug ℓ a a₁ hA₁ ν⟩, ⟨_, rfl, βp_aug ℓ a₁ a₂ hA₂ ν⟩, ?_, ?_, ?_⟩
  · intro V V' h _ h' _ x hH
    have c₁ := cr_map (RfShriek.higher j₁ p₁ q) (cr_symm (conj_pullback ℓ a a₁ h h' hA₁ hH ν))
    have c₂ := cr_symm (cr_natIso (asIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q)) (shriekGenMap ℓ a h ν))
    exact cr_trans c₁ c₂
  · intro V V' h _ h' _ x hH
    have c₁ := cr_map (RfShriek.higher j₂ p₂ q) (cr_symm (conj_pullback ℓ a₁ a₂ h h' hA₂ hH ν))
    have c₂ := cr_symm (cr_natIso (asIso (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q)) (shriekGenMap ℓ a₁ h ν))
    exact cr_trans c₁ c₂
  · intro A t
    have hβ : ((asIso (higherShriekBaseChange j p j₂ p₂ hJ hP q)).app (shriekGen ℓ a ν) ≪≫
        (RfShriek.higher j₂ p₂ q).mapIso (βp ℓ a a₂ hA ν).symm).hom =
        (smallEtalePullbackComp v₂ v₁).hom.app _ ≫
          (smallEtalePullback v₂).map ((asIso (higherShriekBaseChange j p j₁ p₁ hJ₁ hP₁ q)).app (shriekGen ℓ a ν) ≪≫
            (RfShriek.higher j₁ p₁ q).mapIso (βp ℓ a a₁ hA₁ ν).symm).hom ≫
          ((asIso (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q)).app (shriekGen ℓ a₁ ν) ≪≫
            (RfShriek.higher j₂ p₂ q).mapIso (βp ℓ a₁ a₂ hA₂ ν).symm).hom := by
      simp only [Iso.trans_hom, Iso.app_hom, asIso_hom, Functor.mapIso_hom, Iso.symm_hom]
      rw [hSBC_cocycle j p j₁ p₁ j₂ p₂ hJ₁ hP₁ hJ₂ hP₂ hJ hP q, βp_cocycle ℓ a a₁ a₂ hA₁ hA₂ hA ν]
      have nat : (smallEtalePullback v₂).map ((RfShriek.higher j₁ p₁ q).map (βp ℓ a a₁ hA₁ ν).inv) ≫
          (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q).app (shriekGen ℓ a₁ ν) =
          (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q).app ((smallEtalePullback u₁).obj (shriekGen ℓ a ν)) ≫
            (RfShriek.higher j₂ p₂ q).map ((smallEtalePullback u₂).map (βp ℓ a a₁ hA₁ ν).inv) :=
        (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q).naturality _
      have nat' : ∀ {Z} (k : (RfShriek.higher j₂ p₂ q).obj ((smallEtalePullback u₂).obj (shriekGen ℓ a₁ ν)) ⟶ Z),
          (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q).app ((smallEtalePullback u₁).obj (shriekGen ℓ a ν)) ≫
            (RfShriek.higher j₂ p₂ q).map ((smallEtalePullback u₂).map (βp ℓ a a₁ hA₁ ν).inv) ≫ k =
          (smallEtalePullback v₂).map ((RfShriek.higher j₁ p₁ q).map (βp ℓ a a₁ hA₁ ν).inv) ≫
            (higherShriekBaseChange j₁ p₁ j₂ p₂ hJ₂ hP₂ q).app (shriekGen ℓ a₁ ν) ≫ k := by
        intro Z k
        rw [← Category.assoc, ← nat, Category.assoc]
      simp only [Functor.map_comp, Category.assoc]
      rw [← Functor.map_comp_assoc (RfShriek.higher j₂ p₂ q), Iso.inv_hom_id_app]
      erw [CategoryTheory.Functor.map_id, Category.id_comp]
      rw [nat']
    rw [inv_of_hom_eq _ ((smallEtalePullbackComp v₂ v₁).app _) ((smallEtalePullback v₂).mapIso _) _ hβ]
    have n' : ∀ {Z} (k : (smallEtalePullback (v₂ ≫ v₁)).obj (const Y A) ⟶ Z),
        (smallEtalePullbackComp v₂ v₁).inv.app _ ≫ (smallEtalePullback (v₂ ≫ v₁)).map t ≫ k =
          (smallEtalePullback v₂).map ((smallEtalePullback v₁).map t) ≫
            (smallEtalePullbackComp v₂ v₁).inv.app _ ≫ k := by
      intro Z k
      rw [← Category.assoc, ← (smallEtalePullbackComp v₂ v₁).inv.naturality t, Category.assoc]
      rfl
    simp only [Iso.app_inv, Functor.mapIso_inv, Category.assoc]
    rw [n', constIso_comp_hom v₁ v₂ A]
    simp only [Functor.map_comp, Category.assoc]
end

end
