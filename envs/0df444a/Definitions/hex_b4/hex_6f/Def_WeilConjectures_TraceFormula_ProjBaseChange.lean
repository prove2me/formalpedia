-- Prove2me | Definitions.hex_b4.hex_6f.Def_WeilConjectures_TraceFormula_ProjBaseChange
-- name    : WeilConjectures_TraceFormula_ProjBaseChange
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T19:42:08.767022+00:00
-- url     : https://prove2.me/theorems/b46fef3d-1c38-5a2f-81e8-557a37fcc13d
-- title:
--   Adjunctions on complexes and base change in derived categories
-- statement:
--   - An adjunction $G\dashv F$ induces a bijection between maps $G(K)\to L$ and $K\to F(L)$ of complexes and between homotopies (`cxHomEquiv`, `cxHomotopy`, `cxHomotopySymm`), hence a bijection in the homotopy category (`hoTrans`).
--   - `res p`: the pullback functor on derived categories; `VT T`: the free sheaf on $T$ in degree 0; `cxPush`, `cxPull`: pushforward and pullback of complexes; `bcCx`: the base change map $g^*f_*I\to f'_*g'^*I$ of complexes.
--   - Single complexes and their comparison maps (`sg`, `sgMap`, `sgMapTo`, `eY`, `sY0`, `sX0`).
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_7d.hex_88.Def_WeilConjectures_TraceFormula_ProjLeray
import Definitions.hex_fe.hex_d2.Def_WeilConjectures_TraceFormula_TriangulatedHomBijectivity

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Adjunctions on complexes and base change in derived categories -/

noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace WeilConjectures.TraceFormula.Proj

set_option backward.isDefEq.respectTransparency.types false

section Adj

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
  {G : C ⥤ D} {F : D ⥤ C} [G.Additive] [F.Additive] (adj : G ⊣ F) {ι : Type*}
  {c : ComplexShape ι}

/-- The components of a map `G(K) ⟶ L` of complexes. -/
abbrev c0 {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    (u : (G.mapHomologicalComplex c).obj K ⟶ L) (i : ι) : G.obj (K.X i) ⟶ L.X i := u.f i

/-- The components of a map `K ⟶ F(L)` of complexes. -/
abbrev c1 {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    (v : K ⟶ (F.mapHomologicalComplex c).obj L) (i : ι) : K.X i ⟶ F.obj (L.X i) := v.f i

lemma c0_comm {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    (u : (G.mapHomologicalComplex c).obj K ⟶ L) (i j : ι) :
    c0 u i ≫ L.d i j = G.map (K.d i j) ≫ c0 u j := u.comm i j

lemma c1_comm {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    (v : K ⟶ (F.mapHomologicalComplex c).obj L) (i j : ι) :
    c1 v i ≫ F.map (L.d i j) = K.d i j ≫ c1 v j := v.comm i j

/-- An adjunction `G ⊣ F` induces a bijection between maps `G(K) ⟶ L` and `K ⟶ F(L)` of complexes. -/
def cxHomEquiv (K : HomologicalComplex C c) (L : HomologicalComplex D c) :
    ((G.mapHomologicalComplex c).obj K ⟶ L) ≃ (K ⟶ (F.mapHomologicalComplex c).obj L) where
  toFun u :=
    { f := fun i ↦ adj.homEquiv _ _ (c0 u i)
      comm' := fun i j _ ↦ by
        show adj.homEquiv _ _ (c0 u i) ≫ F.map (L.d i j) = K.d i j ≫ adj.homEquiv _ _ (c0 u j)
        rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_right, c0_comm] }
  invFun v :=
    { f := fun i ↦ (adj.homEquiv _ _).symm (c1 v i)
      comm' := fun i j _ ↦ by
        show (adj.homEquiv _ _).symm (c1 v i) ≫ L.d i j =
          G.map (K.d i j) ≫ (adj.homEquiv _ _).symm (c1 v j)
        rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm, c1_comm] }
  left_inv u := by
    ext i
    exact (adj.homEquiv _ _).symm_apply_apply (c0 u i)
  right_inv v := by
    ext i
    exact (adj.homEquiv _ _).apply_symm_apply (c1 v i)

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma cxHomEquiv_f {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    (u : (G.mapHomologicalComplex c).obj K ⟶ L) (i : ι) :
    (cxHomEquiv adj K L u).f i = adj.homEquiv _ _ (u.f i) := rfl

/-- The components of a homotopy between maps `G(K) ⟶ L`. -/
abbrev h0 {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {u₁ u₂ : (G.mapHomologicalComplex c).obj K ⟶ L} (H : Homotopy u₁ u₂) (i j : ι) :
    G.obj (K.X i) ⟶ L.X j := H.hom i j

/-- The components of a homotopy between maps `K ⟶ F(L)`. -/
abbrev h1 {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {v₁ v₂ : K ⟶ (F.mapHomologicalComplex c).obj L} (H : Homotopy v₁ v₂) (i j : ι) :
    K.X i ⟶ F.obj (L.X j) := H.hom i j

lemma h0_zero {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {u₁ u₂ : (G.mapHomologicalComplex c).obj K ⟶ L} (H : Homotopy u₁ u₂) {i j : ι}
    (hij : ¬c.Rel j i) : h0 H i j = 0 := H.zero i j hij

lemma h1_zero {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {v₁ v₂ : K ⟶ (F.mapHomologicalComplex c).obj L} (H : Homotopy v₁ v₂) {i j : ι}
    (hij : ¬c.Rel j i) : h1 H i j = 0 := H.zero i j hij

lemma h0_comm {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {u₁ u₂ : (G.mapHomologicalComplex c).obj K ⟶ L} (H : Homotopy u₁ u₂) (i : ι) :
    c0 u₁ i = G.map (K.d i (c.next i)) ≫ h0 H (c.next i) i +
      h0 H i (c.prev i) ≫ L.d (c.prev i) i + c0 u₂ i := H.comm i

lemma h1_comm {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {v₁ v₂ : K ⟶ (F.mapHomologicalComplex c).obj L} (H : Homotopy v₁ v₂) (i : ι) :
    c1 v₁ i = K.d i (c.next i) ≫ h1 H (c.next i) i +
      h1 H i (c.prev i) ≫ F.map (L.d (c.prev i) i) + c1 v₂ i := H.comm i

/-- A homotopy between maps `G(K) ⟶ L` gives one between their adjoint maps. -/
def cxHomotopy {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {u₁ u₂ : (G.mapHomologicalComplex c).obj K ⟶ L} (H : Homotopy u₁ u₂) :
    Homotopy (cxHomEquiv adj K L u₁) (cxHomEquiv adj K L u₂) where
  hom i j := adj.homAddEquiv (K.X i) (L.X j) (h0 H i j)
  zero i j hij := by
    show adj.homAddEquiv (K.X i) (L.X j) (h0 H i j) = 0
    rw [h0_zero H hij, map_zero]
  comm i := by
    show adj.homEquiv _ _ (c0 u₁ i) = K.d i (c.next i) ≫ adj.homAddEquiv _ _ (h0 H (c.next i) i) +
        adj.homAddEquiv _ _ (h0 H i (c.prev i)) ≫ F.map (L.d (c.prev i) i) +
          adj.homEquiv _ _ (c0 u₂ i)
    rw [← adj.homAddEquiv_apply, h0_comm H i, map_add, map_add]
    simp only [Adjunction.homAddEquiv_apply, adj.homEquiv_naturality_left,
      adj.homEquiv_naturality_right]

/-- A homotopy between maps `K ⟶ F(L)` gives one between their adjoint maps. -/
def cxHomotopySymm {K : HomologicalComplex C c} {L : HomologicalComplex D c}
    {v₁ v₂ : K ⟶ (F.mapHomologicalComplex c).obj L} (H : Homotopy v₁ v₂) :
    Homotopy ((cxHomEquiv adj K L).symm v₁) ((cxHomEquiv adj K L).symm v₂) where
  hom i j := (adj.homAddEquiv (K.X i) (L.X j)).symm (h1 H i j)
  zero i j hij := by
    show (adj.homAddEquiv (K.X i) (L.X j)).symm (h1 H i j) = 0
    rw [h1_zero H hij, map_zero]
  comm i := by
    show (adj.homEquiv _ _).symm (c1 v₁ i) =
        G.map (K.d i (c.next i)) ≫ (adj.homAddEquiv _ _).symm (h1 H (c.next i) i) +
          (adj.homAddEquiv _ _).symm (h1 H i (c.prev i)) ≫ L.d (c.prev i) i +
            (adj.homEquiv _ _).symm (c1 v₂ i)
    rw [← adj.homAddEquiv_symm_apply, h1_comm H i, map_add, map_add]
    simp only [Adjunction.homAddEquiv_symm_apply]
    rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_left_symm]

variable {K : HomologicalComplex C c} {L : HomologicalComplex D c}

lemma quotient_cxHomEquiv_eq_iff (u₁ u₂ : (G.mapHomologicalComplex c).obj K ⟶ L) :
    (HomotopyCategory.quotient C c).map (cxHomEquiv adj K L u₁) =
        (HomotopyCategory.quotient C c).map (cxHomEquiv adj K L u₂) ↔
      (HomotopyCategory.quotient D c).map u₁ = (HomotopyCategory.quotient D c).map u₂ := by
  constructor
  · intro e
    have H := cxHomotopySymm adj (HomotopyCategory.homotopyOfEq _ _ e)
    simp only [Equiv.symm_apply_apply] at H
    exact HomotopyCategory.eq_of_homotopy _ _ H
  · intro e
    exact HomotopyCategory.eq_of_homotopy _ _ (cxHomotopy adj (HomotopyCategory.homotopyOfEq _ _ e))

/-- The adjunction bijection in the homotopy category. -/
def hoTrans (a : (HomotopyCategory.quotient D c).obj ((G.mapHomologicalComplex c).obj K) ⟶
      (HomotopyCategory.quotient D c).obj L) :
    (HomotopyCategory.quotient C c).obj K ⟶
      (HomotopyCategory.quotient C c).obj ((F.mapHomologicalComplex c).obj L) :=
  (HomotopyCategory.quotient C c).map (cxHomEquiv adj K L (Quot.out a))

lemma hoTrans_map (u : (G.mapHomologicalComplex c).obj K ⟶ L) :
    hoTrans adj ((HomotopyCategory.quotient D c).map u) =
      (HomotopyCategory.quotient C c).map (cxHomEquiv adj K L u) :=
  (quotient_cxHomEquiv_eq_iff adj _ _).2 (HomotopyCategory.quotient_map_out _)

lemma hoTrans_bijective : Function.Bijective (hoTrans adj (K := K) (L := L)) := by
  refine ⟨fun a b e ↦ ?_, fun b ↦ ?_⟩
  · obtain ⟨u, rfl⟩ := (HomotopyCategory.quotient D c).map_surjective a
    obtain ⟨v, rfl⟩ := (HomotopyCategory.quotient D c).map_surjective b
    rw [hoTrans_map, hoTrans_map] at e
    exact (quotient_cxHomEquiv_eq_iff adj _ _).1 e
  · obtain ⟨v, rfl⟩ := (HomotopyCategory.quotient C c).map_surjective b
    exact ⟨_, (hoTrans_map adj _).trans (by rw [Equiv.apply_symm_apply])⟩

end Adj

section KInj

variable {C : Type*} [Category* C] [Abelian C] [HasDerivedCategory C]

/-- A map in the homotopy category, as a map in the derived category. -/
def toD {A L : CochainComplex C ℤ}
    (a : (HomotopyCategory.quotient C _).obj A ⟶ (HomotopyCategory.quotient C _).obj L) :
    DerivedCategory.Q.obj A ⟶ DerivedCategory.Q.obj L :=
  (DerivedCategory.quotientCompQhIso C).inv.app A ≫ DerivedCategory.Qh.map a ≫
    (DerivedCategory.quotientCompQhIso C).hom.app L

lemma toD_map {A L : CochainComplex C ℤ} (u : A ⟶ L) :
    toD ((HomotopyCategory.quotient C _).map u) = DerivedCategory.Q.map u := by
  rw [toD, DerivedCategory.quotientCompQhIso_hom_naturality, Iso.inv_hom_id_app_assoc]

lemma toD_bijective (A L : CochainComplex C ℤ) [L.IsKInjective] :
    Function.Bijective (toD (A := A) (L := L)) := by
  have hQ := CochainComplex.IsKInjective.Qh_map_bijective
    ((HomotopyCategory.quotient C _).obj A) L
  have e : (toD (A := A) (L := L)) = (((DerivedCategory.quotientCompQhIso C).app A).homCongr
      ((DerivedCategory.quotientCompQhIso C).app L)) ∘ DerivedCategory.Qh.map := by
    ext a; simp [toD, Iso.homCongr_apply]
  rw [e]
  exact (Equiv.bijective _).comp hQ

end KInj

section Free

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale Opposite

universe u

/-- The map of free sheaves attached to a section over a base-changed étale object. -/
abbrev pushP {Z Z' : Scheme.{u}} (p : Z' ⟶ Z) (W : SmallEtaleSite Z)
    (G : SmallEtaleAbelianSheaf Z') :=
  homFreePush (smallEtaleSiteTopology Z') (smallEtaleSiteTopology Z) (smallEtaleBaseChange p) W G

lemma homEquiv_pullbackFreeIso_hom {Z Z' : Scheme.{u}} (p : Z' ⟶ Z) (W : SmallEtaleSite Z)
    {G : SmallEtaleAbelianSheaf Z'}
    (β : freeSheaf (smallEtaleSiteTopology Z') ((smallEtaleBaseChange p).obj W) ⟶ G) :
    (smallEtalePullbackPushforwardAdjunction p).homEquiv _ _ ((pullbackFreeIso p W).hom ≫ β) =
      pushP p W G β :=
  homEquiv_leftAdjFreeIso_hom _ _ _ _ W β

lemma homFreeSheafEquiv_pushP {Z Z' : Scheme.{u}} (p : Z' ⟶ Z) (W : SmallEtaleSite Z)
    {G : SmallEtaleAbelianSheaf Z'}
    (β : freeSheaf (smallEtaleSiteTopology Z') ((smallEtaleBaseChange p).obj W) ⟶ G) :
    homFreeSheafEquiv (smallEtaleSiteTopology Z) W ((smallEtalePushforward p).obj G)
        (pushP p W G β) =
      homFreeSheafEquiv (smallEtaleSiteTopology Z') ((smallEtaleBaseChange p).obj W) G β :=
  homFreeSheafEquiv_homFreePush _ _ _ W β

lemma homFreeSheafEquiv_pullbackFreeIso_inv {Z Z' : Scheme.{u}} (p : Z' ⟶ Z)
    (W : SmallEtaleSite Z) {G : SmallEtaleAbelianSheaf Z}
    (x : freeSheaf (smallEtaleSiteTopology Z) W ⟶ G) :
    homFreeSheafEquiv (smallEtaleSiteTopology Z') ((smallEtaleBaseChange p).obj W)
        ((smallEtalePullback p).obj G)
        ((pullbackFreeIso p W).inv ≫ (smallEtalePullback p).map x) =
      ((smallEtalePullbackPushforwardAdjunction p).unit.app G).hom.app (op W)
        (homFreeSheafEquiv _ W G x) := by
  have e : pushP p W _ ((pullbackFreeIso p W).inv ≫ (smallEtalePullback p).map x) =
      x ≫ (smallEtalePullbackPushforwardAdjunction p).unit.app G := by
    rw [← homEquiv_pullbackFreeIso_hom, Iso.hom_inv_id_assoc, Adjunction.homEquiv_unit]
    exact ((smallEtalePullbackPushforwardAdjunction p).unit.naturality x).symm
  rw [← homFreeSheafEquiv_pushP, e, homFreeSheafEquiv_comp]

variable {X Y X' Y' : Scheme.{u}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

theorem bc_key {G : SmallEtaleAbelianSheaf Y} (T : SmallEtaleSite X)
    (x : freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj T) ⟶ G) :
    (smallEtalePullbackPushforwardAdjunction f').homEquiv _ _
        ((pullbackFreeIso f' ((smallEtaleBaseChange g).obj T)).hom ≫ bcFree h T ≫
          (smallEtalePullback g').map x) =
      (pullbackFreeIso g T).inv ≫ (smallEtalePullback g).map
        ((smallEtalePullbackPushforwardAdjunction f).homEquiv _ _
          ((pullbackFreeIso f T).hom ≫ x)) ≫ (bcMap h).app G := by
  apply (homFreeSheafEquiv _ ((smallEtaleBaseChange g).obj T) _).injective
  rw [homEquiv_pullbackFreeIso_hom, homFreeSheafEquiv_pushP, bcFree, Category.assoc,
    homFreeSheafEquiv_naturality]
  erw [homFreeSheafEquiv_pullbackFreeIso_inv]
  rw [← Category.assoc, homFreeSheafEquiv_comp, homFreeSheafEquiv_pullbackFreeIso_inv,
    homEquiv_pullbackFreeIso_hom, homFreeSheafEquiv_pushP]
  exact bcMap_transpose_apply h G T _

end Free

section Single

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D] (F : C ⥤ D)
  [F.Additive]

/-- The complex with `A` in degree 0. -/
abbrev sg (A : C) : CochainComplex C ℤ := (HomologicalComplex.single C (ComplexShape.up ℤ) 0).obj A

/-- A map `A ⟶ F(B)` as a map of complexes concentrated in degree 0. -/
def sgMap {A : D} {B : C} (e : A ⟶ F.obj B) :
    sg A ⟶ (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sg B) :=
  (HomologicalComplex.single D (ComplexShape.up ℤ) 0).map e ≫
    (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).inv.app B

/-- A map `F(B) ⟶ A` as a map of complexes concentrated in degree 0. -/
def sgMapTo {A : D} {B : C} (e : F.obj B ⟶ A) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (sg B) ⟶ sg A :=
  (HomologicalComplex.singleMapHomologicalComplex F (ComplexShape.up ℤ) 0).hom.app B ≫
    (HomologicalComplex.single D (ComplexShape.up ℤ) 0).map e

/-- `sgMap` of an isomorphism is an isomorphism. Registered as an instance. -/
instance instIsIsoCochainComplexIntSgMap {A : D} {B : C} (e : A ⟶ F.obj B) [IsIso e] : IsIso (sgMap F e) := by
  unfold sgMap; infer_instance

/-- `sgMapTo` of an isomorphism is an isomorphism. Registered as an instance. -/
instance instIsIsoHomologicalComplexIntUpSgMapTo {A : D} {B : C} (e : F.obj B ⟶ A) [IsIso e] : IsIso (sgMapTo F e) := by
  unfold sgMapTo; infer_instance

set_option backward.isDefEq.respectTransparency false in
lemma sgMap_f {A : D} {B : C} (e : A ⟶ F.obj B) :
    (sgMap F e).f 0 = (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).hom ≫ e ≫
      F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).inv := by
  simp only [sgMap, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_inv_app_self, Category.assoc,
    Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
lemma sgMapTo_f {A : D} {B : C} (e : F.obj B ⟶ A) :
    (sgMapTo F e).f 0 = F.map (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 B).hom ≫
      e ≫ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 A).inv := by
  simp only [sgMapTo, HomologicalComplex.comp_f, HomologicalComplex.single_map_f_self,
    HomologicalComplex.singleMapHomologicalComplex_hom_app_self, Category.assoc,
    Iso.inv_hom_id_assoc]

end Single

lemma bijective_conj {𝒞 : Type*} [Category* 𝒞] {A A' B B' : 𝒞} (e₁ : A' ⟶ A) [IsIso e₁]
    (e₂ : B ⟶ B') [IsIso e₂] : Function.Bijective (fun b : A ⟶ B ↦ e₁ ≫ b ≫ e₂) :=
  ⟨fun a b hab ↦ by simpa using congrArg (fun t ↦ inv e₁ ≫ t ≫ inv e₂) hab,
    fun c ↦ ⟨inv e₁ ≫ c ≫ inv e₂, by simp⟩⟩

lemma bijective_precomp {𝒞 : Type*} [Category* 𝒞] {A A' B : 𝒞} (e : A' ⟶ A) [IsIso e] :
    Function.Bijective (fun b : A ⟶ B ↦ e ≫ b) := by
  simpa using bijective_conj e (𝟙 B)

section Restrict

open AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale DerivedCategory

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The pullback functor on derived categories of abelian étale sheaves. -/
abbrev res {Z Z' : Scheme.{0}} (p : Z' ⟶ Z) :
    DerivedCategory (SmallEtaleAbelianSheaf Z) ⥤ DerivedCategory (SmallEtaleAbelianSheaf Z') :=
  (smallEtalePullback p).mapDerivedCategory

/-- The free sheaf on `T`, placed in degree 0, in the derived category. -/
abbrev VT {Z : Scheme.{0}} (T : SmallEtaleSite Z) : DerivedCategory (SmallEtaleAbelianSheaf Z) :=
  Q.obj (sg (freeSheaf (smallEtaleSiteTopology Z) T))

/-- Pushforward of complexes of abelian étale sheaves. -/
abbrev cxPush {Z Z' : Scheme.{0}} (p : Z' ⟶ Z) :=
  (smallEtalePushforward p).mapHomologicalComplex (ComplexShape.up ℤ)

/-- Pullback of complexes of abelian étale sheaves. -/
abbrev cxPull {Z Z' : Scheme.{0}} (p : Z' ⟶ Z) :=
  (smallEtalePullback p).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The quotient functor to the homotopy category of complexes of abelian étale sheaves. -/
abbrev qt (Z : Scheme.{0}) := HomotopyCategory.quotient (SmallEtaleAbelianSheaf Z) (ComplexShape.up ℤ)

lemma res_map_Q {Z Z' : Scheme.{0}} (p : Z' ⟶ Z)
    {K L : CochainComplex (SmallEtaleAbelianSheaf Z) ℤ} (u : K ⟶ L) :
    (res p).map (Q.map u) = (smallEtalePullback p).mapDerivedCategoryFactors.hom.app K ≫
      Q.map ((cxPull p).map u) ≫ (smallEtalePullback p).mapDerivedCategoryFactors.inv.app L := by
  rw [← Functor.mapDerivedCategoryFactors_hom_naturality_assoc, Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

lemma mapHo_qt {Z Z' : Scheme.{0}} (p : Z' ⟶ Z)
    {K L : CochainComplex (SmallEtaleAbelianSheaf Z) ℤ} (u : K ⟶ L) :
    ((smallEtalePullback p).mapHomotopyCategory (ComplexShape.up ℤ)).map ((qt Z).map u) =
      (qt Z').map ((cxPull p).map u) := rfl

variable {X Y X' Y' : Scheme.{0}} {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y}
  (h : IsPullback g' f' f g)

set_option backward.isDefEq.respectTransparency false in

/-- The base change map `g^* f_* I ⟶ f'_* g'^* I` of complexes. -/
def bcCx (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ) :
    (cxPull g).obj ((cxPush f).obj I) ⟶ (cxPush f').obj ((cxPull g').obj I) where
  f i := (bcMap h).app (I.X i)
  comm' i j _ := ((bcMap h).naturality (I.d i j)).symm

set_option backward.isDefEq.respectTransparency false in
@[simp]
lemma bcCx_f (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ) (i : ℤ) :
    (bcCx h I).f i = (bcMap h).app (I.X i) := rfl

variable (T : SmallEtaleSite X) (I : CochainComplex (SmallEtaleAbelianSheaf Y) ℤ)
  (J : CochainComplex (SmallEtaleAbelianSheaf Y') ℤ) (ρ : (cxPull g').obj I ⟶ J)

/-- Pullback of the free sheaf on `T` is the free sheaf on its base change, in degree 0. -/
abbrev eY : (cxPull f).obj (sg (freeSheaf (smallEtaleSiteTopology X) T)) ⟶
    sg (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj T)) :=
  sgMapTo (smallEtalePullback f) (pullbackFreeIso f T).hom

/-- The same identification on the other side of the square. -/
abbrev eY' : (cxPull f').obj (sg (freeSheaf (smallEtaleSiteTopology X')
      ((smallEtaleBaseChange g).obj T))) ⟶
    sg (freeSheaf (smallEtaleSiteTopology Y')
      ((smallEtaleBaseChange f').obj ((smallEtaleBaseChange g).obj T))) :=
  sgMapTo (smallEtalePullback f') (pullbackFreeIso f' ((smallEtaleBaseChange g).obj T)).hom

/-- The comparison of free sheaves on iterated base changes, in degree 0. -/
abbrev sY0 : sg (freeSheaf (smallEtaleSiteTopology Y')
      ((smallEtaleBaseChange f').obj ((smallEtaleBaseChange g).obj T))) ⟶
    (cxPull g').obj (sg (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj T))) :=
  sgMap (smallEtalePullback g') (bcFree h T)

/-- Pullback of the free sheaf on `T` along `g`, in degree 0. -/
abbrev sX0 : sg (freeSheaf (smallEtaleSiteTopology X') ((smallEtaleBaseChange g).obj T)) ⟶
    (cxPull g).obj (sg (freeSheaf (smallEtaleSiteTopology X) T)) :=
  sgMap (smallEtalePullback g) (pullbackFreeIso g T).inv

set_option backward.isDefEq.respectTransparency false in

theorem leray_square_cx
    (u : sg (freeSheaf (smallEtaleSiteTopology Y) ((smallEtaleBaseChange f).obj T)) ⟶ I) :
    cxHomEquiv (smallEtalePullbackPushforwardAdjunction f') _ _
        (eY' T ≫ sY0 h T ≫ (cxPull g').map u ≫ ρ) =
      sX0 T ≫ (cxPull g).map (cxHomEquiv (smallEtalePullbackPushforwardAdjunction f) _ _
        (eY T ≫ u)) ≫ bcCx h I ≫ (cxPush f').map ρ := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, cxHomEquiv_f, sgMap_f, sgMapTo_f,
    Functor.mapHomologicalComplex_map_f, bcCx_f, Category.assoc, Iso.inv_hom_id_assoc,
    Adjunction.homEquiv_naturality_left, Functor.map_comp, Iso.map_inv_hom_id_assoc]
  rw [← Functor.map_comp_assoc]
  simp only [← Category.assoc]
  rw [Adjunction.homEquiv_naturality_right]
  simp only [Category.assoc]
  rw [bc_key h T]
  simp only [Category.assoc]

theorem isIso_bcFree (hT : IsTerminal T) : IsIso (bcFree h T) := by
  have h₁ : IsTerminal ((smallEtaleBaseChange f').obj ((smallEtaleBaseChange g).obj T)) :=
    IsTerminal.isTerminalObj _ _ (IsTerminal.isTerminalObj _ _ hT)
  have h₂ : IsTerminal ((smallEtaleBaseChange g').obj ((smallEtaleBaseChange f).obj T)) :=
    IsTerminal.isTerminalObj _ _ (IsTerminal.isTerminalObj _ _ hT)
  have : IsIso ((bcTau h).app T) := isIso_of_isTerminal h₁ h₂ _
  unfold bcFree
  infer_instance

end Restrict

end WeilConjectures.TraceFormula.Proj


