-- Prove2me | Definitions.hex_99.hex_cc.Def_WeilConjectures_Etale_CechInjectiveAcyclic
-- name    : WeilConjectures_Etale_CechInjectiveAcyclic
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:39.190635+00:00
-- url     : https://prove2.me/theorems/99ccf541-b9e9-53ed-8789-c49db3863362
-- title:
--   Injective sheaves are Čech acyclic, through the simplicial presheaf of tuples of points of a covering
-- statement:
--   Let $\mathcal U=(V_i\to U)$ be a family in a site with finite wide pullbacks.
--   - A *point* of $\mathcal U$ over $W$ is a pair $(i,\varphi:W\to V_i)$ (`Pt`); `Tup m W` is the set of $(m+1)$-tuples of points over a common map $W\to U$. These form a simplicial presheaf of sets (`tupSimplicial`); applying the free abelian group gives a simplicial presheaf of abelian groups and its alternating face complex (`freeSimplicial`, `freeComplex`).
--   - Prepending a chosen point (`Tup.cons`, `contr`) is a contraction: every cycle of $\mathbb Z[\mathrm{Tup}_\bullet(W)]$ in positive degree is a boundary when $W\to U$ factors through $\mathcal U$.
--   - A tuple is a map to the corresponding nerve (`Tup.lift`; universal tuple `univ`), and Čech cochains of a presheaf $F$ are morphisms from the free complex to $F$ (`cochainHom`), compatibly with differentials.
--   - Hence an injective sheaf is Čech acyclic for every covering family (`cechAcyclic_of_injective`), and every Cartan data has Čech-acyclic injective embeddings (`hasCechAcyclicEmbedding`).
-- source:
--   Auxiliary statement of this formalization (standard sheaf cohomology (Čech methods), no specific source). Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_88.hex_4e.Def_WeilConjectures_Etale_Cartan
import Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
import Definitions.hex_74.hex_0d.Def_WeilConjectures_Etale_FreeSheaf

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Injective sheaves are Čech acyclic, through the simplicial presheaf of tuples of points of a covering -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

universe u

variable {C : Type (u + 1)} [Category.{u} C] [HasFiniteWidePullbacks C] {U : C}
  (𝒰 : Family.{u + 1} U)

/-- A point of the family over `W`: an index `i` and a map `W ⟶ V i`. -/
abbrev Pt (W : C) : Type (u + 1) := Σ i : 𝒰.ι, (W ⟶ 𝒰.V i)

/-- The `(m+1)`-tuples of points of the family over a common map `W ⟶ U`. -/
def Tup (m : ℕ) (W : C) : Type (u + 1) :=
  {p : (W ⟶ U) × (Fin (m + 1) → Pt 𝒰 W) // ∀ k, (p.2 k).2 ≫ 𝒰.π (p.2 k).1 = p.1}

variable {𝒰}

/-- Pulling a tuple back along `W' ⟶ W`. -/
def Tup.map {m : ℕ} {W W' : C} (g : W' ⟶ W) (x : Tup 𝒰 m W) : Tup 𝒰 m W' :=
  ⟨(g ≫ x.1.1, fun k ↦ ⟨(x.1.2 k).1, g ≫ (x.1.2 k).2⟩), fun k ↦ by
    rw [Category.assoc, x.2 k]⟩

/-- Reindexing a tuple along a map of finite ordinals. -/
def Tup.reindex {m m' : ℕ} {W : C} (f : Fin (m' + 1) → Fin (m + 1)) (x : Tup 𝒰 m W) :
    Tup 𝒰 m' W :=
  ⟨(x.1.1, x.1.2 ∘ f), fun k ↦ x.2 (f k)⟩

@[simp] lemma Tup.map_id {m : ℕ} {W : C} (x : Tup 𝒰 m W) : Tup.map (𝟙 W) x = x := by
  apply Subtype.ext; simp [Tup.map]

lemma Tup.map_comp {m : ℕ} {W W' W'' : C} (g : W' ⟶ W) (g' : W'' ⟶ W') (x : Tup 𝒰 m W) :
    Tup.map (g' ≫ g) x = Tup.map g' (Tup.map g x) := by
  apply Subtype.ext; simp [Tup.map]

lemma Tup.reindex_map {m m' : ℕ} {W W' : C} (f : Fin (m' + 1) → Fin (m + 1)) (g : W' ⟶ W)
    (x : Tup 𝒰 m W) : Tup.reindex f (Tup.map g x) = Tup.map g (Tup.reindex f x) := rfl

variable (𝒰)

/-- The presheaf of `(m+1)`-tuples of points. -/
def tupFunctor (m : ℕ) : Cᵒᵖ ⥤ Type (u + 1) where
  obj W := Tup 𝒰 m W.unop
  map g := ↾ Tup.map g.unop
  map_id W := by ext x; exact Tup.map_id x
  map_comp f g := by ext x; exact Tup.map_comp _ _ x

/-- The simplicial presheaf of tuples of points. -/
def tupSimplicial : SimplicialObject (Cᵒᵖ ⥤ Type (u + 1)) where
  obj m := tupFunctor 𝒰 m.unop.len
  map f :=
    { app W := ↾ Tup.reindex f.unop.toOrderHom
      naturality _ _ _ := rfl }
  map_id m := by ext W x; rfl
  map_comp f g := by ext W x; rfl

/-- The free abelian simplicial presheaf on tuples of points. -/
abbrev freeSimplicial : SimplicialObject (Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) :=
  tupSimplicial 𝒰 ⋙ (Functor.whiskeringRight _ _ _).obj AddCommGrpCat.free

/-- The alternating face complex of `freeSimplicial`. -/
abbrev freeComplex : ChainComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) ℕ :=
  (AlgebraicTopology.alternatingFaceMapComplex _).obj (freeSimplicial 𝒰)

lemma freeComplex_d_eq (m : ℕ) : (freeComplex 𝒰).d (m + 1) m =
    AlgebraicTopology.AlternatingFaceMapComplex.objD (freeSimplicial 𝒰) m := by
  show ChainComplex.of.d (fun n ↦ (freeSimplicial 𝒰).obj (op (SimplexCategory.mk n)))
    (AlgebraicTopology.AlternatingFaceMapComplex.objD (freeSimplicial 𝒰)) (m + 1) m = _
  exact ChainComplex.of_d (V := Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) _ _ m

lemma freeComplex_d_app_of (m : ℕ) (W : C) (x : Tup 𝒰 (m + 1) W) :
    ((freeComplex 𝒰).d (m + 1) m).app (op W) (FreeAbelianGroup.of x) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • FreeAbelianGroup.of (Tup.reindex (Fin.succAbove i) x) := by
  rw [freeComplex_d_eq, AlgebraicTopology.AlternatingFaceMapComplex.objD, NatTrans.app_sum]
  erw [AddCommGrpCat.sum_apply']
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [NatTrans.app_zsmul]
  show (-1 : ℤ) ^ (i : ℕ) • (((freeSimplicial 𝒰).δ i).app (op W)) (FreeAbelianGroup.of x) = _
  congr 1

section Contraction

variable {𝒰} {W : C}

/-- A chosen point over `w : W ⟶ U`, when one exists. -/
def pick (w : W ⟶ U) (h : ∃ p : Pt 𝒰 W, p.2 ≫ 𝒰.π p.1 = w) : Pt 𝒰 W := h.choose

omit [HasFiniteWidePullbacks C] in
lemma pick_spec (w : W ⟶ U) (h : ∃ p : Pt 𝒰 W, p.2 ≫ 𝒰.π p.1 = w) :
    (pick w h).2 ≫ 𝒰.π (pick w h).1 = w := h.choose_spec

/-- Prepending the chosen point to a tuple. -/
def Tup.cons {m : ℕ} (x : Tup 𝒰 m W) : Tup 𝒰 (m + 1) W :=
  ⟨(x.1.1, Fin.cons (pick x.1.1 ⟨x.1.2 0, x.2 0⟩) x.1.2), fun k ↦ by
    induction k using Fin.cases with
    | zero => exact pick_spec _ _
    | succ k => exact x.2 k⟩

lemma Tup.reindex_zero_cons {m : ℕ} (x : Tup 𝒰 m W) :
    Tup.reindex (Fin.succAbove 0) (Tup.cons x) = x := rfl

lemma Tup.reindex_succ_cons {m : ℕ} (x : Tup 𝒰 (m + 1) W) (i : Fin (m + 2)) :
    Tup.reindex (Fin.succAbove i.succ) (Tup.cons x) = Tup.cons (Tup.reindex (Fin.succAbove i) x) := by
  apply Subtype.ext
  refine Prod.ext rfl (funext fun k ↦ ?_)
  induction k using Fin.cases with
  | zero => simp [Tup.reindex, Tup.cons]
  | succ k => simp [Tup.reindex, Tup.cons, Fin.removeNth]

/-- The contracting homotopy given by `Tup.cons`. -/
def contr (m : ℕ) : FreeAbelianGroup (Tup 𝒰 m W) →+ FreeAbelianGroup (Tup 𝒰 (m + 1) W) :=
  FreeAbelianGroup.lift (fun x ↦ FreeAbelianGroup.of (Tup.cons x))

variable (𝒰) in

/-- The differential of the free complex at `W`. -/
abbrev dW (m : ℕ) (W : C) : FreeAbelianGroup (Tup 𝒰 (m + 1) W) →+ FreeAbelianGroup (Tup 𝒰 m W) :=
  ((freeComplex 𝒰).d (m + 1) m).app (op W) |>.hom

lemma dW_of (m : ℕ) (x : Tup 𝒰 (m + 1) W) :
    dW 𝒰 m W (FreeAbelianGroup.of x) =
      ∑ i : Fin (m + 2), (-1 : ℤ) ^ (i : ℕ) • FreeAbelianGroup.of (Tup.reindex (Fin.succAbove i) x) :=
  freeComplex_d_app_of 𝒰 m W x

lemma dW_contr_add (m : ℕ) (y : FreeAbelianGroup (Tup 𝒰 (m + 1) W)) :
    dW 𝒰 (m + 1) W (contr (m + 1) y) + contr m (dW 𝒰 m W y) = y := by
  have key : (dW 𝒰 (m + 1) W).comp (contr (m + 1)) + (contr m).comp (dW 𝒰 m W) =
      AddMonoidHom.id _ := by
    refine FreeAbelianGroup.lift_ext _ _ fun x ↦ ?_
    simp only [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, AddMonoidHom.id_apply, contr,
      FreeAbelianGroup.lift_apply_of, dW_of, map_sum, map_zsmul]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, one_smul, Tup.reindex_zero_cons, Fin.val_succ, pow_succ,
      mul_neg_one, neg_smul, Tup.reindex_succ_cons]
    rw [Finset.sum_neg_distrib]
    abel
  exact congr($key y)

lemma exists_dW_eq (m : ℕ) (y : FreeAbelianGroup (Tup 𝒰 (m + 1) W)) (hy : dW 𝒰 m W y = 0) :
    ∃ z, dW 𝒰 (m + 1) W z = y :=
  ⟨contr (m + 1) y, by have := dW_contr_add m y; rwa [hy, map_zero, add_zero] at this⟩

end Contraction

section Cochains

variable {𝒰} {W : C}

/-- The indices of a tuple. -/
abbrev Tup.idx {m : ℕ} (x : Tup 𝒰 m W) : Fin (m + 1) → 𝒰.ι := fun k ↦ (x.1.2 k).1

/-- A tuple as a map to the corresponding Čech nerve. -/
def Tup.lift {m : ℕ} (x : Tup 𝒰 m W) : W ⟶ nerve 𝒰 x.idx :=
  WidePullback.lift x.1.1 (fun k ↦ (x.1.2 k).2) x.2

lemma Tup.lift_map {m : ℕ} {W' : C} (g : W' ⟶ W) (x : Tup 𝒰 m W) :
    (Tup.map g x).lift = g ≫ x.lift := by
  apply WidePullback.hom_ext
  · intro k
    erw [Category.assoc, WidePullback.lift_π, WidePullback.lift_π]
    rfl
  · erw [Category.assoc, WidePullback.lift_base, WidePullback.lift_base]
    rfl

lemma Tup.lift_reindex {m m' : ℕ} (f : Fin (m' + 1) → Fin (m + 1)) (x : Tup 𝒰 m W) :
    (Tup.reindex f x).lift = x.lift ≫ nerveMap 𝒰 x.idx f := by
  apply WidePullback.hom_ext
  · intro k
    erw [WidePullback.lift_π, Category.assoc, nerveMap_proj, WidePullback.lift_π]
    rfl
  · erw [WidePullback.lift_base, Category.assoc, nerveMap_base, WidePullback.lift_base]
    rfl

variable (𝒰) in

/-- The universal tuple over a Čech nerve. -/
def univ {m : ℕ} (σ : Fin (m + 1) → 𝒰.ι) : Tup 𝒰 m (nerve 𝒰 σ) :=
  ⟨(base 𝒰 σ, fun k ↦ ⟨σ k, proj 𝒰 σ k⟩), fun k ↦ WidePullback.π_arrow _ _⟩

lemma univ_lift {m : ℕ} (σ : Fin (m + 1) → 𝒰.ι) : (univ 𝒰 σ).lift = 𝟙 _ := by
  apply WidePullback.hom_ext
  · intro k
    erw [WidePullback.lift_π, Category.id_comp]
    rfl
  · erw [WidePullback.lift_base, Category.id_comp]
    rfl

lemma map_univ {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) :
    Tup.map (nerveMap 𝒰 σ τ) (univ 𝒰 (σ ∘ τ)) = Tup.reindex τ (univ 𝒰 σ) := by
  apply Subtype.ext
  refine Prod.ext ?_ (funext fun k ↦ ?_)
  · exact nerveMap_base 𝒰 σ τ
  · exact Sigma.ext rfl (heq_of_eq (nerveMap_proj 𝒰 σ τ k))

variable (𝒰) in

/-- A Čech cochain of `F` as a morphism from the free complex to `F`. -/
def cochainHom (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {m : ℕ} (c : Cochain 𝒰 F m) :
    (freeSimplicial 𝒰).obj (op (SimplexCategory.mk m)) ⟶ F where
  app W := AddCommGrpCat.ofHom (FreeAbelianGroup.lift fun x : Tup 𝒰 m W.unop ↦
    F.map x.lift.op (c x.idx))
  naturality W W' g := by
    apply AddCommGrpCat.hom_ext
    refine FreeAbelianGroup.lift_ext _ _ fun (x : Tup 𝒰 m W.unop) ↦ ?_
    show (FreeAbelianGroup.lift fun x : Tup 𝒰 m W'.unop ↦ F.map x.lift.op (c x.idx))
        ((Tup.map g.unop : Tup 𝒰 m W.unop → Tup 𝒰 m W'.unop) <$> FreeAbelianGroup.of x) =
      F.map g ((FreeAbelianGroup.lift fun x : Tup 𝒰 m W.unop ↦ F.map x.lift.op (c x.idx))
        (FreeAbelianGroup.of x))
    rw [FreeAbelianGroup.map_of, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of,
      Tup.lift_map]
    erw [op_comp, F.map_comp, ConcreteCategory.comp_apply]

lemma cochainHom_app_of (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {m : ℕ} (c : Cochain 𝒰 F m)
    (x : Tup 𝒰 m W) :
    (cochainHom 𝒰 F c).app (op W) (FreeAbelianGroup.of x) = F.map x.lift.op (c x.idx) :=
  FreeAbelianGroup.lift_apply_of _ _

lemma cochainHom_app_hom (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {m : ℕ} (c : Cochain 𝒰 F m) :
    ((cochainHom 𝒰 F c).app (op W)).hom =
      (FreeAbelianGroup.lift fun x : Tup 𝒰 m W ↦ F.map x.lift.op (c x.idx) :
        FreeAbelianGroup (Tup 𝒰 m W) →+ ToType (F.obj (op W))) := rfl

lemma cochainHom_zero (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) (m : ℕ) :
    cochainHom 𝒰 F (0 : Cochain 𝒰 F m) = 0 := by
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.hom_ext
  change (FreeAbelianGroup.lift fun x : Tup 𝒰 m W.unop ↦ F.map x.lift.op ((0 : Cochain 𝒰 F m) x.idx)) = 0
  refine FreeAbelianGroup.lift_ext _ _ fun x ↦ ?_
  rw [FreeAbelianGroup.lift_apply_of]
  simp

lemma d_comp_cochainHom (F : Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}) {m : ℕ} (c : Cochain 𝒰 F m) :
    (freeComplex 𝒰).d (m + 1) m ≫ cochainHom 𝒰 F c = cochainHom 𝒰 F (dC 𝒰 F m c) := by
  apply NatTrans.ext
  funext W
  apply AddCommGrpCat.hom_ext
  change (FreeAbelianGroup.lift fun x : Tup 𝒰 m W.unop ↦ F.map x.lift.op (c x.idx)).comp
      (dW 𝒰 m W.unop) =
    (FreeAbelianGroup.lift fun x : Tup 𝒰 (m + 1) W.unop ↦ F.map x.lift.op ((dC 𝒰 F m c) x.idx))
  refine FreeAbelianGroup.lift_ext _ _ fun x ↦ ?_
  rw [AddMonoidHom.comp_apply, dW_of, FreeAbelianGroup.lift_apply_of, dC_apply, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, map_zsmul, FreeAbelianGroup.lift_apply_of, Tup.lift_reindex]
  erw [op_comp, F.map_comp, ConcreteCategory.comp_apply]

end Cochains

section Injective

variable {J : GrothendieckTopology C} [HasSheafify J AddCommGrpCat.{u + 1}]

lemma exact_of_pointwise (S : ShortComplex (Cᵒᵖ ⥤ AddCommGrpCat.{u + 1}))
    (h : ∀ X, (S.map ((evaluation _ _).obj X)).Exact) : S.Exact := by
  rw [ShortComplex.exact_iff_isZero_homology, Functor.isZero_iff]
  intro X
  exact ((ShortComplex.exact_iff_isZero_homology _).mp (h X)).of_iso
    (S.mapHomologyIso ((evaluation _ _).obj X)).symm

theorem cechAcyclic_of_injective (I : Sheaf J AddCommGrpCat.{u + 1}) [Injective I] :
    CechAcyclic 𝒰 I.obj := by
  intro n c hc
  let adj := sheafificationAdjunction J AddCommGrpCat.{u + 1}
  let S₀ := (freeComplex 𝒰).sc' (n + 1 + 1) (n + 1) n
  have hS₀ : S₀.Exact := exact_of_pointwise _ fun W ↦
    (ShortComplex.ab_exact_iff _).mpr fun y hy ↦ exists_dW_eq (W := W.unop) n y hy
  have hS : (S₀.map (presheafToSheaf J AddCommGrpCat.{u + 1})).Exact :=
    hS₀.map (presheafToSheaf J AddCommGrpCat.{u + 1})
  let c₁ := (adj.homEquiv _ I).symm (cochainHom 𝒰 I.obj c)
  have hd := d_comp_cochainHom (𝒰 := 𝒰) I.obj c
  have hf : (S₀.map (presheafToSheaf J AddCommGrpCat.{u + 1})).f ≫ c₁ = 0 := by
    change (presheafToSheaf J _).map ((freeComplex 𝒰).d (n + 1 + 1) (n + 1)) ≫
      (adj.homEquiv _ I).symm (cochainHom 𝒰 I.obj c) = 0
    rw [← Adjunction.homEquiv_naturality_left_symm, hd, hc, cochainHom_zero,
      Adjunction.homEquiv_counit, Functor.map_zero, zero_comp]
  let b₁ := hS.descToInjective c₁ hf
  have hb₁ : (S₀.map (presheafToSheaf J AddCommGrpCat.{u + 1})).g ≫ b₁ = c₁ :=
    hS.comp_descToInjective c₁ hf
  let b₁' : (presheafToSheaf J AddCommGrpCat.{u + 1}).obj
      ((freeSimplicial 𝒰).obj (op (SimplexCategory.mk n))) ⟶ I := b₁
  let b₀ : (freeSimplicial 𝒰).obj (op (SimplexCategory.mk n)) ⟶ I.obj := adj.homEquiv _ _ b₁'
  have hKb : (freeComplex 𝒰).d (n + 1) n ≫ b₀ = cochainHom 𝒰 I.obj c := by
    erw [← Adjunction.homEquiv_naturality_left]
    erw [hb₁]
    exact Equiv.apply_symm_apply _ _
  refine ⟨fun σ ↦ b₀.app (op (nerve 𝒰 σ)) (FreeAbelianGroup.of (univ 𝒰 σ)),
    funext fun σ ↦ ?_⟩
  rw [dC_apply]
  have key : ∀ i : Fin (n + 2), I.obj.map (nerveMap 𝒰 σ (Fin.succAbove i)).op
      (b₀.app (op (nerve 𝒰 (σ ∘ Fin.succAbove i)))
        (FreeAbelianGroup.of (univ 𝒰 (σ ∘ Fin.succAbove i)))) =
      b₀.app (op (nerve 𝒰 σ))
        (FreeAbelianGroup.of (Tup.reindex (Fin.succAbove i) (univ 𝒰 σ))) := by
    intro i
    refine (NatTrans.naturality_apply b₀ (nerveMap 𝒰 σ (Fin.succAbove i)).op
      (FreeAbelianGroup.of (univ 𝒰 (σ ∘ Fin.succAbove i)))).symm.trans ?_
    congr 1
    rw [← map_univ]
    exact FreeAbelianGroup.map_of _ _
  simp only [key]
  let β : FreeAbelianGroup (Tup 𝒰 n (nerve 𝒰 σ)) →+ ToType (I.obj.obj (op (nerve 𝒰 σ))) :=
    (b₀.app (op (nerve 𝒰 σ))).hom
  change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    β (FreeAbelianGroup.of (Tup.reindex (Fin.succAbove i) (univ 𝒰 σ))) = c σ
  simp only [← map_zsmul, ← map_sum]
  rw [← dW_of]
  have h3 : β (dW 𝒰 n (nerve 𝒰 σ) (FreeAbelianGroup.of (univ 𝒰 σ))) =
      (cochainHom 𝒰 I.obj c).app (op (nerve 𝒰 σ)) (FreeAbelianGroup.of (univ 𝒰 σ)) :=
    congr_arg (fun φ ↦ (φ.app (op (nerve 𝒰 σ))).hom (FreeAbelianGroup.of (univ 𝒰 σ))) hKb
  rw [h3, cochainHom_app_of, univ_lift]
  change I.obj.map (𝟙 (op (nerve 𝒰 σ))) (c σ) = c σ
  rw [CategoryTheory.Functor.map_id]
  rfl

variable [HasExt.{u + 1} (Sheaf J AddCommGrpCat.{u + 1})]
  [EnoughInjectives (Sheaf J AddCommGrpCat.{u + 1})]

theorem hasCechAcyclicEmbedding (D : CartanData J) : HasCechAcyclicEmbedding D :=
  fun F ↦ ⟨Injective.under F, Injective.ι F, inferInstance, inferInstance,
    fun _ _ 𝒰 _ ↦ cechAcyclic_of_injective 𝒰 _⟩

end Injective

end WeilConjectures.Etale.Cech


