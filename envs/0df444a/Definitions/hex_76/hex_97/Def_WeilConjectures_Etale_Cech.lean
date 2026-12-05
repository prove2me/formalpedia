-- Prove2me | Definitions.hex_76.hex_97.Def_WeilConjectures_Etale_Cech
-- name    : WeilConjectures_Etale_Cech
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-26T07:16:18.91695+00:00
-- url     : https://prove2.me/theorems/7697d18a-19c8-4324-a083-004353d1e90c
-- title:
--   Čech complex of a family of morphisms
-- statement:
--   Let $C$ be a category with finite wide pullbacks, $U$ an object, $\mathcal U=(\pi_i\colon V_i\to U)_{i\in I}$ a family of morphisms indexed by a type in the universe of the values, and $F$ a presheaf of abelian groups on $C$.
--
--   - For $\sigma\colon\{0,\dots,n\}\to I$, the **nerve** is the wide pullback $V_{\sigma(0)}\times_U\cdots\times_UV_{\sigma(n)}$, with its projections; a map $\tau\colon\{0,\dots,m\}\to\{0,\dots,n\}$ induces $N(\sigma)\to N(\sigma\circ\tau)$.
--   - The **Čech cochains** of degree $n$ are $C^n(\mathcal U,F)=\prod_\sigma F(N(\sigma))$. They form a cosimplicial abelian group, and the **Čech complex** is its alternating coface complex.
--   - The differential is given by the explicit formula $(dc)_\sigma=\sum_{i=0}^{n+1}(-1)^i\,c_{\sigma\circ\delta_i}|_{N(\sigma)}$, and $d\circ d=0$.
--   - $F$ is **Čech-acyclic** for $\mathcal U$ if every cocycle of degree $n+1$ ($n\ge0$) is a coboundary. This is stated on elements; it is a definition, not a theorem.
--   - A morphism of presheaves induces a map of cochains commuting with the differentials.
--
--   No topology is involved: $F$ is a presheaf and $\mathcal U$ any family.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Definition 18.1 (tag 03OL), p. 18, and Lemma 18.5 (tag 03OP), p. 19. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Čech complex of a family of morphisms -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace WeilConjectures.Etale.Cech

universe w v u

variable {C : Type u} [Category.{v} C] [HasFiniteWidePullbacks C]

/-- A family of morphisms with a common target `U`, indexed by a type in universe `w`. -/
structure Family (U : C) where

  ι : Type w

  V : ι → C

  π : ∀ i, V i ⟶ U

variable {U : C} (𝒰 : Family.{w} U)

/-- The morphisms `V (σ k) ⟶ U` attached to a multi-index `σ`. -/
abbrev arr {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : ∀ k : Fin (n + 1), 𝒰.V (σ k) ⟶ U :=
  fun k ↦ 𝒰.π (σ k)

/-- The wide pullback `V (σ 0) ×_U ⋯ ×_U V (σ n)` of the family along a multi-index. -/
abbrev nerve {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : C :=
  widePullback U (fun k ↦ 𝒰.V (σ k)) (arr 𝒰 σ)

/-- The `k`-th projection of the nerve. -/
abbrev proj {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (k : Fin (n + 1)) : nerve 𝒰 σ ⟶ 𝒰.V (σ k) :=
  WidePullback.π (arr 𝒰 σ) k

/-- The projection of the nerve to `U`. -/
abbrev base {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : nerve 𝒰 σ ⟶ U :=
  WidePullback.base (arr 𝒰 σ)

/-- The morphism of nerves `N(σ) ⟶ N(σ ∘ τ)` induced by a map of index sets `τ`. -/
def nerveMap {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) :
    nerve 𝒰 σ ⟶ nerve 𝒰 (σ ∘ τ) :=
  WidePullback.lift (base 𝒰 σ) (fun k ↦ proj 𝒰 σ (τ k)) (fun k ↦ WidePullback.π_arrow _ _)

@[reassoc (attr := simp)]
lemma nerveMap_proj {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1))
    (k : Fin (m + 1)) :
    nerveMap 𝒰 σ τ ≫ proj 𝒰 (σ ∘ τ) k = proj 𝒰 σ (τ k) :=
  WidePullback.lift_π _ _ _ _ k

@[reassoc (attr := simp)]
lemma nerveMap_base {m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1)) :
    nerveMap 𝒰 σ τ ≫ base 𝒰 (σ ∘ τ) = base 𝒰 σ :=
  WidePullback.lift_base _ _ _ _

lemma nerveMap_id {n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) : nerveMap 𝒰 σ id = 𝟙 _ := by
  apply WidePullback.hom_ext
  · intro k
    exact (nerveMap_proj 𝒰 σ id k).trans (Category.id_comp _).symm
  · exact (nerveMap_base 𝒰 σ id).trans (Category.id_comp _).symm

lemma nerveMap_comp {l m n : ℕ} (σ : Fin (n + 1) → 𝒰.ι) (τ : Fin (m + 1) → Fin (n + 1))
    (τ' : Fin (l + 1) → Fin (m + 1)) :
    nerveMap 𝒰 σ τ ≫ nerveMap 𝒰 (σ ∘ τ) τ' = nerveMap 𝒰 σ (τ ∘ τ') := by
  apply WidePullback.hom_ext
  · intro k
    have h1 := nerveMap_proj 𝒰 σ (τ ∘ τ') k
    have h2 := nerveMap_proj 𝒰 (σ ∘ τ) τ' k
    have h3 := nerveMap_proj 𝒰 σ τ (τ' k)
    rw [Category.assoc]
    erw [h2, h3, h1]
    rfl
  · have h1 := nerveMap_base 𝒰 σ (τ ∘ τ')
    have h2 := nerveMap_base 𝒰 (σ ∘ τ) τ'
    have h3 := nerveMap_base 𝒰 σ τ
    rw [Category.assoc]
    erw [h2, h3, h1]

variable (F : Cᵒᵖ ⥤ AddCommGrpCat.{w})

/-- Čech cochains of degree `n`: families of sections of the presheaf over the nerves of all multi-indices of length `n + 1`. -/
abbrev Cochain (n : ℕ) : Type w := ∀ σ : Fin (n + 1) → 𝒰.ι, ToType (F.obj (op (nerve 𝒰 σ)))

/-- The map of cochains attached to a map `τ : Fin (m + 1) → Fin (n + 1)`. -/
def cochainMap {m n : ℕ} (τ : Fin (m + 1) → Fin (n + 1)) : Cochain 𝒰 F m →+ Cochain 𝒰 F n where
  toFun c σ := F.map (nerveMap 𝒰 σ τ).op (c (σ ∘ τ))
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

lemma cochainMap_apply {m n : ℕ} (τ : Fin (m + 1) → Fin (n + 1)) (c : Cochain 𝒰 F m)
    (σ : Fin (n + 1) → 𝒰.ι) :
    cochainMap 𝒰 F τ c σ = F.map (nerveMap 𝒰 σ τ).op (c (σ ∘ τ)) := rfl

/-- The cosimplicial abelian group of Čech cochains. -/
def cosimplicial : CosimplicialObject AddCommGrpCat.{w} where
  obj n := AddCommGrpCat.of (Cochain 𝒰 F n.len)
  map f := AddCommGrpCat.ofHom (cochainMap 𝒰 F f.toOrderHom)
  map_id n := by
    ext c σ
    simp only [AddCommGrpCat.hom_ofHom, cochainMap_apply, AddCommGrpCat.hom_id,
      AddMonoidHom.id_apply]
    change F.map (nerveMap 𝒰 σ id).op (c σ) = c σ
    rw [nerveMap_id]
    simp
  map_comp f g := by
    ext c σ
    simp only [AddCommGrpCat.hom_ofHom, cochainMap_apply, AddCommGrpCat.hom_comp,
      AddMonoidHom.comp_apply]
    change F.map (nerveMap 𝒰 σ (g.toOrderHom ∘ f.toOrderHom)).op _ =
      F.map (nerveMap 𝒰 σ g.toOrderHom).op (F.map (nerveMap 𝒰 (σ ∘ g.toOrderHom) f.toOrderHom).op _)
    rw [← nerveMap_comp, op_comp, F.map_comp]
    rfl

/-- The Čech complex: the alternating coface complex of the cosimplicial group of cochains. -/
abbrev complex : CochainComplex AddCommGrpCat.{w} ℕ :=
  (AlgebraicTopology.alternatingCofaceMapComplex AddCommGrpCat.{w}).obj (cosimplicial 𝒰 F)

omit [HasFiniteWidePullbacks C] in
lemma _root_.AddCommGrpCat.sum_apply' {M N : AddCommGrpCat.{w}} {ι' : Type*} (s : Finset ι')
    (f : ι' → (M ⟶ N)) (x : ToType M) : (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
    rfl

lemma complex_d_eq (n : ℕ) : (complex 𝒰 F).d n (n + 1) =
    AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial 𝒰 F) n := by
  show CochainComplex.of.d (fun n ↦ (cosimplicial 𝒰 F).obj (SimplexCategory.mk n))
    (AlgebraicTopology.AlternatingCofaceMapComplex.objD (cosimplicial 𝒰 F)) n (n + 1) = _
  exact CochainComplex.of_d (V := AddCommGrpCat.{w}) _ _ n

lemma complex_d_apply (n : ℕ) (c : Cochain 𝒰 F n) (σ : Fin (n + 2) → 𝒰.ι) :
    ((complex 𝒰 F).d n (n + 1)) c σ =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
        F.map (nerveMap 𝒰 σ (Fin.succAbove i)).op (c (σ ∘ Fin.succAbove i)) := by
  rw [complex_d_eq, AlgebraicTopology.AlternatingCofaceMapComplex.objD]
  erw [AddCommGrpCat.sum_apply']
  change (∑ i : Fin (n + 2), ((((-1 : ℤ) ^ (i : ℕ) • (cosimplicial 𝒰 F).δ i) c :
    Cochain 𝒰 F (n + 1)))) σ = _
  erw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rfl

/-- The Čech differential in degree `n`, by the explicit alternating sum. -/
def dC (n : ℕ) : Cochain 𝒰 F n →+ Cochain 𝒰 F (n + 1) where
  toFun c σ := ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
    F.map (nerveMap 𝒰 σ (Fin.succAbove i)).op (c (σ ∘ Fin.succAbove i))
  map_zero' := by ext; simp
  map_add' a b := by ext; simp [Finset.sum_add_distrib, smul_add]

lemma dC_apply (n : ℕ) (c : Cochain 𝒰 F n) (σ : Fin (n + 2) → 𝒰.ι) :
    dC 𝒰 F n c σ = ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) •
      F.map (nerveMap 𝒰 σ (Fin.succAbove i)).op (c (σ ∘ Fin.succAbove i)) := rfl

lemma dC_eq (n : ℕ) (c : Cochain 𝒰 F n) : dC 𝒰 F n c = (complex 𝒰 F).d n (n + 1) c := by
  funext σ
  rw [complex_d_apply, dC_apply]

lemma dC_dC (n : ℕ) (c : Cochain 𝒰 F n) : dC 𝒰 F (n + 1) (dC 𝒰 F n c) = 0 := by
  rw [dC_eq, dC_eq]
  change ((complex 𝒰 F).d n (n + 1) ≫ (complex 𝒰 F).d (n + 1) (n + 2)) c = 0
  rw [HomologicalComplex.d_comp_d]
  rfl

/-- Čech acyclicity in positive degrees, stated on elements: every cocycle of degree `n + 1` is a coboundary. -/
def CechAcyclic : Prop :=
  ∀ n : ℕ, ∀ c : Cochain 𝒰 F (n + 1), dC 𝒰 F (n + 1) c = 0 → ∃ b : Cochain 𝒰 F n, dC 𝒰 F n b = c

variable {F} in

/-- The map of Čech cochains induced by a morphism of presheaves. -/
def mapCochain {G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : F ⟶ G) (n : ℕ) :
    Cochain 𝒰 F n →+ Cochain 𝒰 G n where
  toFun c σ := φ.app _ (c σ)
  map_zero' := by ext; simp
  map_add' a b := by ext; simp

variable {F} in
lemma mapCochain_apply {G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : F ⟶ G) {n : ℕ} (c : Cochain 𝒰 F n)
    (σ : Fin (n + 1) → 𝒰.ι) : mapCochain 𝒰 φ n c σ = φ.app _ (c σ) := rfl

variable {F} in

lemma dC_mapCochain {G : Cᵒᵖ ⥤ AddCommGrpCat.{w}} (φ : F ⟶ G) (n : ℕ) (c : Cochain 𝒰 F n) :
    dC 𝒰 G n (mapCochain 𝒰 φ n c) = mapCochain 𝒰 φ (n + 1) (dC 𝒰 F n c) := by
  funext σ
  rw [dC_apply, mapCochain_apply, dC_apply, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_zsmul, mapCochain_apply, ← ConcreteCategory.comp_apply, ← φ.naturality,
    ConcreteCategory.comp_apply]

end WeilConjectures.Etale.Cech


