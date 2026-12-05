-- Prove2me | Definitions.hex_3f.hex_94.Def_WeilConjectures_Etale_TorsionPresentationDiagram
-- name    : WeilConjectures_Etale_TorsionPresentationDiagram
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-02T07:53:17.729082+00:00
-- url     : https://prove2.me/theorems/3f94149e-ebe0-598e-a765-8cb18a83d3db
-- title:
--   The presentation diagram of a torsion étale sheaf
-- statement:
--   Let $F$ be an abelian sheaf on $X_{ét}$.
--   - Finite biproducts of constructible torsion sheaves are constructible torsion.
--   - `Gen F`: a generating datum $(V,N,s)$ with $V$ affine étale, $N>0$ and $s\in F(V)$, $Ns=0$; `Gen.sheaf` $=j_{V!}\mathbb Z/N$.
--   - `C F A` $=\bigoplus_{a\in A}j_{V_a!}\mathbb Z/N_a$ for a finite set $A$ of generators, `genTot A` its map to $F$, `incl` the inclusions; $C$ is killed by $\prod N_a$.
--   - `Rel F`: a relation, a torsion section over an affine $V$ of some $C(F,A)$ mapping to $0$ in $F$; `Rel.sheaf` $=j_{V!}\mathbb Z/N$.
--   - `Idx F`: pairs (finite set of generators, finite set of relations), partially ordered by inclusion, directed and nonempty (instances); `relSet k` the relations of $k$ supported on its generators, `Rsum k` their sum, `relMap`, `ρ k` the relation map to $C$.
--   - `Dobj k` $=\operatorname{coker}\rho_k$, `Dmap`, `diagram F`: the directed diagram of these cokernels; `coconeι`, `cocone F`: its cocone over $F$.
-- source:
--   Stacks Project, chapter Étale Cohomology (chapter PDF compiled 2026-07-14), Lemma 73.2 (tag 03SA): on a quasi-compact quasi-separated scheme a torsion abelian sheaf is a filtered colimit of constructible abelian sheaves, p. 122. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_92.hex_de.Def_WeilConjectures_Etale_ColimitLocalCriterion
import Definitions.hex_2a.hex_ae.Def_WeilConjectures_Etale_HenselianGlobalSections

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # The presentation diagram of a torsion étale sheaf -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite

namespace WeilConjectures.Etale.TorsionColim

universe u

set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance hasFiniteBiproducts_sheaf' (X : Scheme.{u}) :
    HasFiniteBiproducts (SmallEtaleAbelianSheaf X) :=
  Abelian.hasFiniteBiproducts

variable {X : Scheme.{u}}

theorem isConstructibleTorsion_biproduct {ι : Type*} [Finite ι] (f : ι → SmallEtaleAbelianSheaf X)
    [HasBiproduct f] (h : ∀ i, IsConstructibleTorsion (f i)) : IsConstructibleTorsion (⨁ f) :=
  ObjectProperty.prop_of_isLimit_fan
    (P := fun F : SmallEtaleAbelianSheaf X ↦ IsConstructibleTorsion F) (biproduct.isLimit f) h

variable (F : SmallEtaleAbelianSheaf X)

/-- A torsion section of `F` over an affine étale object, as a generator. -/
structure Gen where

  V : X.Etale
  affine : IsAffine V.left

  N : ℕ
  pos : 0 < N

  s : ToType (F.obj.obj (op V))
  hs : N • s = 0

variable {F}

/-- The sheaf `j_! ℤ/N` attached to a generator. -/
abbrev Gen.sheaf (a : Gen F) : SmallEtaleAbelianSheaf X := genSheaf a.V a.N

variable (F) in

/-- The finite direct sum of the sheaves attached to a finite set of generators. -/
abbrev C (A : Finset (Gen F)) : SmallEtaleAbelianSheaf X :=
  ⨁ fun a : A ↦ a.1.sheaf

/-- The map from the sum of generator sheaves to `F`. -/
def genTot (A : Finset (Gen F)) : C F A ⟶ F :=
  biproduct.desc fun a ↦ gen a.1.s a.1.hs

/-- The inclusion of sums of generator sheaves for an inclusion of finite sets. -/
def incl {A A' : Finset (Gen F)} (h : A ⊆ A') : C F A ⟶ C F A' :=
  biproduct.desc fun a ↦ biproduct.ι (fun b : A' ↦ b.1.sheaf) ⟨a.1, h a.2⟩

@[reassoc (attr := simp)]
lemma ι_incl {A A' : Finset (Gen F)} (h : A ⊆ A') (a : A) :
    biproduct.ι (fun b : A ↦ b.1.sheaf) a ≫ incl h =
      biproduct.ι (fun b : A' ↦ b.1.sheaf) ⟨a.1, h a.2⟩ :=
  biproduct.ι_desc _ _

@[reassoc (attr := simp)]
lemma ι_genTot {A : Finset (Gen F)} (a : A) :
    biproduct.ι (fun b : A ↦ b.1.sheaf) a ≫ genTot A = gen a.1.s a.1.hs :=
  biproduct.ι_desc _ _

@[reassoc (attr := simp)]
lemma incl_incl {A A' A'' : Finset (Gen F)} (h : A ⊆ A') (h' : A' ⊆ A'') :
    incl h ≫ incl h' = incl (h.trans h') := by
  refine biproduct.hom_ext' _ _ fun a ↦ ?_
  simp

@[reassoc (attr := simp)]
lemma incl_genTot {A A' : Finset (Gen F)} (h : A ⊆ A') : incl h ≫ genTot A' = genTot A := by
  refine biproduct.hom_ext' _ _ fun a ↦ ?_
  simp

lemma nsmul_id_C (A : Finset (Gen F)) : (∏ a ∈ A, a.N) • 𝟙 (C F A) = 0 := by
  refine biproduct.hom_ext' _ _ fun a ↦ ?_
  rw [Preadditive.comp_nsmul, Category.comp_id, comp_zero]
  obtain ⟨m, hm⟩ := Finset.dvd_prod_of_mem (fun b : Gen F ↦ b.N) a.2
  rw [hm, mul_nsmul, ← Category.id_comp (biproduct.ι _ a), ← Preadditive.nsmul_comp,
    nsmul_id_genSheaf, zero_comp, nsmul_zero]

lemma prod_pos (A : Finset (Gen F)) : 0 < ∏ a ∈ A, a.N :=
  Finset.prod_pos fun a _ ↦ a.pos

variable (F) in

/-- A torsion relation among finitely many generators over an affine étale object. -/
structure Rel where

  V : X.Etale
  affine : IsAffine V.left

  A : Finset (Gen F)

  N : ℕ
  pos : 0 < N

  t : ToType ((C F A).obj.obj (op V))
  ht : N • t = 0
  hzero : (genTot A).hom.app (op V) t = 0

/-- The sheaf `j_! ℤ/N` attached to a relation. -/
abbrev Rel.sheaf (b : Rel F) : SmallEtaleAbelianSheaf X := genSheaf b.V b.N

variable (F) in

/-- Finite sets of generators and relations, the index of the presentation diagram. -/
structure Idx where

  gens : Finset (Gen F)

  rels : Finset (Rel F)

/-- Indices are ordered by inclusion of both sets. Registered as an instance. -/
instance instPartialOrderIdx : PartialOrder (Idx F) :=
  PartialOrder.lift (fun k ↦ (k.gens, k.rels)) fun k k' h ↦ by
    cases k; cases k'; cases h; rfl

lemma Idx.le_iff {k k' : Idx F} : k ≤ k' ↔ k.gens ⊆ k'.gens ∧ k.rels ⊆ k'.rels := Iff.rfl

/-- The index of the presentation diagram is directed. Registered as an instance. -/
instance instIsDirectedIdxLe : IsDirected (Idx F) (· ≤ ·) := by
  classical
  exact ⟨fun a b ↦ ⟨⟨a.gens ∪ b.gens, a.rels ∪ b.rels⟩,
    ⟨Finset.subset_union_left, Finset.subset_union_left⟩,
    ⟨Finset.subset_union_right, Finset.subset_union_right⟩⟩⟩

/-- The index of the presentation diagram is nonempty. Registered as an instance. -/
instance instNonemptyIdx : Nonempty (Idx F) := ⟨⟨∅, ∅⟩⟩

open Classical in

/-- The relations of an index supported on its generators. -/
def relSet (k : Idx F) : Finset (Rel F) := k.rels.filter fun b ↦ b.A ⊆ k.gens

lemma mem_relSet {k : Idx F} {b : Rel F} : b ∈ relSet k ↔ b ∈ k.rels ∧ b.A ⊆ k.gens := by
  classical
  simp [relSet]

lemma relSet_mono {k k' : Idx F} (h : k ≤ k') {b : Rel F} (hb : b ∈ relSet k) :
    b ∈ relSet k' := by
  rw [mem_relSet] at hb ⊢
  rw [Idx.le_iff] at h
  exact ⟨h.2 hb.1, hb.2.trans h.1⟩

/-- The direct sum of the relation sheaves of an index. -/
abbrev Rsum (k : Idx F) : SmallEtaleAbelianSheaf X := ⨁ fun b : relSet k ↦ b.1.sheaf

/-- The map from a relation sheaf to the sum of generator sheaves. -/
def relMap {A : Finset (Gen F)} (b : Rel F) (h : b.A ⊆ A) : b.sheaf ⟶ C F A :=
  gen b.t b.ht ≫ incl h

/-- The relation map of an index. -/
def ρ (k : Idx F) : Rsum k ⟶ C F k.gens :=
  biproduct.desc fun b ↦ relMap b.1 (mem_relSet.1 b.2).2

@[reassoc (attr := simp)]
lemma ι_ρ (k : Idx F) (b : relSet k) :
    biproduct.ι (fun b : relSet k ↦ b.1.sheaf) b ≫ ρ k = relMap b.1 (mem_relSet.1 b.2).2 :=
  biproduct.ι_desc _ _

@[reassoc (attr := simp)]
lemma relMap_incl {A A' : Finset (Gen F)} (b : Rel F) (h : b.A ⊆ A) (h' : A ⊆ A') :
    relMap b h ≫ incl h' = relMap b (h.trans h') := by
  simp [relMap]

@[reassoc (attr := simp)]
lemma relMap_genTot {A : Finset (Gen F)} (b : Rel F) (h : b.A ⊆ A) :
    relMap b h ≫ genTot A = 0 := by
  rw [relMap, Category.assoc, incl_genTot, gen_comp]
  convert gen_zero (G := F) (V := b.V) (N := b.N)
  exact b.hzero

@[reassoc (attr := simp)]
lemma ρ_genTot (k : Idx F) : ρ k ≫ genTot k.gens = 0 := by
  refine biproduct.hom_ext' _ _ fun b ↦ ?_
  simp

@[reassoc (attr := simp)]
lemma relMap_π {k : Idx F} (b : Rel F) (hb : b ∈ relSet k) (h : b.A ⊆ k.gens) :
    relMap b h ≫ cokernel.π (ρ k) = 0 := by
  have := biproduct.ι (fun b : relSet k ↦ b.1.sheaf) ⟨b, hb⟩ ≫= cokernel.condition (ρ k)
  rwa [ι_ρ_assoc, comp_zero] at this

/-- The cokernel of the relation map of an index. -/
abbrev Dobj (k : Idx F) : SmallEtaleAbelianSheaf X := cokernel (ρ k)

/-- Transition maps between cokernels of relation maps. -/
def Dmap {k k' : Idx F} (h : k ≤ k') : Dobj k ⟶ Dobj k' :=
  cokernel.desc _ (incl (Idx.le_iff.1 h).1 ≫ cokernel.π (ρ k')) (by
    refine biproduct.hom_ext' _ _ fun b ↦ ?_
    rw [ι_ρ_assoc, relMap_incl_assoc, comp_zero]
    exact relMap_π b.1 (relSet_mono h b.2) _)

@[reassoc (attr := simp)]
lemma π_Dmap {k k' : Idx F} (h : k ≤ k') :
    cokernel.π (ρ k) ≫ Dmap h = incl (Idx.le_iff.1 h).1 ≫ cokernel.π (ρ k') :=
  cokernel.π_desc _ _ _

lemma incl_refl (A : Finset (Gen F)) : incl (subset_refl A) = 𝟙 (C F A) := by
  refine biproduct.hom_ext' _ _ fun a ↦ ?_
  simp

lemma Dmap_id (k : Idx F) : Dmap (le_refl k) = 𝟙 _ := by
  refine coequalizer.hom_ext ?_
  rw [π_Dmap, incl_refl, Category.id_comp, Category.comp_id]

lemma Dmap_comp {k k' k'' : Idx F} (h : k ≤ k') (h' : k' ≤ k'') :
    Dmap (h.trans h') = Dmap h ≫ Dmap h' := by
  refine coequalizer.hom_ext ?_
  rw [π_Dmap, π_Dmap_assoc, π_Dmap, incl_incl_assoc]

variable (F) in

/-- The directed presentation diagram of `F`. -/
def diagram : Idx F ⥤ SmallEtaleAbelianSheaf X where
  obj := Dobj
  map g := Dmap (leOfHom g)
  map_id k := Dmap_id k
  map_comp f g := Dmap_comp (leOfHom f) (leOfHom g)

/-- The map from a stage of the presentation diagram to `F`. -/
def coconeι (k : Idx F) : Dobj k ⟶ F := cokernel.desc _ (genTot k.gens) (ρ_genTot k)

@[reassoc (attr := simp)]
lemma π_coconeι (k : Idx F) : cokernel.π (ρ k) ≫ coconeι k = genTot k.gens :=
  cokernel.π_desc _ _ _

lemma Dmap_coconeι {k k' : Idx F} (h : k ≤ k') : Dmap h ≫ coconeι k' = coconeι k := by
  refine coequalizer.hom_ext ?_
  rw [π_Dmap_assoc, π_coconeι, π_coconeι, incl_genTot]

variable (F) in

/-- The cocone of the presentation diagram over `F`. -/
def cocone : Cocone (diagram F) where
  pt := F
  ι :=
    { app k := coconeι k
      naturality _ _ g := (Dmap_coconeι (leOfHom g)).trans (Category.comp_id _).symm }

lemma comp_app_apply {A B E : SmallEtaleAbelianSheaf X} (f : A ⟶ B) (g : B ⟶ E) (U : X.Etaleᵒᵖ)
    (x : ToType (A.obj.obj U)) : (f ≫ g).hom.app U x = g.hom.app U (f.hom.app U x) := rfl

lemma id_app_apply {A : SmallEtaleAbelianSheaf X} (U : X.Etaleᵒᵖ) (x : ToType (A.obj.obj U)) :
    (𝟙 A : A ⟶ A).hom.app U x = x := rfl

lemma nsmul_C_apply (A : Finset (Gen F)) (U : X.Etaleᵒᵖ) (t : ToType ((C F A).obj.obj U)) :
    (∏ a ∈ A, a.N) • t = 0 := by
  have h := nsmul_hom_apply (𝟙 (C F A)) (∏ a ∈ A, a.N) U t
  rw [nsmul_id_C, zero_hom_apply, id_app_apply] at h
  exact h.symm

lemma mem_of_affine_of_mem {U : X.Etale} {R : Sieve U} (hR : R ∈ Scheme.smallEtaleTopology X U)
    (S : Sieve U) (h : ∀ (W : X.Etale) (a : W ⟶ U), IsAffine W.left → R a → S a) :
    S ∈ Scheme.smallEtaleTopology X U := by
  refine GrothendieckTopology.transitive _ hR _ fun V f hf ↦ mem_of_affine _ fun W b hW ↦ ?_
  rw [← Sieve.pullback_comp, Sieve.pullback_eq_top_of_mem _ (h W _ hW (R.downward_closed hf b))]
  exact GrothendieckTopology.top_mem _ _

variable [IsLocallyNoetherian X]

end WeilConjectures.Etale.TorsionColim


