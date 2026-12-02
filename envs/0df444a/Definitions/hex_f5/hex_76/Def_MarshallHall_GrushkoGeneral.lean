-- Prove2me | Definitions.hex_f5.hex_76.Def_MarshallHall_GrushkoGeneral
-- name    : MarshallHall_GrushkoGeneral
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-12-02T07:56:15.193574+00:00
-- url     : https://prove2.me/theorems/f5768094-fc75-5313-9080-d71287a2b517
-- title:
--   Grushko General
-- statement:
--   Definitions and structural lemmas for Grushko General, from Arthur Freitas Ramos, David Barros Hulak, and Ruy J. G. B. de Queiroz (Arthur742Ramos/GrushkoNeumannTheorem; substantive MarshallHall snapshot from Arthur742Ramos/MarshallHallTheorem; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Grushko–Neumann rank additivity theorem for free products of finitely generated groups development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/GrushkoNeumannTheorem/blob/ef1f70db49792bb9bdb0c40eeec48168fca53393/MarshallHall/GrushkoGeneral.lean

import Definitions.hex_6c.hex_71.Def_MarshallHall_Grushko
import Mathlib.GroupTheory.Coprod.Basic
import Mathlib.GroupTheory.CoprodI
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.Rank
import Mathlib.Tactic
import Theorems.hex_1c.hex_68.Thm_MarshallHall_abelianizedValue_inv
import Theorems.hex_90.hex_3f.Thm_MarshallHall_abelianizedValue_mul
import Theorems.hex_43.hex_aa.Thm_MarshallHall_abelianizedValue_of
import Theorems.hex_81.hex_ff.Thm_MarshallHall_abelianizedValue_one
import Theorems.hex_16.hex_24.Thm_MarshallHall_binaryFreeProductEquiv_inl
attribute [local simp] MarshallHall.abelianizedValue_inv
attribute [local simp] MarshallHall.abelianizedValue_mul
attribute [local simp] MarshallHall.abelianizedValue_of
attribute [local simp] MarshallHall.abelianizedValue_one
attribute [local simp] MarshallHall.binaryFreeProductEquiv_inl


set_option autoImplicit true
open Function Set
open Monoid.Coprod
noncomputable section
namespace MarshallHall
variable {G H : Type*} [Group G] [Group H]
namespace GeneralGrushko
instance coprod_fg [Group.FG G] [Group.FG H] : Group.FG (G ∗ H) := by
  rcases Group.fg_iff.mp (show Group.FG G from inferInstance) with ⟨S, hS, hSf⟩
  rcases Group.fg_iff.mp (show Group.FG H from inferInstance) with ⟨T, hT, hTf⟩
  refine Group.fg_iff.mpr ⟨inl '' S ∪ inr '' T, ?_, hSf.image _ |>.union (hTf.image _)⟩
  have hleftSub : Subgroup.closure ((inl : G →* G ∗ H) '' S) =
      MonoidHom.range (inl : G →* G ∗ H) := by
    rw [← MonoidHom.map_closure, hS, MonoidHom.range_eq_map]
  have hrightSub : Subgroup.closure ((inr : H →* G ∗ H) '' T) =
      MonoidHom.range (inr : H →* G ∗ H) := by
    rw [← MonoidHom.map_closure, hT, MonoidHom.range_eq_map]
  have hrangeleft : Subgroup.closure (Set.range (inl : G →* G ∗ H)) =
      MonoidHom.range (inl : G →* G ∗ H) := by
    rw [← MonoidHom.coe_range, Subgroup.closure_eq]
  have hrangeright : Subgroup.closure (Set.range (inr : H →* G ∗ H)) =
      MonoidHom.range (inr : H →* G ∗ H) := by
    rw [← MonoidHom.coe_range, Subgroup.closure_eq]
  rw [← closure_range_inl_union_inr]
  rw [Subgroup.closure_union, Subgroup.closure_union,
    hleftSub, hrightSub, hrangeleft, hrangeright]
def separatedMap : Sum G H → G ∗ H := fun x => match x with
  | Sum.inl g => inl g
  | Sum.inr h => inr h
def leftIndex {n : ℕ} (s : Fin n → Sum G H) :=
  {i : Fin n // ∃ g : G, s i = Sum.inl g}
def rightIndex {n : ℕ} (s : Fin n → Sum G H) :=
  {i : Fin n // ¬ ∃ g : G, s i = Sum.inl g}
def leftValue {n : ℕ} (s : Fin n → Sum G H) (i : leftIndex s) : G :=
  match s i.1 with
  | Sum.inl g => g
  | Sum.inr _ => 1
def rightValue {n : ℕ} (s : Fin n → Sum G H) (i : rightIndex s) : H :=
  match s i.1 with
  | Sum.inl _ => 1
  | Sum.inr h => h
noncomputable instance leftIndexFinite {n : ℕ} (s : Fin n → Sum G H) :
    Finite (leftIndex s) :=
  Finite.of_injective (β := Fin n) (fun i : leftIndex s => i.1) Subtype.coe_injective
noncomputable instance rightIndexFinite {n : ℕ} (s : Fin n → Sum G H) :
    Finite (rightIndex s) :=
  Finite.of_injective (β := Fin n) (fun i : rightIndex s => i.1) Subtype.coe_injective
noncomputable instance leftIndexFintype {n : ℕ} (s : Fin n → Sum G H) :
    Fintype (leftIndex s) := Fintype.ofFinite _
noncomputable instance rightIndexFintype {n : ℕ} (s : Fin n → Sum G H) :
    Fintype (rightIndex s) := Fintype.ofFinite _
noncomputable def leftGenerators {n : ℕ} (s : Fin n → Sum G H) : Finset G := by
  classical
  exact Finset.univ.image (leftValue s)
noncomputable def rightGenerators {n : ℕ} (s : Fin n → Sum G H) : Finset H := by
  classical
  exact Finset.univ.image (rightValue s)
inductive NielsenStep {A : Type*} [Group A] {n : ℕ}
    (x y : Fin n → A) : Prop
  | perm (e : Fin n ≃ Fin n) (h : y = x ∘ e) : NielsenStep x y
  | invert (i : Fin n) (h : y = Function.update x i (x i)⁻¹) :
      NielsenStep x y
  | mulRight (i j : Fin n) (hij : i ≠ j)
      (h : y = Function.update x i (x i * x j)) : NielsenStep x y
def NielsenEquivalent {A : Type*} [Group A] {n : ℕ}
    (x y : Fin n → A) : Prop :=
  Relation.ReflTransGen (fun u v : Fin n → A => NielsenStep u v) x y
def HasNielsenSeparatedReduction : Prop :=
  ∀ (n : ℕ) (x : Fin n → G ∗ H),
    Subgroup.closure (Set.range x) = ⊤ →
      ∃ s : Fin n → Sum G H,
        NielsenEquivalent x (separatedMap ∘ s)
def HasSeparatedReduction : Prop :=
  ∀ (n : ℕ) (x : Fin n → G ∗ H),
    Subgroup.closure (Set.range x) = ⊤ →
      ∃ s : Fin n → Sum G H,
        Subgroup.closure (Set.range (separatedMap ∘ s)) = ⊤
noncomputable def coprodIFreeGroupEquiv {ι : Type*} (α : ι → Type*)
    [∀ i, Fintype (α i)] :
    Monoid.CoprodI (fun i => FreeGroup (α i)) ≃*
      FreeGroup (Σ i, α i) :=
  (Monoid.CoprodI.FreeGroupBasis.coprodI
    (fun i => FreeGroupBasis.ofFreeGroup (α i))).repr
noncomputable instance coprodI_freeGroup_fg {ι : Type*} [Fintype ι]
    (α : ι → Type*) [∀ i, Fintype (α i)] :
    Group.FG (Monoid.CoprodI (fun i => FreeGroup (α i))) := by
  exact Group.fg_of_surjective
    (f := (coprodIFreeGroupEquiv α).symm.toMonoidHom)
    (coprodIFreeGroupEquiv α).symm.surjective
def factorWordProd : List (Sum G H) → G ∗ H
  | [] => 1
  | x :: xs => separatedMap x * factorWordProd xs
theorem factorWordProd_surjective :
    Function.Surjective (factorWordProd (G := G) (H := H)) := by
  intro x
  induction x using Monoid.Coprod.induction_on' with
  | one => exact ⟨[], rfl⟩
  | inl_mul g x ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨Sum.inl g :: u, ?_⟩
      simp [factorWordProd, separatedMap, hu]
  | inr_mul h x ih =>
      obtain ⟨u, hu⟩ := ih
      refine ⟨Sum.inr h :: u, ?_⟩
      simp [factorWordProd, separatedMap, hu]
def factorWordRepresented (x : G ∗ H) (n : ℕ) : Prop :=
  ∃ u : List (Sum G H), u.length = n ∧ factorWordProd u = x
theorem factorWordRepresented_exists (x : G ∗ H) :
    ∃ n, factorWordRepresented x n := by
  obtain ⟨u, hu⟩ := factorWordProd_surjective x
  exact ⟨u.length, u, rfl, hu⟩
noncomputable def factorWordLength (x : G ∗ H) : ℕ :=
  by
    classical
    exact Nat.find (factorWordRepresented_exists x)
end GeneralGrushko
end MarshallHall


