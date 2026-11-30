-- Prove2me | Definitions.hex_67.hex_81.Def_ZFC_core
-- name    : ZFC_core
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T10:14:48.503939+00:00
-- url     : https://prove2.me/theorems/67818549-d534-58d8-b50a-9d1f0e233d43
-- title:
--   The type `ZFC` of ZFC sets: quotient of pre-sets, extensionality, order, empty set
-- statement:
--   The foundational bundle of the mission. It defines the type `ZFC` of **ZFC sets** as the quotient of the pre-sets `PSet` by extensional equivalence $\approx$, together with the quotient map `mk` ($\llbracket - \rrbracket$), the characterization of equality (`ZFC.eq`, `ZFC.sound`, `ZFC.exact`), the coercion to a Lean `Set` of ZFC sets making `ZFC` a `SetLike` and hence a partial order by inclusion $\subseteq$, extensionality (`ext`), the `Nonempty` predicate, the **empty set** $\varnothing$, and — crucially for everything downstream — the **well-foundedness of membership** (`mem_wf`) with the $\in$-induction principle `inductionOn`.
-- source:
--   https://github.com/leanprover-community/mathlib4/blob/2dc7c52a612156bc7b283c0c429483a9529a5d29/Mathlib/SetTheory/ZFC/Basic.lean

import Mathlib.Data.SetLike.Basic
import Mathlib.Logic.Small.Basic
import Mathlib.SetTheory.ZFC.PSet

/-!
# The type `ZFC` of ZFC sets: quotient of pre-sets, extensionality, order, empty set

Transplanted verbatim from `Mathlib/SetTheory/ZFC/Basic.lean`
(mathlib4, commit 2dc7c52a612156bc7b283c0c429483a9529a5d29), with every declaration placed in the mission
namespace `ZFC` (Mathlib's own `ZFSet` namespace is deliberately not imported
by mission files).
-/

universe u

/-- The ZFC universe of sets consists of the type of pre-sets,
  quotiented by extensional equivalence. -/
@[pp_with_univ, use_set_notation_for_order]
def ZFC : Type (u + 1) :=
  Quotient PSet.setoid.{u}

namespace ZFC

/-- Turns a pre-set into a ZFC set. -/
def mk : PSet → ZFC :=
  Quotient.mk''

@[simp]
theorem mk_eq (x : PSet) : @Eq ZFC ⟦x⟧ (mk x) :=
  rfl

@[simp]
theorem mk_out : ∀ x : ZFC, mk x.out = x :=
  Quotient.out_eq

variable {x y z : ZFC.{u}}

open PSet

theorem eq {x y : PSet} : mk x = mk y ↔ Equiv x y :=
  Quotient.eq

theorem sound {x y : PSet} (h : PSet.Equiv x y) : mk x = mk y :=
  Quotient.sound h

theorem exact {x y : PSet} : mk x = mk y → PSet.Equiv x y :=
  Quotient.exact

/-- Convert a ZFC set into a `Set` of ZFC sets -/
def toSet (x : ZFC) : Set ZFC :=
  {y | Quotient.lift₂ (· ∈ ·) (fun _ _ _ _ hx hy =>
    propext ((Mem.congr_left hx).trans (Mem.congr_right hy))) y x}

private lemma ext_aux : (∀ z : ZFC.{u}, z ∈ x.toSet ↔ z ∈ y.toSet) → x = y :=
  Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound (Mem.ext fun w => h ⟦w⟧)

instance : SetLike ZFC.{u} ZFC.{u} where
  coe := toSet
  coe_injective x y hxy := by apply ext_aux; intro z; rw [hxy]

@[simp]
theorem mk_mem_iff {x y : PSet} : mk x ∈ mk y ↔ x ∈ y :=
  Iff.rfl

@[ext] lemma ext : (∀ z : ZFC.{u}, z ∈ x ↔ z ∈ y) → x = y := ext_aux

instance : PartialOrder ZFC.{u} := .ofSetLike ZFC.{u} ZFC.{u}

/-- A nonempty set is one that contains some element. -/
protected def Nonempty (u : ZFC.{u}) : Prop := (u : Set ZFC.{u}).Nonempty

theorem nonempty_def (u : ZFC) : u.Nonempty ↔ ∃ x, x ∈ u :=
  Iff.rfl

theorem nonempty_of_mem {x u : ZFC} (h : x ∈ u) : u.Nonempty :=
  ⟨x, h⟩

@[simp, norm_cast] lemma nonempty_coe : (x : Set ZFC.{u}).Nonempty ↔ x.Nonempty := .rfl

theorem subset_def {x y : ZFC.{u}} : x ⊆ y ↔ ∀ ⦃z⦄, z ∈ x → z ∈ y :=
  Iff.rfl

instance : @Std.Refl ZFC (· ⊆ ·) :=
  ⟨fun _ _ => id⟩

instance : IsTrans ZFC (· ⊆ ·) :=
  ⟨fun _ _ _ hxy hyz _ ha => hyz (hxy ha)⟩

instance : @Std.Antisymm ZFC (· ⊆ ·) :=
  ⟨@le_antisymm ZFC _⟩

instance : IsNonstrictStrictOrder ZFC (· ⊆ ·) (· ⊂ ·) :=
  ⟨fun _ _ ↦ Iff.rfl⟩

/-- The empty ZFC set -/
protected def empty : ZFC :=
  mk ∅

instance : EmptyCollection ZFC :=
  ⟨ZFC.empty⟩

instance : Inhabited ZFC :=
  ⟨∅⟩

@[simp]
theorem notMem_empty (x) : x ∉ (∅ : ZFC.{u}) :=
  Quotient.inductionOn x PSet.notMem_empty

@[simp, norm_cast] lemma coe_empty : ((∅ : ZFC.{u}) : Set ZFC.{u}) = ∅ := by ext; simp

@[simp]
theorem not_nonempty_empty : ¬ZFC.Nonempty ∅ := by simp [ZFC.Nonempty]

@[simp]
theorem nonempty_mk_iff {x : PSet} : (mk x).Nonempty ↔ x.Nonempty := by
  refine ⟨?_, fun ⟨a, h⟩ => ⟨mk a, h⟩⟩
  rintro ⟨a, h⟩
  induction a using Quotient.inductionOn
  exact ⟨_, h⟩

theorem mem_wf : @WellFounded ZFC (· ∈ ·) :=
  (wellFounded_lift₂_iff (H := fun a b c d hx hy =>
    propext ((@Mem.congr_left a c hx).trans (@Mem.congr_right b d hy _)))).mpr PSet.mem_wf

/-- Induction on the `∈` relation. -/
@[elab_as_elim]
theorem inductionOn {p : ZFC → Prop} (x) (h : ∀ x, (∀ y ∈ x, p y) → p x) : p x :=
  mem_wf.induction x h

instance : IsWellFounded ZFC (· ∈ ·) :=
  ⟨mem_wf⟩

instance : WellFoundedRelation ZFC :=
  ⟨_, mem_wf⟩

end ZFC


