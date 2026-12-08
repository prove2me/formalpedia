-- Prove2me | Definitions.hex_02.hex_42.Def_Prove2MeEGHIndependence
-- name    : Prove2MeEGHIndependence
-- status  : Definition
-- author  : @cinna-davis
-- created : 2026-12-08T03:24:37.230639+00:00
-- url     : https://prove2.me/theorems/0242337c-1e4c-5e6a-bb63-2f2394545482
-- title:
--   First-order ZFC and Erdős–Galvin–Hajnal graph and triple-system statements
-- statement:
--   Use closed first-order sentences in a pure binary membership language. Encode countability by injection into the least nonzero limit ordinal, graphs and triple systems by sets of unordered pairs and triples, and containment by injective copies. Compare satisfiability of ZFC with each sentence and its negation, retaining GCH on both sides for Problem 4.
-- source:
--   Paul Erdős, Fred Galvin and András Hajnal, On set-systems having large chromatic number and not containing prescribed subsystems (1975), Problem 9/C, Diagrams 1, 3, 4 and 7, https://users.renyi.hu/~p_erdos/1975-24.pdf#page=58; Zike Liu, https://github.com/05-02-07/lean-constructible-universe/tree/7f5a7d03d63d9769172f17350bbe8303996e5b53/ConstructibleUniverse/ModelTheory/SetTheory

import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability

/-!
The first-order set language, ZF axiom schemes and choice sentence below come from
Zike Liu's ConstructibleUniverse, commit 7f5a7d03d63d9769172f17350bbe8303996e5b53.
The three upstream files are combined into one bundle; the axiom code is unchanged.
-/

section
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/


/-!
# The First-Order Language of Set Theory

This file defines the first-order language with a single binary relation symbol
for membership. Equality is provided by first-order logic itself.

## Main Definitions

- `FirstOrder.Language.setTheory` is the first-order language of set theory.
- `FirstOrder.Language.Term.mem` is the atomic formula asserting membership between two terms.
- `FirstOrder.Language.setTheoryStructure` interprets membership as a binary relation.
-/


universe u v

namespace FirstOrder.Language

open Structure

variable {M : Type u} {α : Type v} {n : ℕ}

/-- The relation symbols of the first-order language of set theory. -/
inductive setTheoryRel : ℕ → Type
  | mem : setTheoryRel 2
  deriving DecidableEq

/-- The relational language with a single binary relation symbol for membership. -/
protected def setTheory : Language :=
  ⟨fun _ => Empty, setTheoryRel⟩
  deriving IsRelational

/-- The membership relation symbol in the first-order language of set theory. -/
abbrev memRel : Language.setTheory.Relations 2 := .mem

/-- The atomic formula asserting that `t₁` is a member of `t₂`. -/
def Term.mem (t₁ t₂ : Language.setTheory.Term (α ⊕ Fin n)) :
    Language.setTheory.BoundedFormula α n :=
  memRel.boundedFormula₂ t₁ t₂

/-- Interpret the first-order language of set theory using a binary relation. -/
@[implicit_reducible]
def setTheoryStructure (r : M → M → Prop) : Language.setTheory.Structure M where
  RelMap | .mem => fun x ↦ r (x 0) (x 1)

@[simp]
theorem setTheoryStructure_relMap (r : M → M → Prop) (x : Fin 2 → M) :
    @RelMap Language.setTheory M (setTheoryStructure r) 2 memRel x ↔ r (x 0) (x 1) :=
  Iff.rfl

end FirstOrder.Language
end

section
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/


/-!
# The First-Order Theory ZF

This file defines the Zermelo--Fraenkel axioms in the first-order language of set theory.
The Separation and Replacement schemes range over all formulas in that language, with finitely
many free variables.

## Main definitions

- `FirstOrder.SetTheory.ZFAxiom` indexes the finite axioms and the two axiom schemes.
- `FirstOrder.SetTheory.ZFAxiom.toSentence` is the sentence associated with a ZF axiom.
- `FirstOrder.SetTheory.ZFAxiom.toProp` gives the usual semantics of each axiom.
- `FirstOrder.Language.Theory.ZF` is the first-order theory of ZF.
-/


universe u

namespace FirstOrder.SetTheory

open Language Language.BoundedFormula Language.Structure
open scoped FirstOrder

/-- Universally close a formula whose free variables are indexed by `Fin n`. -/
def universalClosure {n : ℕ} (φ : Language.setTheory.Formula (Fin n)) :
    Language.setTheory.Sentence :=
  (BoundedFormula.relabel (β := Empty) Sum.inr φ).alls

/-! The following relabellings make the de Bruijn variable order in the two schemes explicit. -/

/-- Relabel `φ(params, x)` inside the Separation body, preserving the parameters. -/
def separationRelabel {n : ℕ} : Fin (n + 1) → Fin (n + 1) ⊕ Fin 2 :=
  Fin.lastCases (.inr (Fin.last 1)) fun i => .inl i.castSucc

private theorem comp_separationRelabel {M : Type*} {n : ℕ}
    (params : Fin n → M) (a b x : M) :
    (Sum.elim (Fin.snoc params a) (Fin.snoc (Fin.snoc default b) x) ∘
      separationRelabel) =
        Fin.snoc params x := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, separationRelabel, Fin.lastCases_last, Sum.elim_inr,
      Fin.snoc_last]
  · simp only [Function.comp_apply, separationRelabel, Fin.lastCases_castSucc, Sum.elim_inl,
      Fin.snoc_castSucc]

/-- The Separation body associated with `φ(params, x)`. -/
def separationBody {n : ℕ} (φ : Language.setTheory.Formula (Fin (n + 1))) :
    Language.setTheory.Formula (Fin (n + 1)) :=
  ∃' ∀'
    ((&1).mem &0 ⇔
      ((&1).mem (Term.var (.inl (Fin.last n))) ⊓
        BoundedFormula.relabel
          separationRelabel φ))

/-- Relabel `φ(params, x, y)` after introducing the prospective value `y`. -/
def replacementWitnessRelabel {n : ℕ} : Fin (n + 2) → Fin (n + 1) ⊕ Fin 2 :=
  Fin.lastCases (.inr (Fin.last 1)) fun j =>
    Fin.lastCases (.inr (Fin.last 0).castSucc) (fun i => .inl i.castSucc) j

private theorem comp_replacementWitnessRelabel {M : Type*} {n : ℕ}
    (params : Fin n → M) (a x y : M) :
    (Sum.elim (Fin.snoc params a) (Fin.snoc (Fin.snoc default x) y) ∘
      replacementWitnessRelabel) =
          Fin.snoc (Fin.snoc params x) y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, replacementWitnessRelabel, Fin.lastCases_last, Sum.elim_inr,
      Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Function.comp_apply, replacementWitnessRelabel, Fin.lastCases_castSucc,
        Fin.lastCases_last, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [Function.comp_apply, replacementWitnessRelabel, Fin.lastCases_castSucc,
        Sum.elim_inl, Fin.snoc_castSucc]

/-- Relabel `φ(params, x, z)` when asserting uniqueness of a prospective value. -/
def replacementUniquenessRelabel {n : ℕ} : Fin (n + 2) → Fin (n + 1) ⊕ Fin 3 :=
  Fin.lastCases (.inr (Fin.last 2)) fun j =>
    Fin.lastCases (.inr (Fin.last 0).castSucc.castSucc) (fun i => .inl i.castSucc) j

private theorem comp_replacementUniquenessRelabel {M : Type*} {n : ℕ}
    (params : Fin n → M) (a x y z : M) :
    (Sum.elim (Fin.snoc params a) (Fin.snoc (Fin.snoc (Fin.snoc default x) y) z) ∘
      replacementUniquenessRelabel) =
          Fin.snoc (Fin.snoc params x) z := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, replacementUniquenessRelabel, Fin.lastCases_last,
      Sum.elim_inr, Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Function.comp_apply, replacementUniquenessRelabel, Fin.lastCases_castSucc,
        Fin.lastCases_last, Sum.elim_inr, Fin.snoc_castSucc, Fin.snoc_last]
    · simp only [Function.comp_apply, replacementUniquenessRelabel, Fin.lastCases_castSucc,
        Sum.elim_inl, Fin.snoc_castSucc]

/-- Relabel `φ(params, x, y)` inside the exact-image conclusion of Replacement. -/
def replacementRangeRelabel {n : ℕ} : Fin (n + 2) → Fin (n + 1) ⊕ Fin 3 :=
  Fin.lastCases (.inr (Fin.last 1).castSucc) fun j =>
    Fin.lastCases (.inr (Fin.last 2)) (fun i => .inl i.castSucc) j

private theorem comp_replacementRangeRelabel {M : Type*} {n : ℕ}
    (params : Fin n → M) (a b y x : M) :
    (Sum.elim (Fin.snoc params a) (Fin.snoc (Fin.snoc (Fin.snoc default b) y) x) ∘
      replacementRangeRelabel) =
          Fin.snoc (Fin.snoc params x) y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Function.comp_apply, replacementRangeRelabel, Fin.lastCases_last, Sum.elim_inr,
      Fin.snoc_castSucc, Fin.snoc_last]
  · refine Fin.lastCases ?_ (fun k => ?_) j
    · simp only [Function.comp_apply, replacementRangeRelabel, Fin.lastCases_castSucc,
        Fin.lastCases_last, Sum.elim_inr, Fin.snoc_last, Fin.snoc_castSucc]
    · simp only [Function.comp_apply, replacementRangeRelabel, Fin.lastCases_castSucc,
        Sum.elim_inl, Fin.snoc_castSucc]

/-- Under `(params, a, x)`, assert that `φ(params, x, -)` has exactly one value. -/
def replacementUnique {n : ℕ} (φ : Language.setTheory.Formula (Fin (n + 2))) :
    Language.setTheory.BoundedFormula (Fin (n + 1)) 1 :=
  ∃'
    (BoundedFormula.relabel
        replacementWitnessRelabel φ ⊓
      ∀' (BoundedFormula.relabel
          replacementUniquenessRelabel φ ⟹
        (&2 =' &1)))

/-- The functional Replacement body associated with `φ(params, x, y)`. -/
def replacementBody {n : ℕ} (φ : Language.setTheory.Formula (Fin (n + 2))) :
    Language.setTheory.Formula (Fin (n + 1)) :=
  (∀' ((&0).mem (Term.var (.inl (Fin.last n))) ⟹ replacementUnique φ)) ⟹
    ∃' ∀'
      ((&1).mem &0 ⇔
        ∃' ((&2).mem (Term.var (.inl (Fin.last n))) ⊓
          BoundedFormula.relabel
            replacementRangeRelabel φ))

/-- Universal closure has the expected semantics. -/
@[simp]
theorem realize_universalClosure {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    (φ : Language.setTheory.Formula (Fin n)) :
    M ⊨ universalClosure φ ↔ ∀ v : Fin n → M, φ.Realize v := by
  simp only [Sentence.Realize, universalClosure, BoundedFormula.realize_alls]
  exact forall_congr' fun _ => Formula.realize_relabel_sumInr φ

/-- The Separation body has the usual semantics under an assignment of its parameters and set. -/
@[simp]
theorem realize_separationBody {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    (φ : Language.setTheory.Formula (Fin (n + 1))) (params : Fin n → M) (a : M) :
    (separationBody φ).Realize (Fin.snoc params a) ↔
      ∃ b : M, ∀ x : M,
        RelMap memRel ![x, b] ↔ RelMap memRel ![x, a] ∧ φ.Realize (Fin.snoc params x) := by
  have hzero (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  simp [separationBody, Formula.Realize, Term.mem, Fin.snoc, hzero,
    comp_separationRelabel]

/-- `replacementUnique` states that the scheme formula has exactly one value at `x`. -/
@[simp]
theorem realize_replacementUnique {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    (φ : Language.setTheory.Formula (Fin (n + 2))) (params : Fin n → M) (a x : M) :
    (replacementUnique φ).Realize (Fin.snoc params a) (Fin.snoc default x) ↔
      ∃! y : M, φ.Realize (Fin.snoc (Fin.snoc params x) y) := by
  have hzero (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  simp [replacementUnique, Formula.Realize, ExistsUnique, Fin.snoc, hzero,
    comp_replacementWitnessRelabel, comp_replacementUniquenessRelabel]

/-- Functional Replacement has the usual exact-image semantics. -/
@[simp]
theorem realize_replacementBody {M : Type u} [Language.setTheory.Structure M] {n : ℕ}
    (φ : Language.setTheory.Formula (Fin (n + 2))) (params : Fin n → M) (a : M) :
    (replacementBody φ).Realize (Fin.snoc params a) ↔
      ((∀ x : M, RelMap memRel ![x, a] →
          ∃! y : M, φ.Realize (Fin.snoc (Fin.snoc params x) y)) →
        ∃ b : M, ∀ y : M, RelMap memRel ![y, b] ↔
          ∃ x : M, RelMap memRel ![x, a] ∧ φ.Realize (Fin.snoc (Fin.snoc params x) y)) := by
  have hzero (f : Fin 0 → M) : f = default := Subsingleton.elim _ _
  simp [replacementBody, Formula.Realize, Term.mem, Fin.snoc, hzero,
    comp_replacementRangeRelabel]

/--
An index for each finite ZF axiom and each instance of Separation and Replacement.

In a Separation formula, the first `n` variables are parameters and the last variable is the
element being separated. In a Replacement formula, the final two variables are respectively the
argument and value of the relation.
-/
inductive ZFAxiom : Type
  | extensionality
  | emptySet
  | pairing
  | union
  | powerSet
  | infinity
  | foundation
  | separation (n : ℕ) (φ : Language.setTheory.Formula (Fin (n + 1)))
  | replacement (n : ℕ) (φ : Language.setTheory.Formula (Fin (n + 2)))

/-- The first-order sentence corresponding to a ZF axiom. -/
@[simp]
def ZFAxiom.toSentence : ZFAxiom → Language.setTheory.Sentence
  | .extensionality =>
      ∀' ∀' ((∀' ((&2).mem &0 ⇔ (&2).mem &1)) ⟹ (&0 =' &1))
  | .emptySet =>
      ∃' ∀' ∼((&1).mem &0)
  | .pairing =>
      ∀' ∀' ∃' ∀' ((&3).mem &2 ⇔ ((&3 =' &0) ⊔ (&3 =' &1)))
  | .union =>
      ∀' ∃' ∀' ((&2).mem &1 ⇔ ∃' ((&3).mem &0 ⊓ (&2).mem &3))
  | .powerSet =>
      ∀' ∃' ∀' ((&2).mem &1 ⇔ ∀' ((&3).mem &2 ⟹ (&3).mem &0))
  | .infinity =>
      ∃' ((∃' ((&1).mem &0 ⊓ ∀' ∼((&2).mem &1))) ⊓
        ∀' ((&1).mem &0 ⟹
          ∃' ((&2).mem &0 ⊓
            ∀' ((&3).mem &2 ⇔ ((&3).mem &1 ⊔ (&3 =' &1))))))
  | .foundation =>
      ∀' ((∃' (&1).mem &0) ⟹
        ∃' ((&1).mem &0 ⊓ ∀' ((&2).mem &0 ⟹ ∼((&2).mem &1))))
  | .separation _ φ => universalClosure (separationBody φ)
  | .replacement _ φ => universalClosure (replacementBody φ)

/-- The usual set-theoretic proposition corresponding to a ZF axiom. -/
@[simp]
def ZFAxiom.toProp (M : Type u) [Language.setTheory.Structure M] : ZFAxiom → Prop
  | .extensionality =>
      ∀ x y : M, (∀ z : M, RelMap memRel ![z, x] ↔ RelMap memRel ![z, y]) → x = y
  | .emptySet =>
      ∃ e : M, ∀ x : M, ¬RelMap memRel ![x, e]
  | .pairing =>
      ∀ x y : M, ∃ p : M, ∀ z : M, RelMap memRel ![z, p] ↔ z = x ∨ z = y
  | .union =>
      ∀ x : M, ∃ u : M, ∀ z : M,
        RelMap memRel ![z, u] ↔ ∃ y : M, RelMap memRel ![y, x] ∧ RelMap memRel ![z, y]
  | .powerSet =>
      ∀ x : M, ∃ p : M, ∀ y : M,
        RelMap memRel ![y, p] ↔ ∀ z : M, RelMap memRel ![z, y] → RelMap memRel ![z, x]
  | .infinity =>
      ∃ w : M,
        (∃ e : M, RelMap memRel ![e, w] ∧ ∀ z : M, ¬RelMap memRel ![z, e]) ∧
        ∀ x : M, RelMap memRel ![x, w] → ∃ y : M, RelMap memRel ![y, w] ∧
          ∀ z : M, RelMap memRel ![z, y] ↔ RelMap memRel ![z, x] ∨ z = x
  | .foundation =>
      ∀ x : M, (∃ y : M, RelMap memRel ![y, x]) →
        ∃ y : M, RelMap memRel ![y, x] ∧
          ∀ z : M, RelMap memRel ![z, x] → ¬RelMap memRel ![z, y]
  | .separation n φ =>
      ∀ (params : Fin n → M) (a : M), ∃ b : M, ∀ x : M,
        RelMap memRel ![x, b] ↔ RelMap memRel ![x, a] ∧ φ.Realize (Fin.snoc params x)
  | .replacement n φ =>
      ∀ (params : Fin n → M) (a : M),
        (∀ x : M, RelMap memRel ![x, a] →
          ∃! y : M, φ.Realize (Fin.snoc (Fin.snoc params x) y)) →
        ∃ b : M, ∀ y : M, RelMap memRel ![y, b] ↔
          ∃ x : M, RelMap memRel ![x, a] ∧ φ.Realize (Fin.snoc (Fin.snoc params x) y)

/-- A ZF axiom is realized exactly when its usual set-theoretic proposition holds. -/
theorem ZFAxiom.realize_toSentence_iff_toProp {M : Type u} [Language.setTheory.Structure M]
    (ax : ZFAxiom) : M ⊨ ax.toSentence ↔ ax.toProp M := by
  cases ax with
  | extensionality =>
      simp [ZFAxiom.toSentence, ZFAxiom.toProp, Sentence.Realize, Formula.Realize,
        Term.mem, Fin.snoc]
  | emptySet =>
      simp [ZFAxiom.toSentence, ZFAxiom.toProp, Sentence.Realize, Formula.Realize,
        Term.mem, Fin.snoc]
  | pairing =>
      simp [ZFAxiom.toSentence, ZFAxiom.toProp, Sentence.Realize, Formula.Realize,
        Term.mem, Fin.snoc]
  | union =>
      simp [ZFAxiom.toSentence, ZFAxiom.toProp, Sentence.Realize, Formula.Realize,
        Term.mem, Fin.snoc]
  | powerSet =>
      simp [ZFAxiom.toSentence, ZFAxiom.toProp, Sentence.Realize, Formula.Realize,
        Term.mem, Fin.snoc]
  | infinity =>
      simp [ZFAxiom.toSentence, ZFAxiom.toProp, Sentence.Realize, Formula.Realize,
        Term.mem, Fin.snoc]
  | foundation =>
      simp [ZFAxiom.toSentence, ZFAxiom.toProp, Sentence.Realize, Formula.Realize,
        Term.mem, Fin.snoc]
  | separation n φ =>
      rw [ZFAxiom.toSentence, ZFAxiom.toProp, realize_universalClosure]
      constructor
      · intro h params a
        exact (realize_separationBody φ params a).1 (h (Fin.snoc params a))
      · intro h v
        have hv := (realize_separationBody φ (Fin.init v) (v (Fin.last n))).2
          (h (Fin.init v) (v (Fin.last n)))
        simpa only [Fin.snoc_init_self] using hv
  | replacement n φ =>
      rw [ZFAxiom.toSentence, ZFAxiom.toProp, realize_universalClosure]
      constructor
      · intro h params a
        exact (realize_replacementBody φ params a).1 (h (Fin.snoc params a))
      · intro h v
        have hv := (realize_replacementBody φ (Fin.init v) (v (Fin.last n))).2
          (h (Fin.init v) (v (Fin.last n)))
        simpa only [Fin.snoc_init_self] using hv

/-- Zermelo--Fraenkel set theory with full Separation and functional Replacement. -/
def _root_.FirstOrder.Language.Theory.ZF : Language.setTheory.Theory :=
  Set.range ZFAxiom.toSentence

/-- Every indexed ZF axiom holds in a model of `Language.Theory.ZF`. -/
theorem ZFAxiom.toProp_of_model {M : Type u} [Language.setTheory.Structure M]
    [Language.Theory.ZF.Model M] (ax : ZFAxiom) : ax.toProp M :=
  (ZFAxiom.realize_toSentence_iff_toProp ax).1
    (Language.Theory.ZF.realize_sentence_of_mem ⟨ax, rfl⟩)

/-- A structure is a model of ZF exactly when it satisfies every indexed ZF axiom. -/
theorem _root_.FirstOrder.Language.Theory.model_ZF_iff {M : Type u}
    [Language.setTheory.Structure M] : M ⊨ Language.Theory.ZF ↔ ∀ ax : ZFAxiom, ax.toProp M := by
  rw [Language.Theory.model_iff]
  constructor
  · intro h ax
    exact (ax.realize_toSentence_iff_toProp).1 (h ax.toSentence ⟨ax, rfl⟩)
  · intro h φ hφ
    rcases hφ with ⟨ax, hax⟩
    subst φ
    exact ax.realize_toSentence_iff_toProp.2 (h ax)

end FirstOrder.SetTheory
end

section
/-
Copyright (c) 2026 Zike Liu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zike Liu
-/


/-!
# The First-Order Theory ZFC

This file extends the first-order theory `Language.Theory.ZF` by the Axiom of Choice. We use the
standard disjoint-family formulation: every pairwise disjoint family of nonempty sets has a set
meeting each member of the family in exactly one element.

## Main definitions

- `FirstOrder.SetTheory.choiceSentence` is the Axiom of Choice in the language of set theory.
- `FirstOrder.SetTheory.ModelsChoice` is its usual disjoint-family semantics.
- `FirstOrder.Language.Theory.ZFC` is ZF together with `choiceSentence`.
- `FirstOrder.Language.Theory.model_ZFC_iff` characterizes models of ZFC.
-/


universe u

namespace FirstOrder.SetTheory

open Language Language.BoundedFormula Language.Structure
open scoped FirstOrder

/-- Every member of `a` is nonempty in the membership structure on `M`. -/
def IsNonemptyFamily (M : Type u) [Language.setTheory.Structure M] (a : M) : Prop :=
  ∀ x : M, RelMap memRel ![x, a] → ∃ y : M, RelMap memRel ![y, x]

/-- Distinct members of `a` are disjoint in the membership structure on `M`. -/
def IsPairwiseDisjointFamily (M : Type u) [Language.setTheory.Structure M] (a : M) : Prop :=
  ∀ x : M, RelMap memRel ![x, a] →
    ∀ y : M, RelMap memRel ![y, a] → x ≠ y →
      ∀ z : M, RelMap memRel ![z, x] → ¬RelMap memRel ![z, y]

/-- `c` meets every member of `a` in exactly one element. -/
def IsChoiceSet (M : Type u) [Language.setTheory.Structure M] (a c : M) : Prop :=
  ∀ x : M, RelMap memRel ![x, a] →
    ∃ y : M, RelMap memRel ![y, x] ∧ RelMap memRel ![y, c] ∧
      ∀ z : M, RelMap memRel ![z, x] → RelMap memRel ![z, c] → z = y

/-- The disjoint-family semantic form of the Axiom of Choice. -/
def ModelsChoice (M : Type u) [Language.setTheory.Structure M] : Prop :=
  ∀ a : M, IsNonemptyFamily M a → IsPairwiseDisjointFamily M a →
    ∃ c : M, IsChoiceSet M a c

/--
The Axiom of Choice in the disjoint-family formulation.

The outermost variable is the family `a`, and the variable introduced in the conclusion is its
choice set `c`.
-/
def choiceSentence : Language.setTheory.Sentence :=
  ∀'
    (((∀' ((&1).mem &0 ⟹ ∃' ((&2).mem &1))) ⊓
        ∀' ((&1).mem &0 ⟹
          ∀' ((&2).mem &0 ⟹
            ∼(&1 =' &2) ⟹
              ∀' ((&3).mem &1 ⟹ ∼((&3).mem &2))))) ⟹
      ∃' ∀' ((&2).mem &0 ⟹
        ∃' ((&3).mem &2 ⊓
          ((&3).mem &1 ⊓
            ∀' ((&4).mem &2 ⟹ (&4).mem &1 ⟹ (&4 =' &3))))))

/-- `choiceSentence` has exactly the usual disjoint-family semantics. -/
@[simp]
theorem realize_choiceSentence_iff {M : Type u} [Language.setTheory.Structure M] :
    M ⊨ choiceSentence ↔ ModelsChoice M := by
  simp [choiceSentence, ModelsChoice, IsNonemptyFamily, IsPairwiseDisjointFamily,
    IsChoiceSet, Sentence.Realize, Formula.Realize, Term.mem, Fin.snoc]

/-- Zermelo--Fraenkel set theory together with the Axiom of Choice. -/
def _root_.FirstOrder.Language.Theory.ZFC : Language.setTheory.Theory :=
  Language.Theory.ZF ∪ {choiceSentence}

/-- A structure is a model of ZFC exactly when it models ZF and satisfies the Axiom of Choice. -/
theorem _root_.FirstOrder.Language.Theory.model_ZFC_iff {M : Type u}
    [Language.setTheory.Structure M] :
    M ⊨ Language.Theory.ZFC ↔
      M ⊨ Language.Theory.ZF ∧ ModelsChoice M := by
  simp only [Language.Theory.ZFC, Language.Theory.model_union_iff,
    Language.Theory.model_singleton_iff,
    realize_choiceSentence_iff]

/-- The axiom-by-axiom characterization of models of ZFC. -/
theorem _root_.FirstOrder.Language.Theory.model_ZFC_iff_axioms {M : Type u}
    [Language.setTheory.Structure M] :
    M ⊨ Language.Theory.ZFC ↔
      (∀ ax : ZFAxiom, ax.toProp M) ∧ ModelsChoice M := by
  rw [Language.Theory.model_ZFC_iff, Language.Theory.model_ZF_iff]

end FirstOrder.SetTheory
end

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Prove2MeEGHIndependence

noncomputable section

abbrev F (α : Type) := Language.setTheory.Formula α

def m {α : Type} (x y : α) : F α :=
  (Term.var (Sum.inl x)).mem (Term.var (Sum.inl y))

def eq {α : Type} (x y : α) : F α :=
  Term.var (Sum.inl x) =' Term.var (Sum.inl y)

def all {α : Type} (n : ℕ)
    (body : (α → α ⊕ Fin n) → (Fin n → α ⊕ Fin n) → F (α ⊕ Fin n)) : F α :=
  (body Sum.inl Sum.inr).iAlls (Fin n)

def ex {α : Type} (n : ℕ)
    (body : (α → α ⊕ Fin n) → (Fin n → α ⊕ Fin n) → F (α ⊕ Fin n)) : F α :=
  (body Sum.inl Sum.inr).iExs (Fin n)

def subset {α : Type} (a b : α) : F α :=
  all 1 fun old v => m (v 0) (old a) ⟹ m (v 0) (old b)

def pairSet {α : Type} (z x y : α) : F α :=
  all 1 fun old v => m (v 0) (old z) ⇔
    (eq (v 0) (old x) ⊔ eq (v 0) (old y))

def orderedPair {α : Type} (z x y : α) : F α :=
  ex 2 fun old v =>
    pairSet (v 0) (old x) (old x) ⊓
    pairSet (v 1) (old x) (old y) ⊓
    pairSet (old z) (v 0) (v 1)

def mapsAt {α : Type} (f x y : α) : F α :=
  ex 1 fun old v => m (v 0) (old f) ⊓ orderedPair (v 0) (old x) (old y)

def functionGraph {α : Type} (f domain codomain : α) : F α :=
  (all 1 fun old entry => m (entry 0) (old f) ⟹
    ex 2 fun old' pair =>
      m (pair 0) (old' (old domain)) ⊓ m (pair 1) (old' (old codomain)) ⊓
      orderedPair (old' (entry 0)) (pair 0) (pair 1)) ⊓
  (all 1 fun old x => m (x 0) (old domain) ⟹
    ex 1 fun old' y =>
      m (y 0) (old' (old codomain)) ⊓ mapsAt (old' (old f)) (old' (x 0)) (y 0) ⊓
      all 1 fun old'' z =>
        mapsAt (old'' (old' (old f))) (old'' (old' (x 0))) (z 0) ⟹
          eq (z 0) (old'' (y 0)))

def injects {α : Type} (domain codomain : α) : F α :=
  ex 1 fun old f => functionGraph (f 0) (old domain) (old codomain) ⊓
    all 3 fun old' v =>
      (mapsAt (old' (f 0)) (v 0) (v 2) ⊓ mapsAt (old' (f 0)) (v 1) (v 2)) ⟹
        eq (v 0) (v 1)

def transitive {α : Type} (a : α) : F α :=
  all 1 fun old v => m (v 0) (old a) ⟹ subset (v 0) (old a)

def ordinal {α : Type} (a : α) : F α :=
  transitive a ⊓ (all 1 fun old v => m (v 0) (old a) ⟹ transitive (v 0)) ⊓
    (all 2 fun old v => (m (v 0) (old a) ⊓ m (v 1) (old a)) ⟹
      (m (v 0) (v 1) ⊔ eq (v 0) (v 1) ⊔ m (v 1) (v 0)))

def limitOrdinal {α : Type} (a : α) : F α :=
  ordinal a ⊓ (ex 1 fun old v => m (v 0) (old a)) ⊓
    (all 1 fun old x => m (x 0) (old a) ⟹
      ex 1 fun old' y => m (old' (x 0)) (y 0) ⊓ m (y 0) (old' (old a)))

def omega {α : Type} (a : α) : F α :=
  limitOrdinal a ⊓
    (all 1 fun old v => m (v 0) (old a) ⟹ ∼(limitOrdinal (v 0)))

def omegaOne {α : Type} (a w : α) : F α :=
  ordinal a ⊓ ∼(injects a w) ⊓
    (all 1 fun old v => m (v 0) (old a) ⟹ injects (v 0) (old w))

def triple {α : Type} (t a b c : α) : F α :=
  ∼(eq a b) ⊓ ∼(eq a c) ⊓ ∼(eq b c) ⊓
    (all 1 fun old v => m (v 0) (old t) ⇔
      (eq (v 0) (old a) ⊔ eq (v 0) (old b) ⊔ eq (v 0) (old c)))

def edge {α : Type} (h a b c : α) : F α :=
  ex 1 fun old t => m (t 0) (old h) ⊓ triple (t 0) (old a) (old b) (old c)

def tripleSystem {α : Type} (h domain : α) : F α :=
  all 1 fun old t => m (t 0) (old h) ⟹
    ex 3 fun old' v =>
      (Formula.iInf fun i : Fin 3 => m (v i) (old' (old domain))) ⊓
      triple (old' (t 0)) (v 0) (v 1) (v 2)

def containsPattern {α : Type} {n : ℕ} (edges : List (Fin n × Fin n × Fin n))
    (h domain : α) : F α :=
  ex n fun old v =>
    (Formula.iInf fun i : Fin n => m (v i) (old domain)) ⊓
    (Formula.iInf fun p : Fin n × Fin n =>
      if p.1 < p.2 then ∼(eq (v p.1) (v p.2)) else ⊤) ⊓
    (Formula.iInf fun i : Fin edges.length =>
      let t := edges[i]
      edge (old h) (v t.1) (v t.2.1) (v t.2.2))

def hasUncountableIndependentSet {α : Type} (h domain w : α) : F α :=
  ex 1 fun old a => subset (a 0) (old domain) ⊓ ∼(injects (a 0) (old w)) ⊓
    (all 3 fun old' v => (Formula.iInf fun i : Fin 3 => m (v i) (old' (a 0))) ⟹
      ∼(edge (old' (old h)) (v 0) (v 1) (v 2)))

abbrev TriplePattern (n : ℕ) := List (Fin n × Fin n × Fin n)

def t₁ : TriplePattern 6 := [(0, 1, 2), (0, 3, 4), (1, 3, 5)]
def t₃ : TriplePattern 4 := [(0, 1, 2), (0, 1, 3), (0, 2, 3)]
def t₄ : TriplePattern 5 := [(0, 1, 2), (1, 2, 3), (2, 3, 4)]
def t₆ : TriplePattern 6 := [(0, 1, 2), (0, 1, 3), (2, 3, 4), (0, 4, 5)]
def t₉ : TriplePattern 5 := [(0, 1, 2), (0, 1, 3), (2, 3, 4)]

def noUncountableIndependentCounterexample {n : ℕ}
    (edges : TriplePattern n) : Language.setTheory.Sentence :=
  ex 3 fun _ v =>
    omega (v 0) ⊓ omegaOne (v 1) (v 0) ⊓ tripleSystem (v 2) (v 1) ⊓
      ∼(containsPattern edges (v 2) (v 1)) ⊓
      ∼(hasUncountableIndependentSet (v 2) (v 1) (v 0))

def tightPathCounterexample : Language.setTheory.Sentence :=
  noUncountableIndependentCounterexample t₄

def repeatedPairCounterexample : Language.setTheory.Sentence :=
  noUncountableIndependentCounterexample t₆

def tripleCountablyColorable {α : Type} (h domain w : α) : F α :=
  ex 1 fun old f => functionGraph (f 0) (old domain) (old w) ⊓
    all 4 fun old' v => edge (old' (old h)) (v 0) (v 1) (v 2) ⟹
      ∼(mapsAt (old' (f 0)) (v 0) (v 3) ⊓ mapsAt (old' (f 0)) (v 1) (v 3) ⊓
        mapsAt (old' (f 0)) (v 2) (v 3))

def fourPatternWitness : Language.setTheory.Sentence :=
  ex 3 fun _ v =>
    omega (v 0) ⊓ omegaOne (v 1) (v 0) ⊓ tripleSystem (v 2) (v 1) ⊓
      ∼(tripleCountablyColorable (v 2) (v 1) (v 0)) ⊓
      ∼(containsPattern t₁ (v 2) (v 1)) ⊓ ∼(containsPattern t₃ (v 2) (v 1)) ⊓
      ∼(containsPattern t₄ (v 2) (v 1)) ⊓ ∼(containsPattern t₉ (v 2) (v 1))

def graph {α : Type} (g domain : α) : F α :=
  all 1 fun old e => m (e 0) (old g) ⟹
    ex 2 fun old' v =>
      m (v 0) (old' (old domain)) ⊓ m (v 1) (old' (old domain)) ⊓
      ∼(eq (v 0) (v 1)) ⊓ pairSet (old' (e 0)) (v 0) (v 1)

def adjacent {α : Type} (g a b : α) : F α :=
  ∼(eq a b) ⊓ (ex 1 fun old e => m (e 0) (old g) ⊓ pairSet (e 0) (old a) (old b))

def graphCountablyColorable {α : Type} (g domain w : α) : F α :=
  ex 1 fun old f => functionGraph (f 0) (old domain) (old w) ⊓
    all 3 fun old' v => adjacent (old' (old g)) (v 0) (v 1) ⟹
      ∼(mapsAt (old' (f 0)) (v 0) (v 2) ⊓ mapsAt (old' (f 0)) (v 1) (v 2))

def infinitelyManyNeighborsIn {α : Type} (g a x w : α) : F α :=
  ex 1 fun old neighbors =>
    injects (old w) (neighbors 0) ⊓
      all 1 fun old' b => m (b 0) (old' (neighbors 0)) ⇔
        (m (b 0) (old' (old x)) ⊓ adjacent (old' (old g)) (old' (old a)) (b 0))

def hasShelahGraph {α : Type} (g domain w : α) : F α :=
  ex 2 fun old v =>
    subset (v 0) (old domain) ⊓ injects (v 0) (old w) ⊓
    subset (v 1) (old domain) ⊓ ∼(injects (v 1) (old w)) ⊓
    (all 1 fun old' a => m (a 0) (old' (v 1)) ⟹
      ∼(m (a 0) (old' (v 0))) ⊓
        infinitelyManyNeighborsIn (old' (old g)) (a 0) (old' (v 0)) (old' (old w)))

def shelahAvoidingWitness : Language.setTheory.Sentence :=
  ex 3 fun _ v => omega (v 0) ⊓ omegaOne (v 1) (v 0) ⊓ graph (v 2) (v 1) ⊓
    ∼(graphCountablyColorable (v 2) (v 1) (v 0)) ⊓ ∼(hasShelahGraph (v 2) (v 1) (v 0))

def isCardinal {α : Type} (a : α) : F α :=
  ordinal a ⊓ all 1 fun old v => m (v 0) (old a) ⟹ ∼(injects (old a) (v 0))

def successorCardinal {α : Type} (a b : α) : F α :=
  isCardinal b ⊓ m a b ⊓
    all 1 fun old v => (m (old a) (v 0) ⊓ m (v 0) (old b)) ⟹ ∼(isCardinal (v 0))

def powerset {α : Type} (a p : α) : F α :=
  all 1 fun old v => m (v 0) (old p) ⇔ subset (v 0) (old a)

def gch : Language.setTheory.Sentence :=
  all 2 fun _ v =>
    (omega (v 0) ⊓ isCardinal (v 1) ⊓ subset (v 0) (v 1)) ⟹
      ex 2 fun old b =>
        successorCardinal (old (v 1)) (b 0) ⊓ powerset (old (v 1)) (b 1) ⊓
        injects (b 0) (b 1) ⊓ injects (b 1) (b 0)

def independentRelativeToZFC (p : Language.setTheory.Sentence) : Prop :=
  Theory.ZFC.IsSatisfiable →
    (insert p Theory.ZFC).IsSatisfiable ∧ (insert p.not Theory.ZFC).IsSatisfiable

def independentRelativeToZFCGCH (p : Language.setTheory.Sentence) : Prop :=
  let theory := insert gch Theory.ZFC
  Theory.ZFC.IsSatisfiable → (insert p theory).IsSatisfiable ∧ (insert p.not theory).IsSatisfiable

end

end Prove2MeEGHIndependence


