-- Prove2me | Definitions.hex_3b.hex_45.Def_definable_saturated_scotts_13
-- name    : definable_saturated_scotts_13
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:23:14.442117+00:00
-- url     : https://prove2.me/theorems/3b45dbe9-7605-5e6e-8c91-66b8c7e3037a
-- title:
--   Definable saturated arithmetic: forcing and category library (part 13)
-- statement:
--   Part 13 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.OrdinalPredicate, Scotts.Forcing.SatisfactionClauses, Scotts.Cohen.IndependentPlacement, Scotts.Forcing.EvaluationUniqueness, Scotts.Cohen.GenericReal, Scotts.Forcing.GenericPresentationFormula, Scotts.Forcing.SameExtension, Scotts.Forcing.GroundReflectionStage.
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_b9.hex_2c.Def_definable_saturated_scotts_12
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.SetTheory.Cardinal.Cofinality
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Order
import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.Basic
import Mathlib.SetTheory.ZFC.Ordinal
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_OrdinalPredicate
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The custom ordinal predicate in the actual Boolean universe

Our uniform OD formula uses transitivity plus transitivity of every member.
Structural induction on names proves this predicate equivalent to Flypitch's
ordinal predicate. The last step computes the actual syntax translation, so no
standard-`ZFSet` equivalence is transferred to Boolean models.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.OrdinalPredicate

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- Boolean transitivity of a set and each of its members. -/
noncomputable def transitiveOrdinalValue (x : bSet β) : β :=
  is_transitive x ⊓ ⨅ y : bSet β, imp (y ∈ᴮ x) (is_transitive y)

private theorem member_transitiveOrdinalValue (x y : bSet β) :
    transitiveOrdinalValue x ⊓ (y ∈ᴮ x) ≤ transitiveOrdinalValue y := by
  apply le_inf
  · exact (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ y))) inf_le_right).trans
      bv_imp_elim
  · apply le_iInf
    intro z
    rw [← deduction]
    have hxy : transitiveOrdinalValue x ⊓ (y ∈ᴮ x) ⊓ (z ∈ᴮ y) ≤ y ⊆ᴮ x :=
      subset_of_mem_transitive (inf_le_left.trans (inf_le_left.trans inf_le_left))
        (inf_le_left.trans inf_le_right)
    have hzx := mem_of_mem_subset hxy inf_le_right
    exact (le_inf
      (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ z)))) hzx).trans
      bv_imp_elim

/-- The hard direction uses induction on the underlying name tree. -/
theorem transitiveOrdinalValue_le_Ord (x : bSet β) : transitiveOrdinalValue x ≤ Ord x := by
  induction x with
  | mk ι A B ih =>
    have hmembers : transitiveOrdinalValue (.mk ι A B) ≤
        ⨅ y : bSet β, imp (y ∈ᴮ (.mk ι A B)) (Ord y) := by
      rw [← bounded_forall (h_congr := B_ext_Ord)]
      change transitiveOrdinalValue (.mk ι A B) ≤ ⨅ i : ι, imp (B i) (Ord (A i))
      apply le_iInf
      intro i
      rw [← deduction]
      exact ((le_inf inf_le_left (inf_le_right.trans (mem_mk' (.mk ι A B) i))).trans
        (member_transitiveOrdinalValue (.mk ι A B) (A i))).trans (ih i)
    exact le_inf (le_inf (epsilon_trichotomy_of_sub_Ord _ hmembers)
      (epsilon_wf_of_sub_Ord _)) inf_le_left

theorem transitiveOrdinalValue_eq_Ord (x : bSet β) : transitiveOrdinalValue x = Ord x := by
  apply le_antisymm (transitiveOrdinalValue_le_Ord x)
  apply le_inf inf_le_right
  apply le_iInf
  intro y
  rw [← deduction]
  exact is_transitive_of_mem_Ord y x

section Formula

open Fol Erdos501.FOL

variable {𝔹 : Type} [NontrivialCompleteBooleanAlgebra 𝔹]

/-- The explicit Flypitch syntax of the simpler ordinal predicate. -/
def simpleOrdinalFormula : bounded_formula L_ZFC 1 :=
  bd_and is_transitive_f (bd_all (bd_imp
    (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
    (is_transitive_f.cast (by omega))))

/-- This is literally the syntax translation of the predicate used by our OD formula. -/
theorem translate_ordinalFormula :
    tr Scotts.FOL.OrdinalDefinitions.ordinalFormula = simpleOrdinalFormula := by
  rfl

private theorem transitiveFormula_realize (x : bSet 𝔹) :
    boolean_realize_bounded_formula (S := V 𝔹) (.cons x .nil) is_transitive_f .nil =
      is_transitive x := by
  simp only [is_transitive_f, boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula_subset',
    boolean_realize_bounded_term, DVec.nth, V_forall]
  rfl

theorem simpleOrdinalFormula_realize (x : bSet 𝔹) :
    boolean_realize_bounded_formula (S := V 𝔹) (.cons x .nil) simpleOrdinalFormula .nil =
      Ord x := by
  change boolean_realize_bounded_formula (S := V 𝔹) (.cons x .nil)
    (bd_and is_transitive_f (bd_all (bd_imp
      (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))
      (is_transitive_f.cast (by omega))))) .nil = _
  calc
    _ = transitiveOrdinalValue x := by
      erw [boolean_realize_bounded_formula_and, transitiveFormula_realize]
      apply congrArg (fun b => is_transitive x ⊓ b)
      apply iInf_congr
      intro y
      change imp (y ∈ᴮ x) (boolean_realize_bounded_formula (S := V 𝔹)
        (.cons y (.cons x .nil)) (is_transitive_f.cast (by omega)) .nil) = _
      exact congrArg (imp (y ∈ᴮ x))
        ((boolean_realize_cast_bounded_formula (S := V 𝔹)
          (f := is_transitive_f) (v := .cons y (.cons x .nil))).trans
          (transitiveFormula_realize y))
    _ = Ord x := transitiveOrdinalValue_eq_Ord x

/-- Exact Boolean semantics of the custom predicate inside the uniform OD formula. -/
theorem ordinalFormula_realize (x : bSet 𝔹) :
    boolean_realize_bounded_formula (S := V 𝔹) (.cons x .nil)
      (tr Scotts.FOL.OrdinalDefinitions.ordinalFormula) .nil = Ord x := by
  rw [translate_ordinalFormula]
  exact simpleOrdinalFormula_realize x

/-- The custom predicate and upstream ordinal formula agree in every actual `V β`. -/
theorem ordinalFormula_eq_upstream (x : bSet 𝔹) :
    boolean_realize_bounded_formula (S := V 𝔹) (.cons x .nil)
      (tr Scotts.FOL.OrdinalDefinitions.ordinalFormula) .nil =
    boolean_realize_bounded_formula (S := V 𝔹) (.cons x .nil) Ord_f .nil :=
  (ordinalFormula_realize x).trans Ord_f_is_Ord.symm

end Formula

end Scotts.Forcing.OrdinalPredicate
end Mod_Scotts_Forcing_OrdinalPredicate

section Mod_Scotts_Forcing_SatisfactionClauses
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The actual Boolean clauses of the satisfaction certificate

Every value in this file is computed in the actual Boolean universe. In
particular, the satisfaction formula's existential certificate quantifiers are
Boolean joins, not quantifiers over externally true standard-set certificates.
The atomic normalization theorem uses the maximum-principle tuple already
extracted from a genuine internally asserted function.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.SatisfactionClauses

open SyntaxGrounding AssignmentLocalization
open Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def holdsValue (S n p g : bSet β) : β := pair p (pair n g) ∈ᴮ S

noncomputable def atomicValue (R : bSet β → bSet β → β) (A g i j : bSet β) : β :=
  ⨆ x : bSet β, x ∈ᴮ A ⊓ ⨆ y : bSet β, y ∈ᴮ A ⊓
    (pair i x ∈ᴮ g ⊓ (pair j y ∈ᴮ g ⊓ R x y))

noncomputable def successorValue (n m : bSet β) : β :=
  ⨅ z : bSet β, _root_.biimp (z ∈ᴮ m) ((z ∈ᴮ n) ⊔ (z =ᴮ n))

noncomputable def appendValue (n g x w : bSet β) : β :=
  ⨅ z : bSet β, _root_.biimp (z ∈ᴮ w) ((z ∈ᴮ g) ⊔ (z =ᴮ pair n x))

noncomputable def subformulasValue (F : bSet β) : β :=
  (⨅ p : bSet β, ⨅ q : bSet β,
    imp (binaryB 3 p q ∈ᴮ F) ((p ∈ᴮ F) ⊓ (q ∈ᴮ F))) ⊓
  (⨅ p : bSet β, imp (allB p ∈ᴮ F) (p ∈ᴮ F))

/-- The five recursion clauses at a specified assignment length and graph. -/
noncomputable def clausesValue (A F S n g : bSet β) : β :=
  imp (botB ∈ᴮ F) (holdsValue S n botB g)ᶜ ⊓
  ((⨅ i : bSet β, imp (i ∈ᴮ omega) (⨅ j : bSet β, imp (j ∈ᴮ omega)
    (imp (binaryB 1 i j ∈ᴮ F) (_root_.biimp (holdsValue S n (binaryB 1 i j) g)
      (atomicValue (fun x y => x =ᴮ y) A g i j))))) ⊓
  ((⨅ i : bSet β, imp (i ∈ᴮ omega) (⨅ j : bSet β, imp (j ∈ᴮ omega)
    (imp (binaryB 2 i j ∈ᴮ F) (_root_.biimp (holdsValue S n (binaryB 2 i j) g)
      (atomicValue (fun x y => x ∈ᴮ y) A g i j))))) ⊓
  ((⨅ p : bSet β, ⨅ q : bSet β, imp (binaryB 3 p q ∈ᴮ F)
    (_root_.biimp (holdsValue S n (binaryB 3 p q) g)
      (imp (holdsValue S n p g) (holdsValue S n q g)))) ⊓
  (⨅ p : bSet β, imp (allB p ∈ᴮ F) (_root_.biimp (holdsValue S n (allB p) g)
    (⨅ x : bSet β, imp (x ∈ᴮ A) (⨆ m : bSet β, ⨆ w : bSet β,
      successorValue n m ⊓ (appendValue n g x w ⊓ holdsValue S m p w))))))))

noncomputable def recursionValue (A F S : bSet β) : β :=
  subformulasValue F ⊓ ⨅ n : bSet β, imp (n ∈ᴮ omega) (⨅ g : bSet β,
    imp (assignmentValue n A g) (clausesValue A F S n g))

noncomputable def satisfactionValue (A p n g : bSet β) : β :=
  ⨆ F : bSet β, ⨆ S : bSet β, recursionValue A F S ⊓
    ((p ∈ᴮ F) ⊓ holdsValue S n p g)

private theorem extensional_value (x y : bSet β) :
    (⨅ z : bSet β, _root_.biimp (z ∈ᴮ x) (z ∈ᴮ y)) = x =ᴮ y := by
  apply le_antisymm (bSet_axiom_of_extensionality x y)
  apply le_iInf; intro z
  apply le_inf
  · rw [← deduction]
    exact subst_congr_mem_right' inf_le_left inf_le_right
  · rw [← deduction]
    exact subst_congr_mem_right' (bv_symm inf_le_left) inf_le_right

private theorem mem_insert1_value (a x z : bSet β) :
    z ∈ᴮ bSet.insert1 a x = (z =ᴮ a) ⊔ (z ∈ᴮ x) := mem_insert1

/-- The successor clause identifies the actual Boolean successor set. -/
theorem successorValue_eq (n m : bSet β) : successorValue n m = m =ᴮ bSet.insert1 n n := by
  rw [← extensional_value]
  unfold successorValue
  apply iInf_congr; intro z
  exact congrArg (_root_.biimp (z ∈ᴮ m)) ((sup_comm _ _).trans (mem_insert1_value n n z).symm)

/-- The append clause identifies the graph obtained by inserting the new final pair. -/
theorem appendValue_eq (n g x w : bSet β) :
    appendValue n g x w = w =ᴮ bSet.insert1 (pair n x) g := by
  rw [← extensional_value]
  unfold appendValue
  apply iInf_congr; intro z
  exact congrArg (_root_.biimp (z ∈ᴮ w))
    ((sup_comm _ _).trans (mem_insert1_value (pair n x) g z).symm)

/-- Both existentially quantified successor/append witnesses can be eliminated exactly. -/
theorem successor_append_holds (S n p g x : bSet β) :
    (⨆ m : bSet β, ⨆ w : bSet β, successorValue n m ⊓
      (appendValue n g x w ⊓ holdsValue S m p w)) =
      holdsValue S (bSet.insert1 n n) p (bSet.insert1 (pair n x) g) := by
  simp_rw [successorValue_eq, appendValue_eq]
  apply le_antisymm
  · apply iSup_le; intro m
    apply iSup_le; intro w
    exact subst_congr_mem_left'
      (pair_congr bv_refl (pair_congr inf_le_left (inf_le_right.trans inf_le_left)))
      (inf_le_right.trans inf_le_right)
  · apply le_iSup_of_le (bSet.insert1 n n)
    apply le_iSup_of_le (bSet.insert1 (pair n x) g)
    exact le_inf bv_refl (le_inf bv_refl le_rfl)

private theorem inf_eq_of_biimp {Γ a b : β} (h : Γ ≤ _root_.biimp a b) :
    Γ ⊓ a = Γ ⊓ b := by
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans inf_le_left)) inf_le_right).trans bv_imp_elim)
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans inf_le_right)) inf_le_right).trans bv_imp_elim)

/-- Atomic normalization for any Boolean-extensional binary relation. -/
theorem atomicValue_normalized (R : bSet β → bSet β → β)
    (hR : ∀ {Δ x x' y y'}, Δ ≤ x =ᴮ x' → Δ ≤ y =ᴮ y' → Δ ≤ R x y → Δ ≤ R x' y')
    (n : ℕ) (A g : bSet β) {Γ : β}
    (hf : Γ ≤ is_function (check (domainP n)) A g) (i j : Fin n) :
    Γ ⊓ atomicValue R A g (check (PSet.ofNat i.val)) (check (PSet.ofNat j.val)) =
      Γ ⊓ R (tupleValues n A g hf i) (tupleValues n A g hf j) := by
  apply le_antisymm
  · rw [atomicValue, inf_iSup_eq]
    apply iSup_le; intro x
    rw [inf_iSup_eq, inf_iSup_eq]
    apply iSup_le; intro y
    have hx : Γ ⊓ (x ∈ᴮ A ⊓ (y ∈ᴮ A ⊓
        (pair (check (PSet.ofNat i.val)) x ∈ᴮ g ⊓
          (pair (check (PSet.ofNat j.val)) y ∈ᴮ g ⊓ R x y)))) ≤
        x =ᴮ tupleValues n A g hf i :=
      eq_of_is_function_of_eq (inf_le_left.trans hf) bv_refl
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
        (inf_le_left.trans (tupleValues_pair_mem n A g hf i))
    have hy : Γ ⊓ (x ∈ᴮ A ⊓ (y ∈ᴮ A ⊓
        (pair (check (PSet.ofNat i.val)) x ∈ᴮ g ⊓
          (pair (check (PSet.ofNat j.val)) y ∈ᴮ g ⊓ R x y)))) ≤
        y =ᴮ tupleValues n A g hf j :=
      eq_of_is_function_of_eq (inf_le_left.trans hf) bv_refl
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))
        (inf_le_left.trans (tupleValues_pair_mem n A g hf j))
    exact le_inf inf_le_left (hR hx hy
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))))
  · apply le_inf inf_le_left
    apply le_iSup_of_le (tupleValues n A g hf i)
    apply le_inf (inf_le_left.trans (tupleValues_mem n A g hf i))
    apply le_iSup_of_le (tupleValues n A g hf j)
    exact le_inf (inf_le_left.trans (tupleValues_mem n A g hf j))
      (le_inf (inf_le_left.trans (tupleValues_pair_mem n A g hf i))
        (le_inf (inf_le_left.trans (tupleValues_pair_mem n A g hf j)) inf_le_right))

theorem atomicEqual_normalized (n : ℕ) (A g : bSet β) {Γ : β}
    (hf : Γ ≤ is_function (check (domainP n)) A g) (i j : Fin n) :
    Γ ⊓ atomicValue (fun x y => x =ᴮ y) A g
      (check (PSet.ofNat i.val)) (check (PSet.ofNat j.val)) =
      Γ ⊓ (tupleValues n A g hf i =ᴮ tupleValues n A g hf j) :=
  atomicValue_normalized _ (fun hx hy hr => bv_trans (bv_symm hx) (bv_trans hr hy)) n A g hf i j

theorem atomicMem_normalized (n : ℕ) (A g : bSet β) {Γ : β}
    (hf : Γ ≤ is_function (check (domainP n)) A g) (i j : Fin n) :
    Γ ⊓ atomicValue (fun x y => x ∈ᴮ y) A g
      (check (PSet.ofNat i.val)) (check (PSet.ofNat j.val)) =
      Γ ⊓ (tupleValues n A g hf i ∈ᴮ tupleValues n A g hf j) :=
  atomicValue_normalized _ (fun hx hy hr => mem_congr hx hy hr) n A g hf i j

/-- Certificate specialization requires its actual assignment clause and natural length. -/
theorem recursion_clauses {A F S n g : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hn : Γ ≤ n ∈ᴮ omega)
    (hg : Γ ≤ assignmentValue n A g) : Γ ≤ clausesValue A F S n g :=
  (le_inf (((le_inf (hr.trans (inf_le_right.trans (iInf_le _ n))) hn).trans bv_imp_elim).trans
    (iInf_le _ g)) hg).trans bv_imp_elim

theorem recursion_falsum {A F S n g : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hn : Γ ≤ n ∈ᴮ omega)
    (hg : Γ ≤ assignmentValue n A g) (hp : Γ ≤ botB ∈ᴮ F) :
    Γ ⊓ holdsValue S n botB g = ⊥ := by
  have h := (le_inf ((recursion_clauses hr hn hg).trans inf_le_left) hp).trans bv_imp_elim
  apply le_antisymm _ bot_le
  exact bv_absurd _ inf_le_right (inf_le_left.trans h)

theorem recursion_equal {A F S n g i j : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hn : Γ ≤ n ∈ᴮ omega)
    (hg : Γ ≤ assignmentValue n A g) (hi : Γ ≤ i ∈ᴮ omega) (hj : Γ ≤ j ∈ᴮ omega)
    (hp : Γ ≤ binaryB 1 i j ∈ᴮ F) :
    Γ ⊓ holdsValue S n (binaryB 1 i j) g =
      Γ ⊓ atomicValue (fun x y => x =ᴮ y) A g i j := by
  have hc := (recursion_clauses hr hn hg).trans (inf_le_right.trans inf_le_left)
  have h₁ := (le_inf (hc.trans (iInf_le _ i)) hi).trans bv_imp_elim
  have h₂ := (le_inf (h₁.trans (iInf_le _ j)) hj).trans bv_imp_elim
  exact inf_eq_of_biimp ((le_inf h₂ hp).trans bv_imp_elim)

theorem recursion_mem {A F S n g i j : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hn : Γ ≤ n ∈ᴮ omega)
    (hg : Γ ≤ assignmentValue n A g) (hi : Γ ≤ i ∈ᴮ omega) (hj : Γ ≤ j ∈ᴮ omega)
    (hp : Γ ≤ binaryB 2 i j ∈ᴮ F) :
    Γ ⊓ holdsValue S n (binaryB 2 i j) g =
      Γ ⊓ atomicValue (fun x y => x ∈ᴮ y) A g i j := by
  have hc := (recursion_clauses hr hn hg).trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have h₁ := (le_inf (hc.trans (iInf_le _ i)) hi).trans bv_imp_elim
  have h₂ := (le_inf (h₁.trans (iInf_le _ j)) hj).trans bv_imp_elim
  exact inf_eq_of_biimp ((le_inf h₂ hp).trans bv_imp_elim)

theorem recursion_imp {A F S n g p q : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hn : Γ ≤ n ∈ᴮ omega)
    (hg : Γ ≤ assignmentValue n A g) (hpq : Γ ≤ binaryB 3 p q ∈ᴮ F) :
    Γ ⊓ holdsValue S n (binaryB 3 p q) g =
      Γ ⊓ imp (holdsValue S n p g) (holdsValue S n q g) := by
  have hc := (recursion_clauses hr hn hg).trans
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))
  exact inf_eq_of_biimp ((le_inf (hc.trans ((iInf_le _ p).trans (iInf_le _ q))) hpq).trans bv_imp_elim)

/-- The quantifier clause after eliminating the two genuine coded extension witnesses. -/
theorem recursion_all {A F S n g p : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hn : Γ ≤ n ∈ᴮ omega)
    (hg : Γ ≤ assignmentValue n A g) (hp : Γ ≤ allB p ∈ᴮ F) :
    Γ ⊓ holdsValue S n (allB p) g =
      Γ ⊓ (⨅ x : bSet β, imp (x ∈ᴮ A)
        (holdsValue S (bSet.insert1 n n) p (bSet.insert1 (pair n x) g))) := by
  have hc := (recursion_clauses hr hn hg).trans
    (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  have he := inf_eq_of_biimp ((le_inf (hc.trans (iInf_le _ p)) hp).trans bv_imp_elim)
  simpa only [successor_append_holds] using he

theorem recursion_subformulas_imp {A F S p q : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hp : Γ ≤ binaryB 3 p q ∈ᴮ F) :
    Γ ≤ (p ∈ᴮ F) ⊓ (q ∈ᴮ F) :=
  (le_inf (hr.trans (inf_le_left.trans (inf_le_left.trans
    ((iInf_le _ p).trans (iInf_le _ q))))) hp).trans bv_imp_elim

theorem recursion_subformulas_all {A F S p : bSet β} {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hp : Γ ≤ allB p ∈ᴮ F) : Γ ≤ p ∈ᴮ F :=
  (le_inf (hr.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ p)))) hp).trans bv_imp_elim

section Formula

open Fol Erdos501.FOL Scotts.FOL.Satisfaction

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- Faithfulness of the literal recursive certificate in the actual Boolean universe. -/
theorem recursionFormula_realize (A F S : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons S (.cons F (.cons A .nil)))
      (tr recursionFormula) .nil = recursionValue A F S := by
  simp only [recursionFormula, recursionF, subformulasClosedF, assignmentF, appendF,
    holdsF, botT, equalT, memT, impT, allT, andsF, isFunF, appF, succF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, notF, memF, eqF,
    varT, pairT, omT, empT, tagT, powT, tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_Powerset', boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- The actual satisfaction formula quantifies precisely these Boolean certificates. -/
theorem satisfactionFormula_realize (A p n g : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons g (.cons n (.cons p (.cons A .nil))))
      (tr satisfactionFormula) .nil = satisfactionValue A p n g := by
  simp only [satisfactionFormula, satisfactionF, recursionF, subformulasClosedF, assignmentF, appendF,
    holdsF, botT, equalT, memT, impT, allT, andsF, isFunF, appF, succF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, notF, memF, eqF,
    varT, pairT, omT, empT, tagT, powT, tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term_Powerset', boolean_realize_bounded_term_omega',
    boolean_realize_bounded_term_emptyset', boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rfl

end Formula

end Scotts.Forcing.SatisfactionClauses
end Mod_Scotts_Forcing_SatisfactionClauses

section Mod_Scotts_Cohen_IndependentPlacement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Independent placement over a coordinate base

The product extension can move a countable relative complement to fresh coordinates while
preserving a prescribed map on the base. The lemmas track the image of the entire complete
coordinate factor through its generators; they do not replace a factor by its generators.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u}

@[simp] theorem coordinateEmbed_bit (s : Set I) (i : s) :
    coordinateEmbed s (coordinateBit i) = coordinateBit i.val := by
  apply Subtype.ext
  rfl

@[simp] theorem cohenReindex_bit {J : Type*} (e : I ≃ J) (i : I) :
    cohenReindex e (coordinateBit i) = coordinateBit (e i) := by
  apply Subtype.ext
  rfl

theorem productIso_bit_left (s t : Set I) (σ : Algebra s ≃o Algebra t)
    (e : {i : I // i ∉ s} ≃ {i : I // i ∉ t}) (i : I) (hi : i ∈ s) :
    productIso s t σ (cohenReindex e) (coordinateBit i) =
      coordinateEmbed t (σ (coordinateBit (⟨i, hi⟩ : s))) := by
  have h := productIso_left s t σ (cohenReindex e) (coordinateBit (⟨i, hi⟩ : s))
  rw [coordinateEmbed_bit] at h
  exact h

theorem productIso_bit_right (s t : Set I) (σ : Algebra s ≃o Algebra t)
    (e : {i : I // i ∉ s} ≃ {i : I // i ∉ t}) (i : I) (hi : i ∉ s) :
    productIso s t σ (cohenReindex e) (coordinateBit i) = coordinateBit (e ⟨i, hi⟩).val := by
  have h := productIso_right s t σ (cohenReindex e)
    (coordinateBit (⟨i, hi⟩ : {i : I // i ∉ s}))
  change productIso s t σ (cohenReindex e)
    (coordinateEmbed (sᶜ) (coordinateBit (⟨i, hi⟩ : ↥(sᶜ : Set I)))) =
    coordinateEmbed (tᶜ) (cohenReindex e (coordinateBit ⟨i, hi⟩)) at h
  rw [coordinateEmbed_bit, cohenReindex_bit, coordinateEmbed_bit] at h
  exact h

/-- The target coordinates of the relative complement of `s` inside `r`. -/
def extraCoordinates {s t : Set I}
    (e : {i : I // i ∉ s} ≃ {i : I // i ∉ t}) (r : Set I) : Set I :=
  {j | ∃ i, i.val ∈ r ∧ (e i).val = j}

theorem extraCoordinates_countable {s t : Set I}
    (e : {i : I // i ∉ s} ≃ {i : I // i ∉ t}) {r : Set I} (hr : r.Countable) :
    (extraCoordinates e r).Countable :=
  (hr.preimage Subtype.val_injective).image (fun i => (e i).val)

/-- The actual complete image of a larger coordinate factor under the product extension. -/
theorem productIso_image_coordinateFactor (s t r : Set I) (hsr : s ⊆ r)
    (σ : Algebra s ≃o Algebra t)
    (e : {i : I // i ∉ s} ≃ {i : I // i ∉ t}) :
    productIso s t σ (cohenReindex e) '' coordinateFactor r =
      coordinateFactor (t ∪ extraCoordinates e r) := by
  let g := productIso s t σ (cohenReindex e)
  have hf : ∀ i ∈ r, Supports (t ∪ extraCoordinates e r) (g (coordinateBit i)).val := by
    intro i hir
    by_cases his : i ∈ s
    · change Supports _ (productIso s t σ (cohenReindex e) (coordinateBit i)).val
      rw [productIso_bit_left s t σ e i his]
      exact (coordinateProjection_preimage_supported t _).mono Set.subset_union_left
    · change Supports _ (productIso s t σ (cohenReindex e) (coordinateBit i)).val
      rw [productIso_bit_right s t σ e i his]
      exact coordinateBit_supported (Or.inr ⟨⟨i, his⟩, hir, rfl⟩)
  have hi : ∀ j ∈ t ∪ extraCoordinates e r, Supports r (g.symm (coordinateBit j)).val := by
    intro j hj
    rcases hj with hj | ⟨i, hir, heq⟩
    · have h := productIso_left s t σ (cohenReindex e)
        (σ.symm (coordinateBit (⟨j, hj⟩ : t)))
      rw [OrderIso.apply_symm_apply, coordinateEmbed_bit] at h
      have heq : g.symm (coordinateBit j) =
          coordinateEmbed s (σ.symm (coordinateBit (⟨j, hj⟩ : t))) := by
        apply g.injective
        rw [OrderIso.apply_symm_apply]
        exact h.symm
      rw [heq]
      exact (coordinateProjection_preimage_supported s _).mono hsr
    · have h := productIso_bit_right s t σ e i.val i.property
      rw [heq] at h
      have heq' : g.symm (coordinateBit j) = coordinateBit i.val := by
        apply g.injective
        rw [OrderIso.apply_symm_apply]
        exact h.symm
      rw [heq']
      exact coordinateBit_supported hir
  ext b
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact supports_image_of_coordinateBits g hf ha
  · intro hb
    refine ⟨g.symm b, supports_image_of_coordinateBits g.symm hi hb, g.apply_symm_apply b⟩

private def setOrderIso {α : Type*} [PartialOrder α] {C D : Set α} (h : C = D) : C ≃o D := by
  subst D
  exact OrderIso.refl _

private theorem setOrderIso_val {α : Type*} [PartialOrder α] {C D : Set α}
    (h : C = D) (a : C) : (setOrderIso h a).val = a.val := by
  subst D
  rfl

/-- Place a strongly extending presented factor independently of a countable coordinate
factor over the common base. The placement fixes the whole base pointwise and sends the
larger factor to the base together with countably many fresh coordinates. -/
theorem exists_independent_coordinate_placement [Uncountable I]
    (s₀ s t r : Set I) (hs₀ : s₀.Countable) (ht : t.Countable) (hr : r.Countable)
    (hs₀r : s₀ ⊆ r) (hst : s ⊆ t) (w : Algebra I ≃o Algebra I)
    (hbase : w '' coordinateFactor s₀ = coordinateFactor s) :
    ∃ U : Set I, ∃ a : Algebra I ≃o Algebra I,
      U.Countable ∧ Disjoint U t ∧
      (∀ b : coordinateFactor s, a b.val = b.val) ∧
      a '' (w '' coordinateFactor r) = coordinateFactor (s ∪ U) := by
  classical
  obtain ⟨e, he⟩ := exists_complement_equiv_avoiding s₀ s t r hs₀ ht hr hst
  let U := extraCoordinates e r
  let σ := (imageOrderIso w (coordinateFactor s₀)).trans (setOrderIso hbase)
  let g := coordinateFactorExtension s₀ s σ e
  have hgbase : ∀ b : coordinateFactor s₀, g b.val = w b.val := by
    intro b
    calc
      g b.val = (σ b).val := coordinateFactorExtension_apply s₀ s σ e b
      _ = w b.val := setOrderIso_val hbase (imageOrderIso w (coordinateFactor s₀) b)
  have hgimage : g '' coordinateFactor r = coordinateFactor (s ∪ U) :=
    productIso_image_coordinateFactor s₀ s r hs₀r
      ((coordinateFactorIso s₀).trans (σ.trans (coordinateFactorIso s).symm)) e
  let a := w.symm.trans g
  refine ⟨U, a, extraCoordinates_countable e hr, ?_, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    rintro j ⟨i, hir, rfl⟩ hjt
    exact he i hir hjt
  · intro b
    have hb : b.val ∈ w '' coordinateFactor s₀ := hbase.symm ▸ b.property
    obtain ⟨c, hc, hcb⟩ := hb
    change g (w.symm b.val) = b.val
    rw [← hcb, OrderIso.symm_apply_apply]
    exact hgbase ⟨c, hc⟩
  · rw [Set.image_image]
    have hfun : (fun x => a (w x)) = fun x => g x := by
      funext x
      change g (w.symm (w x)) = g x
      rw [OrderIso.symm_apply_apply]
    change (fun x => a (w x)) '' coordinateFactor r = coordinateFactor (s ∪ U)
    rw [hfun]
    exact hgimage

end Scotts.Cohen
end Mod_Scotts_Cohen_IndependentPlacement

section Mod_Scotts_Forcing_EvaluationUniqueness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Uniqueness of internally asserted evaluation certificates at ground set codes.
Certificate domains and graphs may themselves be new Boolean-valued sets. -/

namespace Scotts.Forcing.EvaluationCertificates

open bSet Lattice
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem graph_total_at {H D f d : bSet β} {Γ : β}
    (hg : Γ ≤ graphValue H D f) (hd : Γ ≤ d ∈ᴮ D) :
    Γ ≤ ⨆ V : bSet β, (pair d V ∈ᴮ f) ⊓
      ⨅ W : bSet β, imp (pair d W ∈ᴮ f) (W =ᴮ V) := by
  have h := (hg.trans inf_le_left).trans (iInf_le _ d)
  exact (le_inf h hd).trans bv_imp_elim

theorem graph_closed_at {H D f d a b : bSet β} {Γ : β}
    (hg : Γ ≤ graphValue H D f) (hd : Γ ≤ d ∈ᴮ D) (hab : Γ ≤ pair a b ∈ᴮ d) :
    Γ ≤ a ∈ᴮ D := by
  have hc := (hg.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (iInf_le _ d)
  have h := ((le_inf hc hd).trans bv_imp_elim).trans ((iInf_le _ a).trans (iInf_le _ b))
  exact (le_inf h hab).trans bv_imp_elim

theorem graph_recursion_at {H D f d V : bSet β} {Γ : β}
    (hg : Γ ≤ graphValue H D f) (hV : Γ ≤ pair d V ∈ᴮ f) (z : bSet β) :
    Γ ≤ _root_.biimp (z ∈ᴮ V) (stepValue H D f d z) := by
  have hr := (hg.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans
    ((iInf_le _ d).trans (iInf_le _ V))
  exact ((le_inf hr hV).trans bv_imp_elim).trans (iInf_le _ z)

theorem rank_left_lt_of_pair_mem {a b c : PSet} (hab : PSet.pSet_pair a b ∈ c) :
    a.rank < c.rank := by
  have h₁ : a.rank < ({a} : PSet).rank :=
    PSet.rank_lt_of_mem (PSet.mem_singleton.mpr (PSet.Equiv.refl _))
  have h₂ : ({a} : PSet).rank < (PSet.pSet_pair a b).rank :=
    PSet.rank_lt_of_mem (PSet.mem_pair.mpr (Or.inl (PSet.Equiv.refl _)))
  exact h₁.trans (h₂.trans (PSet.rank_lt_of_mem hab))

theorem step_local_entry (H D f z : bSet β) (c : PSet)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) {Γ : β}
    (hΓ : ⊥ < Γ) (hs : Γ ≤ stepValue H D f (check c) z) :
    ∃ (a : PSet) (b : β) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      PSet.pSet_pair a (coefficientCode b) ∈ c ∧
      Δ ≤ check a ∈ᴮ D ∧ Δ ≤ check (coefficientCode b) ∈ᴮ H ∧
      Δ ≤ pair (check a) z ∈ᴮ f := by
  obtain ⟨a, ha⟩ := nonzero_inf_of_nonzero_le_supr hΓ hs
  let Γ₁ := Γ ⊓ ((a ∈ᴮ D) ⊓ ⨆ b : bSet β,
    (b ∈ᴮ H) ⊓ ((pair a b ∈ᴮ check c) ⊓ (pair a z ∈ᴮ f)))
  have h₁ : ⊥ < Γ₁ := ha
  have h₁Γ : Γ₁ ≤ Γ := inf_le_left
  have hex : Γ₁ ≤ ⨆ b : bSet β,
      (b ∈ᴮ H) ⊓ ((pair a b ∈ᴮ check c) ⊓ (pair a z ∈ᴮ f)) := inf_le_right.trans inf_le_right
  obtain ⟨b, hb⟩ := nonzero_inf_of_nonzero_le_supr h₁ hex
  let Γ₂ := Γ₁ ⊓ ((b ∈ᴮ H) ⊓ ((pair a b ∈ᴮ check c) ⊓ (pair a z ∈ᴮ f)))
  have h₂ : ⊥ < Γ₂ := hb
  have h₂₁ : Γ₂ ≤ Γ₁ := inf_le_left
  have hp : Γ₂ ≤ pair a b ∈ᴮ check c := inf_le_right.trans (inf_le_right.trans inf_le_left)
  obtain ⟨a', b', Δ, hΔ, hΔ₂, heqa, heqb, hab⟩ := exists_local_check_pair a b c h₂ hp
  have haD : Δ ≤ check a' ∈ᴮ D := subst_congr_mem_left' heqa
    (hΔ₂.trans (h₂₁.trans (inf_le_right.trans inf_le_left)))
  have hbH : Δ ≤ check b' ∈ᴮ H := subst_congr_mem_left' heqb
    (hΔ₂.trans (inf_le_right.trans inf_le_left))
  have hbf : b' ∈ coefficientCarrier β :=
    check_mem_reflect hΔ (mem_of_mem_subset (le_top.trans hH) hbH)
  obtain ⟨b₀, hb₀⟩ := hbf
  have hentry : PSet.pSet_pair a' (coefficientCode b₀) ∈ c :=
    (PSet.Mem.congr_left (PSet.equiv_iff_eq_pSet_pair.mp ⟨PSet.Equiv.refl _, hb₀⟩)).mp hab
  refine ⟨a', b₀, Δ, hΔ, hΔ₂.trans (h₂₁.trans h₁Γ), hentry, haD,
    subst_congr_mem_left' (check_bv_eq hb₀) hbH, ?_⟩
  exact subst_congr_mem_left' (pair_congr heqa bv_refl)
    (hΔ₂.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))

/-- Any internally asserted recursion graph has the code-driven value at a
ground code. The graph and its domain need not be ground sets. -/
theorem graph_at_check_eq_evalCode (H D f : bSet β)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β))
    (c : PSet) (x : bSet β) (Γ : β)
    (hg : Γ ≤ graphValue H D f) (hc : Γ ≤ check c ∈ᴮ D)
    (hx : Γ ≤ pair (check c) x ∈ᴮ f) : Γ ≤ x =ᴮ evalCode H c := by
  apply mem_ext
  · apply le_iInf
    intro z
    rw [← deduction]
    apply FiniteCheck.le_of_locally_le
    intro Λ hΛ h
    have hΛΓ : Λ ≤ Γ := h.trans inf_le_left
    have hs : Λ ≤ stepValue H D f (check c) z :=
      (le_inf ((graph_recursion_at (hΛΓ.trans hg) (hΛΓ.trans hx) z).trans inf_le_left)
        (h.trans inf_le_right)).trans bv_imp_elim
    obtain ⟨a, b, Δ, hΔ, hΔΛ, hab, haD, hbH, haz⟩ := step_local_entry H D f z c hH hΛ hs
    have haRank : a.rank < c.rank := rank_left_lt_of_pair_mem hab
    have hz : Δ ≤ z =ᴮ evalCode H a :=
      graph_at_check_eq_evalCode H D f hH a z Δ (hΔΛ.trans (hΛΓ.trans hg)) haD haz
    exact ⟨Δ, hΔ, hΔΛ, (le_inf hbH hz).trans (entry_mem_evalCode H z c a b hab)⟩
  · apply le_iInf
    intro z
    rw [← deduction, evalCode.eq_def H c, mem_unfold, inf_iSup_eq]
    apply iSup_le
    intro e
    apply FiniteCheck.le_of_locally_le
    intro Λ hΛ h
    have hΛΓ : Λ ≤ Γ := h.trans inf_le_left
    have hbH : Λ ≤ check (coefficientCode e.val.2) ∈ᴮ H := h.trans (inf_le_right.trans inf_le_left)
    have hz : Λ ≤ z =ᴮ evalCode H e.child := h.trans (inf_le_right.trans inf_le_right)
    have hentry : PSet.pSet_pair e.child (coefficientCode e.val.2) ∈ c :=
      ⟨e.val.1, e.child_spec.symm⟩
    have hp : Λ ≤ pair (check e.child) (check (coefficientCode e.val.2)) ∈ᴮ check c :=
      subst_congr_mem_left' check_pset_pair (check_mem hentry)
    have haD : Λ ≤ check e.child ∈ᴮ D :=
      graph_closed_at (hΛΓ.trans hg) (hΛΓ.trans hc) hp
    have ht := graph_total_at (hΛΓ.trans hg) haD
    obtain ⟨V, hV⟩ := nonzero_inf_of_nonzero_le_supr hΛ ht
    let Δ := Λ ⊓ ((pair (check e.child) V ∈ᴮ f) ⊓
      ⨅ W : bSet β, imp (pair (check e.child) W ∈ᴮ f) (W =ᴮ V))
    have hΔ : ⊥ < Δ := hV
    have hΔΛ : Δ ≤ Λ := inf_le_left
    have hgraphV : Δ ≤ pair (check e.child) V ∈ᴮ f := inf_le_right.trans inf_le_left
    have heV : Δ ≤ V =ᴮ evalCode H e.child :=
      graph_at_check_eq_evalCode H D f hH e.child V Δ
        (hΔΛ.trans (hΛΓ.trans hg)) (hΔΛ.trans haD) hgraphV
    have hVz : Δ ≤ V =ᴮ z := bv_trans heV (bv_symm (hΔΛ.trans hz))
    have hgraphz : Δ ≤ pair (check e.child) z ∈ᴮ f :=
      subst_congr_mem_left' (pair_congr bv_refl hVz) hgraphV
    have hs : Δ ≤ stepValue H D f (check c) z := by
      apply le_iSup_of_le (check e.child)
      apply le_inf (hΔΛ.trans haD)
      apply le_iSup_of_le (check (coefficientCode e.val.2))
      exact le_inf (hΔΛ.trans hbH) (le_inf (hΔΛ.trans hp) hgraphz)
    refine ⟨Δ, hΔ, hΔΛ, ?_⟩
    exact (le_inf ((graph_recursion_at (hΔΛ.trans (hΛΓ.trans hg))
      (hΔΛ.trans (hΛΓ.trans hx)) z).trans inf_le_right) hs).trans bv_imp_elim
termination_by c.rank
decreasing_by all_goals first | assumption | exact CodeEntry.child_rank_lt _

/-- Exact truth value of the literal existential certificate at a ground code.
Existence and uniqueness of its potentially new witnesses have both been proved. -/
theorem evaluates_check_value (H x : bSet β) (c : PSet)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) :
    evaluatesValue H (check c) x = x =ᴮ evalCode H c := by
  apply le_antisymm
  · apply iSup_le
    intro D
    apply iSup_le
    intro f
    exact graph_at_check_eq_evalCode H D f hH c x _ inf_le_left
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right)
  · exact (le_inf (bv_symm le_rfl) (le_top.trans (evalCode_evaluates H c hH))).trans
      (evaluates_ext_value H (check c) (evalCode H c) x)

/-- The formula evaluates the ground code of an actual name to precisely that
name, not merely to one chosen certificate's output. -/
theorem evaluates_generic_nameCode (x y : bSet β) :
    evaluatesValue genericFilterName (check (nameCode x)) y = y =ᴮ x := by
  rw [evaluates_check_value genericFilterName y (nameCode x) genericFilterName_subset_carrier]
  have he := evalCode_generic_nameCode x
  exact le_antisymm (bv_trans le_rfl (le_top.trans he))
    (bv_trans le_rfl (le_top.trans (bv_symm he)))

/-- The canonical generic presentation generates every Boolean-valued set from
a ground set code. This is a value using the actual original-ground predicate. -/
theorem genericFilterName_generates :
    (⊤ : β) ≤ ⨅ x : bSet β, ⨆ c : bSet β,
      GroundPredicate.value c ⊓ evaluatesValue genericFilterName c x := by
  apply le_iInf
  intro x
  apply le_iSup_of_le (check (nameCode x))
  apply le_inf
  · rw [GroundPredicate.value_check]
  · exact actual_name_has_evaluation_certificate x

open Fol Erdos501.FOL Scotts.FOL.NameEvaluation

/-- The exact-value theorem is for the translation of the displayed first-order
formula, with every certificate quantifier interpreted inside the Boolean universe. -/
theorem evaluatesFormula_generic_nameCode (x y : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons y (.cons (check (nameCode x)) (.cons genericFilterName .nil)))
      (tr evaluatesFormula) .nil = y =ᴮ x := by
  rw [evaluatesFormula_realize]
  exact evaluates_generic_nameCode x y

end Scotts.Forcing.EvaluationCertificates
end Mod_Scotts_Forcing_EvaluationUniqueness

section Mod_Scotts_Cohen_GenericReal
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Ground-cover genericity of a real gives an actual complete Boolean
homomorphism from the one-Cohen algebra. The membership map is defined by
evaluating ground finite-pattern open codes at the real. Preservation of finite
meets and generators is proved directly from the patterns; meeting covers then
gives complements and arbitrary joins. -/

namespace Scotts.Cohen.OpenReading

open Set bSet Scotts.Forcing
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def bitPattern (b : ℕ → β) (p : Condition ℕ) : β :=
  p.positive.inf b ⊓ p.negative.inf (fun n => (b n)ᶜ)

theorem patternValue_eq_bitPattern (p : Condition ℕ) (r : bSet β) :
    patternValue (check (finiteCode p.positive)) (check (finiteCode p.negative)) r =
      bitPattern (nameBits r) p := by
  simp only [patternValue_check, bitPattern, Finset.inf_eq_iInf, iInf_subtype]

theorem bitPattern_le_pos (b : ℕ → β) (p : Condition ℕ) {n : ℕ}
    (hn : n ∈ p.positive) : bitPattern b p ≤ b n :=
  inf_le_left.trans (Finset.inf_le hn)

theorem bitPattern_le_neg (b : ℕ → β) (p : Condition ℕ) {n : ℕ}
    (hn : n ∈ p.negative) : bitPattern b p ≤ (b n)ᶜ :=
  inf_le_right.trans (Finset.inf_le hn)

/-- Two patterns either conflict or have the union pattern as a common
strengthening with exactly their conjunction as truth value. -/
theorem bitPattern_inf (b : ℕ → β) (p q : Condition ℕ) :
    bitPattern b p ⊓ bitPattern b q = ⊥ ∨
      ∃ u : Condition ℕ, u.value ≤ p.value ∧ u.value ≤ q.value ∧
        bitPattern b p ⊓ bitPattern b q = bitPattern b u := by
  classical
  by_cases hd : Disjoint (p.positive ∪ q.positive) (p.negative ∪ q.negative)
  · right
    let u : Condition ℕ := ⟨p.positive ∪ q.positive, p.negative ∪ q.negative, hd⟩
    refine ⟨u, ?_, ?_, ?_⟩
    · intro x hx
      exact ⟨fun n hn => hx.1 (Finset.mem_union_left _ hn),
        fun n hn => hx.2 (Finset.mem_union_left _ hn)⟩
    · intro x hx
      exact ⟨fun n hn => hx.1 (Finset.mem_union_right _ hn),
        fun n hn => hx.2 (Finset.mem_union_right _ hn)⟩
    · simp only [bitPattern, u, Finset.inf_union, inf_assoc, inf_left_comm, inf_comm]
  · left
    obtain ⟨n, hp, hn⟩ := Finset.not_disjoint_iff.mp hd
    have hpos : bitPattern b p ⊓ bitPattern b q ≤ b n := by
      rcases Finset.mem_union.mp hp with hp | hp
      · exact inf_le_left.trans (bitPattern_le_pos b p hp)
      · exact inf_le_right.trans (bitPattern_le_pos b q hp)
    have hneg : bitPattern b p ⊓ bitPattern b q ≤ (b n)ᶜ := by
      rcases Finset.mem_union.mp hn with hn | hn
      · exact inf_le_left.trans (bitPattern_le_neg b p hn)
      · exact inf_le_right.trans (bitPattern_le_neg b q hn)
    exact le_antisymm ((le_inf hpos hneg).trans_eq (inf_compl_eq_bot)) bot_le

noncomputable def patternReading (b : ℕ → β) (a : Algebra ℕ) : β :=
  ⨆ p : {p : Condition ℕ // p.value ≤ a}, bitPattern b p.val

theorem patternReading_mono (b : ℕ → β) : Monotone (patternReading b) := by
  intro a c hac
  apply iSup_le
  intro p
  exact le_iSup_of_le ⟨p.val, p.property.trans hac⟩ le_rfl

theorem patternReading_inf (b : ℕ → β) (a c : Algebra ℕ) :
    patternReading b (a ⊓ c) = patternReading b a ⊓ patternReading b c := by
  apply le_antisymm
  · exact le_inf (patternReading_mono b inf_le_left) (patternReading_mono b inf_le_right)
  · change (⨆ p : {p : Condition ℕ // p.value ≤ a}, bitPattern b p.val) ⊓
      (⨆ q : {q : Condition ℕ // q.value ≤ c}, bitPattern b q.val) ≤ _
    rw [iSup_inf_eq]
    apply iSup_le
    intro p
    rw [inf_iSup_eq]
    apply iSup_le
    intro q
    rcases bitPattern_inf b p.val q.val with hz | ⟨u, hup, huq, he⟩
    · rw [hz]
      exact bot_le
    · rw [he]
      exact le_iSup_of_le ⟨u, le_inf (hup.trans p.property) (huq.trans q.property)⟩ le_rfl

theorem patternReading_bot (b : ℕ → β) : patternReading b ⊥ = ⊥ := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro p
  exact False.elim (not_le_of_gt p.val.value_pos p.property)

theorem patternReading_top (b : ℕ → β) : patternReading b ⊤ = ⊤ := by
  apply top_unique
  let p : Condition ℕ := ⟨∅, ∅, Finset.disjoint_empty_left _⟩
  have hp : bitPattern b p = ⊤ := by simp [bitPattern, p]
  rw [← hp]
  exact le_iSup_of_le ⟨p, le_top⟩ le_rfl

theorem openValue_eq_patternReading (r : bSet β) (a : Algebra ℕ) :
    openValue (check (openCode a)) r = patternReading (nameBits r) a := by
  rw [openValue_check]
  simp only [patternValue_eq_bitPattern, patternReading]

theorem patternReading_coordinateBit (b : ℕ → β) (n : ℕ) :
    patternReading b (coordinateBit n) = b n := by
  classical
  apply le_antisymm
  · apply iSup_le
    intro p
    have hp : (↑p.val.positive : Set ℕ) ∈ p.val.cylinder :=
      ⟨Set.Subset.rfl, fun k hk hkpos => Finset.disjoint_left.mp p.val.disjoint hkpos hk⟩
    have hn : n ∈ p.val.positive := p.property hp
    exact bitPattern_le_pos b p.val hn
  · let p : Condition ℕ := ⟨{n}, ∅, Finset.disjoint_empty_right _⟩
    have hp : p.value ≤ coordinateBit n := by
      intro x hx
      exact hx.1 (Finset.mem_singleton_self n)
    have he : bitPattern b p = b n := by simp [bitPattern, p]
    rw [← he]
    exact le_iSup_of_le ⟨p, hp⟩ le_rfl

/-- The semantic ground-cover condition, expressed using actual internal
readings of open codes. No complete homomorphism is assumed in this definition. -/
def MeetsGroundCohenCovers (r : bSet β) : Prop :=
  ∀ D : Set (Algebra ℕ), sSup D = ⊤ →
    (⨆ a : D, openValue (check (openCode a.val)) r) = ⊤

theorem patternReading_compl_of_covers (r : bSet β) (hr : MeetsGroundCohenCovers r)
    (a : Algebra ℕ) :
    patternReading (nameBits r) aᶜ = (patternReading (nameBits r) a)ᶜ := by
  let j := patternReading (nameBits r)
  have hd : Disjoint (j aᶜ) (j a) := by
    apply disjoint_iff.mpr
    change patternReading (nameBits r) aᶜ ⊓ patternReading (nameBits r) a = ⊥
    rw [← patternReading_inf, compl_inf_eq_bot, patternReading_bot]
  have hc : (⊤ : β) ≤ j aᶜ ⊔ j a := by
    have he := hr {aᶜ, a} (by simp)
    simp only [openValue_eq_patternReading] at he
    rw [← he]
    apply iSup_le
    intro c
    rcases c.property with h | h
    · rw [h]
      exact le_sup_left
    · rw [Set.mem_singleton_iff.mp h]
      exact le_sup_right
  exact IsCompl.eq_compl ⟨hd, codisjoint_iff.mpr (top_unique hc)⟩

/-- Cover-genericity constructs the complete Boolean homomorphism determined
by the actual bits of the real. -/
noncomputable def genericRealHom (r : bSet β) (hr : MeetsGroundCohenCovers r) :
    CompleteLatticeHom (Algebra ℕ) β :=
  completeHomOfMeetsCovers (patternReading (nameBits r))
    (patternReading_inf (nameBits r)) (patternReading_compl_of_covers r hr)
    (fun D hD => by simpa only [openValue_eq_patternReading] using hr D hD)

theorem genericRealHom_apply (r : bSet β) (hr : MeetsGroundCohenCovers r) (a : Algebra ℕ) :
    genericRealHom r hr a = openValue (check (openCode a)) r :=
  (openValue_eq_patternReading r a).symm

theorem genericRealHom_coordinateBit (r : bSet β) (hr : MeetsGroundCohenCovers r) (n : ℕ) :
    genericRealHom r hr (coordinateBit n) = nameBits r n :=
  patternReading_coordinateBit (nameBits r) n

/-- Conversely, the bits of any complete-homomorphism presentation meet every
ground cover. This identifies precisely the semantic genericity condition used
here and supplies both directions of the reading interface. -/
theorem meetsGroundCohenCovers_iff (r : bSet β) :
    MeetsGroundCohenCovers r ↔ ∃ j : CompleteLatticeHom (Algebra ℕ) β,
      ∀ n, nameBits r n = j (coordinateBit n) := by
  constructor
  · intro hr
    exact ⟨genericRealHom r hr, fun n => (genericRealHom_coordinateBit r hr n).symm⟩
  · rintro ⟨j, hj⟩ D hD
    simp only [openValue_of_hom_bits j r hj, ← map_iSup]
    have h : (⨆ a : D, a.val) = (⊤ : Algebra ℕ) := by
      simpa only [sSup_eq_iSup, iSup_subtype] using hD
    rw [h, map_top]

end Scotts.Cohen.OpenReading
end Mod_Scotts_Cohen_GenericReal

section Mod_Scotts_Forcing_GenericPresentationFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Literal genericity uses fixed ground set parameters. The predense catalogue
contains exactly ground families, with no claim that it is the extension's full
powerset. Its Boolean semantics imply all genericity laws used by descent. -/

namespace Scotts.Forcing.GenericPresentationFormula

open bSet Lattice
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def meetTable (β : Type) [NontrivialCompleteBooleanAlgebra β] : PSet :=
  .mk (β × β) (fun ab => PSet.pSet_pair
    (PSet.pSet_pair (coefficientCode ab.1) (coefficientCode ab.2))
    (coefficientCode (ab.1 ⊓ ab.2)))

noncomputable def complTable (β : Type) [NontrivialCompleteBooleanAlgebra β] : PSet :=
  .mk β (fun b => PSet.pSet_pair (coefficientCode b) (coefficientCode bᶜ))

noncomputable def coverCode (D : Set β) : PSet := .mk D (fun b => coefficientCode b.val)

noncomputable def coverTable (β : Type) [NontrivialCompleteBooleanAlgebra β] : PSet :=
  .mk {D : Set β // sSup D = ⊤} (fun D => coverCode D.val)

noncomputable def meetValue (H M : bSet β) : β :=
  ⨅ a : bSet β, ⨅ b : bSet β, ⨅ c : bSet β,
    imp (pair (pair a b) c ∈ᴮ M) (_root_.biimp (c ∈ᴮ H) ((a ∈ᴮ H) ⊓ (b ∈ᴮ H)))

noncomputable def complValue (H C : bSet β) : β :=
  ⨅ a : bSet β, ⨅ b : bSet β,
    imp (pair a b ∈ᴮ C) (_root_.biimp (b ∈ᴮ H) (a ∈ᴮ H)ᶜ)

noncomputable def coverValue (H D : bSet β) : β :=
  ⨅ d : bSet β, imp (d ∈ᴮ D) (⨆ b : bSet β, (b ∈ᴮ d) ⊓ (b ∈ᴮ H))

noncomputable def value (H B M C D : bSet β) : β :=
  (H ⊆ᴮ B) ⊓ (meetValue H M ⊓ (complValue H C ⊓ coverValue H D))

section Formula

open Fol Erdos501.FOL Scotts.FOL.GenericPresentation

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem formula_realize (H B M C D : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons D (.cons C (.cons M (.cons B (.cons H .nil)))))
      (tr genericPresentationFormula) .nil = value H B M C D := by
  simp only [genericPresentationFormula, genericPresentationF, subsetF, app2F, appF,
    allIn, exIn, allF, exF, andF, impF, iffF, notF, memF, varT, pairT,
    tr_inf, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_biimp,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  rw [value, subset_unfold']
  rfl

end Formula

private theorem eq_of_top_le_biimp {a b : β} (h : (⊤ : β) ≤ _root_.biimp a b) : a = b :=
  le_antisymm ((bv_biimp_iff.mp h le_top).mp le_rfl)
    ((bv_biimp_iff.mp h le_top).mpr le_rfl)

theorem meet_entry (a b : β) :
    (⊤ : β) ≤ pair (pair (check (coefficientCode a)) (check (coefficientCode b)))
      (check (coefficientCode (a ⊓ b))) ∈ᴮ check (meetTable β) := by
  have hm : (⊤ : β) ≤ check ((meetTable β).Func (a, b)) ∈ᴮ check (meetTable β) :=
    check_mem (PSet.func_mem _ _)
  exact mem_congr (bv_trans check_pset_pair (pair_congr check_pset_pair bv_refl)) bv_refl hm

theorem compl_entry (a : β) :
    (⊤ : β) ≤ pair (check (coefficientCode a)) (check (coefficientCode aᶜ)) ∈ᴮ
      check (complTable β) :=
  mem_congr check_pset_pair bv_refl (check_mem (PSet.func_mem (complTable β) a))

/-- The first-order formula entails every finite law and every ground-cover
condition required by the proved same-extension theorem. -/
theorem isGenericPresentation_of_value (H : bSet β)
    (h : (⊤ : β) ≤ value H (check (coefficientCarrier β))
      (check (meetTable β)) (check (complTable β)) (check (coverTable β))) :
    IsGenericPresentation H := by
  refine ⟨h.trans inf_le_left, ?_, ?_, ?_⟩
  · intro a b
    have hm := (h.trans inf_le_right).trans inf_le_left
    have hh := ((hm.trans (iInf_le _ (check (coefficientCode a)))).trans
      (iInf_le _ (check (coefficientCode b)))).trans
      (iInf_le _ (check (coefficientCode (a ⊓ b))))
    exact eq_of_top_le_biimp (bv_imp_iff.mp hh le_rfl (meet_entry a b))
  · intro a
    have hm := ((h.trans inf_le_right).trans inf_le_right).trans inf_le_left
    have hh := (hm.trans (iInf_le _ (check (coefficientCode a)))).trans
      (iInf_le _ (check (coefficientCode aᶜ)))
    exact eq_of_top_le_biimp (bv_imp_iff.mp hh le_rfl (compl_entry a))
  · intro D hD
    have hm := ((h.trans inf_le_right).trans inf_le_right).trans inf_le_right
    have hh := hm.trans (iInf_le _ (check (coverCode D)))
    have he : (⊤ : β) ≤ check (coverCode D) ∈ᴮ check (coverTable β) :=
      check_mem (PSet.func_mem (coverTable β) ⟨D, hD⟩)
    have hx := bv_imp_iff.mp hh le_rfl he
    rw [← bounded_exists (h_congr := fun _ _ => subst_congr_mem_left)] at hx
    change (⊤ : β) ≤ ⨆ b : D, (⊤ : β) ⊓ (check (coefficientCode b.val) ∈ᴮ H) at hx
    exact top_unique (by simpa only [top_inf_eq] using hx)

end Scotts.Forcing.GenericPresentationFormula
end Mod_Scotts_Forcing_GenericPresentationFormula

section Mod_Scotts_Forcing_SameExtension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Same-extension reconstruction in actual Boolean semantics. If another
generic-filter presentation reconstructs the canonical generic filter, it is
locally an automorphic presentation. Consequently an arbitrary-rank invariant
name has the same value when evaluated using either presentation. This is
definability descent, not a claim that invariant names belong to the ground. -/

namespace Scotts.Forcing

open bSet
open scoped Flypitch

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

theorem eq_of_coefficient_membership_agreement (H K : bSet β) (p : β)
    (hH : p ≤ H ⊆ᴮ check (coefficientCarrier β))
    (hK : p ≤ K ⊆ᴮ check (coefficientCarrier β))
    (he : ∀ b : β, p ⊓ (check (coefficientCode b) ∈ᴮ H) =
      p ⊓ (check (coefficientCode b) ∈ᴮ K)) : p ≤ H =ᴮ K := by
  have hsub : ∀ X Y : bSet β,
      p ≤ X ⊆ᴮ check (coefficientCarrier β) →
      (∀ b : β, p ⊓ (check (coefficientCode b) ∈ᴮ X) =
        p ⊓ (check (coefficientCode b) ∈ᴮ Y)) → p ≤ X ⊆ᴮ Y := by
    intro X Y hX hXY
    rw [subset_unfold']
    apply le_iInf
    intro z
    rw [← deduction]
    apply FiniteCheck.le_of_locally_le
    intro Γ hΓ hΓz
    have hmem : Γ ≤ z ∈ᴮ check (coefficientCarrier β) :=
      mem_of_mem_subset ((hΓz.trans inf_le_left).trans hX) (hΓz.trans inf_le_right)
    obtain ⟨b, Δ, hΔ, hΔΓ, hz⟩ := eq_check_of_mem_check hΓ hmem
    have hΔp : Δ ≤ p := hΔΓ.trans (hΓz.trans inf_le_left)
    have hΔX : Δ ≤ check (coefficientCode b) ∈ᴮ X :=
      mem_congr hz bv_refl (hΔΓ.trans (hΓz.trans inf_le_right))
    have hΔY : Δ ≤ check (coefficientCode b) ∈ᴮ Y := by
      exact ((le_inf hΔp hΔX).trans (hXY b).le).trans inf_le_right
    exact ⟨Δ, hΔ, hΔΓ, mem_congr (bv_symm hz) bv_refl hΔY⟩
  exact subset_ext (hsub H K hH he) (hsub K H hK (fun b => (he b).symm))

theorem mapName_genericFilterName_subset_carrier (σ : β ≃o β) :
    (⊤ : β) ≤ mapName σ genericFilterName ⊆ᴮ check (coefficientCarrier β) := by
  have hh := σ.monotone (genericFilterName_subset_carrier (β := β))
  simpa only [map_top, ← mapName_subset, mapName_check] using hh

theorem code_mem_mapped_genericFilterName (σ : β ≃o β) (b : β) :
    check (coefficientCode b) ∈ᴮ mapName σ genericFilterName = σ b := by
  simpa only [mapName_check, code_mem_genericFilterName] using
    mapName_mem σ (check (coefficientCode b)) genericFilterName

/-- Recovering the original generic filter from a ground code at `H` produces
an actual full automorphism on a nonzero stronger Boolean condition. -/
theorem exists_local_automorphic_generic_of_reconstruction
    (H : bSet β) (hH : IsGenericPresentation H) (c : PSet.{u})
    (p : β) (hp : ⊥ < p) (hc : p ≤ evalCode H c =ᴮ genericFilterName) :
    ∃ q : β, ⊥ < q ∧ q ≤ p ∧ ∃ σ : β ≃o β,
      q ≤ H =ᴮ mapName σ genericFilterName := by
  let j := genericPresentationHom H hH
  obtain ⟨q, hq, hqp, σ, hσ⟩ := exists_local_auto_of_local_surjective j p (ne_of_gt hp)
    (local_surjective_of_evaluation_reconstruction j H (fun _ => rfl) c p hc)
  refine ⟨q, bot_lt_iff_ne_bot.mpr hq, hqp, σ, ?_⟩
  apply eq_of_coefficient_membership_agreement H (mapName σ genericFilterName) q
    (le_top.trans hH.1) (le_top.trans (mapName_genericFilterName_subset_carrier σ))
  intro b
  rw [code_mem_mapped_genericFilterName]
  exact hσ b

theorem reconstruction_le_automorphic_generic_orbit
    (H : bSet β) (hH : IsGenericPresentation H) (c : PSet.{u}) (p : β)
    (hc : p ≤ evalCode H c =ᴮ genericFilterName) :
    p ≤ ⨆ σ : β ≃o β, H =ᴮ mapName σ genericFilterName := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓp
  obtain ⟨Δ, hΔ, hΔΓ, σ, hσ⟩ :=
    exists_local_automorphic_generic_of_reconstruction H hH c Γ hΓ (hΓp.trans hc)
  exact ⟨Δ, hΔ, hΔΓ, le_iSup_of_le σ hσ⟩

/-- An arbitrary-rank name invariant under all full Boolean automorphisms
evaluates identically at any generic presentation recovering the original one. -/
theorem invariant_evaluation_eq_of_generic_reconstruction
    (x : bSet β) (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (hH : IsGenericPresentation H) (c : PSet.{u}) (p : β)
    (hc : p ≤ evalCode H c =ᴮ genericFilterName) :
    p ≤ evalCode H (nameCode x) =ᴮ x := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓp
  obtain ⟨Δ, hΔ, hΔΓ, σ, hσ⟩ :=
    exists_local_automorphic_generic_of_reconstruction H hH c Γ hΓ (hΓp.trans hc)
  have h₁ := evalCode_filter_congr H (mapName σ genericFilterName) (nameCode x) hσ
  have h₂ : Δ ≤ evalCode (mapName σ genericFilterName) (nameCode x) =ᴮ mapName σ x :=
    le_top.trans (evalCode_mapped_generic σ x)
  have h₃ : Δ ≤ mapName σ x =ᴮ x := le_top.trans (hx σ)
  exact ⟨Δ, hΔ, hΔΓ, bv_trans h₁ (bv_trans h₂ h₃)⟩

/-- The recovering code may vary with the generic; Boolean existence of a
ground recovering code suffices for the same-extension conclusion. -/
theorem invariant_evaluation_eq_of_generic_generation
    (x : bSet β) (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (hH : IsGenericPresentation H) (p : β)
    (hc : p ≤ ⨆ c : PSet.{u}, evalCode H c =ᴮ genericFilterName) :
    p ≤ evalCode H (nameCode x) =ᴮ x := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓp
  obtain ⟨c, hpos⟩ := nonzero_inf_of_nonzero_le_supr hΓ (hΓp.trans hc)
  exact ⟨Γ ⊓ (evalCode H c =ᴮ genericFilterName), hpos, inf_le_left,
    invariant_evaluation_eq_of_generic_reconstruction x hx H hH c _ inf_le_right⟩

end Scotts.Forcing
end Mod_Scotts_Forcing_SameExtension

section Mod_Scotts_Forcing_GroundReflectionStage
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Witness-closed rank levels for the expanded language

An omega iteration of the explicitly bounded witness operation yields a rank
whose restricted existential quantifiers have the same Boolean value as the
unrestricted ones, whenever their finitely many parameters belong to that rank.
All formula and parameter catalogues are genuinely small in the name universe.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem mem_stage_iSup {ι : Type*} [Small.{0} ι] (f : ι → Ordinal) (x : bSet β) :
    (x ∈ᴮ RankHierarchy.stage (⨆ i, f i)) =
      ⨆ i, x ∈ᴮ RankHierarchy.stage (f i) := by
  apply le_antisymm
  · rw [RankHierarchy.mem_stage]
    apply iSup_le
    intro γ
    obtain ⟨i, hi⟩ := Ordinal.lt_iSup_iff.mp γ.property
    exact le_iSup_of_le i (RankHierarchy.mem_stage_of_subset hi le_rfl)
  · apply iSup_le
    intro i
    exact mem_of_mem_subset
      (le_top.trans (RankHierarchy.subset_stage_of_le (Ordinal.le_iSup f i))) le_rfl

theorem local_stage_tuple (f : ℕ → Ordinal) (hf : Monotone f) :
    ∀ {n} (v : DVec (bSet β) n) {Γ : β}, ⊥ < Γ →
      (∀ i : Fin n, Γ ≤ v.nth i.val i.isLt ∈ᴮ RankHierarchy.stage (⨆ k, f k)) →
      ∃ (Δ : β) (k : ℕ), ⊥ < Δ ∧ Δ ≤ Γ ∧
        ∀ i : Fin n, Δ ≤ v.nth i.val i.isLt ∈ᴮ RankHierarchy.stage (f k)
  | 0, .nil, Γ, hΓ, _ => ⟨Γ, 0, hΓ, le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, .cons x v, Γ, hΓ, hm => by
      have hx : Γ ≤ x ∈ᴮ RankHierarchy.stage (⨆ k, f k) := hm 0
      rw [mem_stage_iSup] at hx
      obtain ⟨k, hk⟩ := nonzero_inf_of_nonzero_le_supr hΓ hx
      obtain ⟨Δ, j, hΔ, hle, hj⟩ := local_stage_tuple f hf v hk
        (fun i => inf_le_left.trans (hm i.succ))
      refine ⟨Δ, max k j, hΔ, hle.trans inf_le_left, ?_⟩
      intro i
      refine Fin.cases ?_ (fun l => ?_) i
      · exact mem_of_mem_subset
          (le_top.trans (RankHierarchy.subset_stage_of_le (hf (le_max_left _ _))))
          (hle.trans inf_le_right)
      · exact mem_of_mem_subset
          (le_top.trans (RankHierarchy.subset_stage_of_le (hf (le_max_right _ _)))) (hj l)

noncomputable def witnessSequence (α : Ordinal) : ℕ → Ordinal
  | 0 => α
  | n + 1 => witnessStep (β := β) (witnessSequence α n)

theorem witnessSequence_strictMono (α : Ordinal) :
    StrictMono (witnessSequence (β := β) α) := by
  apply strictMono_nat_of_lt_succ
  intro n
  exact lt_witnessStep (witnessSequence α n)

noncomputable def reflectionOrdinal (α : Ordinal) : Ordinal :=
  ⨆ n, witnessSequence (β := β) α n

theorem lt_reflectionOrdinal (α : Ordinal) : α < reflectionOrdinal (β := β) α :=
  (lt_witnessStep α).trans_le (Ordinal.le_iSup (witnessSequence (β := β) α) 1)

/-- A genuine witness closure property, for every actual expanded formula. -/
theorem reflectionOrdinal_exists (α : Ordinal) {n}
    (φ : bounded_formula language (n + 1)) (v : DVec (bSet β) n) :
    (⨅ i : Fin n, v.nth i.val i.isLt ∈ᴮ RankHierarchy.stage (reflectionOrdinal (β := β) α)) ⊓
        (⨆ x : bSet β, realize φ (.cons x v)) ≤
      ⨆ x : bSet β, (x ∈ᴮ RankHierarchy.stage (reflectionOrdinal (β := β) α)) ⊓
        realize φ (.cons x v) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hΓle
  obtain ⟨Δ, k, hΔ, hΔΓ, hm⟩ :=
    local_stage_tuple (witnessSequence α) (witnessSequence_strictMono α).monotone v hΓ
      (fun i => (hΓle.trans inf_le_left).trans (iInf_le _ i))
  refine ⟨Δ, hΔ, hΔΓ, ?_⟩
  apply le_trans ((le_inf (le_iInf hm) (hΔΓ.trans (hΓle.trans inf_le_right))).trans
    (witnessStep_exists (witnessSequence α k) φ v))
  apply iSup_le
  intro x
  apply le_iSup_of_le x
  apply inf_le_inf_right
  exact mem_of_mem_subset
    (le_top.trans (RankHierarchy.subset_stage_of_le
      (Ordinal.le_iSup (witnessSequence (β := β) α) (k + 1)))) le_rfl

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundReflectionStage


