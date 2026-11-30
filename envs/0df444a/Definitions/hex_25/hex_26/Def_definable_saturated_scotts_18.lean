-- Prove2me | Definitions.hex_25.hex_26.Def_definable_saturated_scotts_18
-- name    : definable_saturated_scotts_18
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:30:19.779457+00:00
-- url     : https://prove2.me/theorems/252672b2-0835-5e67-82d9-c861ffb83f1a
-- title:
--   Definable saturated arithmetic: forcing and category library (part 18)
-- statement:
--   Part 18 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.FunctionPredicates, Scotts.Forcing.ArithmeticOperations, Scotts.Forcing.SyntaxDecomposition, Scotts.Cohen.RelativeIntertwinerLimits, Scotts.Cohen.GenericConstruction, Scotts.Cohen.GenericRequirementSupport, Scotts.Cohen.RelativeGenericRequirements, Scotts.Cohen.RequirementCounting, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_91.hex_c1.Def_definable_saturated_scotts_17
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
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
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Constructions.SumProd
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Forcing_FunctionPredicates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Exact Boolean comparison of the manuscript's set-graph predicates with
Flypitch's actual function and injection predicates. -/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Forcing.FunctionPredicates

set_option backward.isDefEq.respectTransparency false

open AssignmentLocalization
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem is_function_le_assignmentValue (D A f : bSet β) :
    is_function D A f ≤ assignmentValue D A f := by
  apply le_inf
  · apply le_iInf; intro x; rw [← _root_.deduction]
    let Γ := is_function D A f ⊓ (x ∈ᴮ D)
    have hf : Γ ≤ is_function D A f := inf_le_left
    let y := function_eval hf x (show Γ ≤ x ∈ᴮ D from inf_le_right)
    have hym : Γ ≤ y ∈ᴮ A := function_eval_mem_codomain
    have hyp : Γ ≤ pair x y ∈ᴮ f := function_eval_pair_mem
    apply le_iSup_of_le y
    refine le_inf hym (le_inf hyp ?_)
    apply le_iInf; intro z; rw [← _root_.deduction]
    exact eq_of_is_function_of_eq (inf_le_left.trans hf) bv_refl inf_le_right
      (inf_le_left.trans hyp)
  · apply le_iInf; intro z; rw [← _root_.deduction]
    have hp : is_function D A f ⊓ (z ∈ᴮ f) ≤ z ∈ᴮ prod D A :=
      mem_of_mem_subset (subset_prod_of_is_function inf_le_left) inf_le_right
    obtain ⟨x, hx, y, hy, he⟩ := mem_prod_iff₂.mp hp
    exact le_iSup_of_le x (le_inf hx (le_iSup_of_le y (le_inf hy he)))

theorem assignmentValue_eq_is_function (D A f : bSet β) :
    assignmentValue D A f = is_function D A f :=
  le_antisymm (assignmentValue_le_is_function D A f) (is_function_le_assignmentValue D A f)

noncomputable def injectiveValue (D f : bSet β) : β :=
  ⨅ x : bSet β, imp (x ∈ᴮ D) (⨅ y : bSet β, imp (y ∈ᴮ D)
    (⨅ z : bSet β, imp (pair x z ∈ᴮ f) (imp (pair y z ∈ᴮ f) (x =ᴮ y))))

theorem eq_of_injectiveValue {D f x y z : bSet β} {Γ : β}
    (hi : Γ ≤ injectiveValue D f) (hx : Γ ≤ x ∈ᴮ D) (hy : Γ ≤ y ∈ᴮ D)
    (hp : Γ ≤ pair x z ∈ᴮ f) (hq : Γ ≤ pair y z ∈ᴮ f) : Γ ≤ x =ᴮ y := by
  have h₁ := (le_inf (hi.trans (iInf_le _ x)) hx).trans bv_imp_elim
  have h₂ := (le_inf (h₁.trans (iInf_le _ y)) hy).trans bv_imp_elim
  have h₃ := (le_inf (h₂.trans (iInf_le _ z)) hp).trans bv_imp_elim
  exact (le_inf h₃ hq).trans bv_imp_elim

theorem is_inj_le_injectiveValue (D f : bSet β) : is_inj f ≤ injectiveValue D f := by
  apply le_iInf; intro x; rw [← _root_.deduction]
  apply le_iInf; intro y; rw [← _root_.deduction]
  apply le_iInf; intro z; rw [← _root_.deduction, ← _root_.deduction]
  exact eq_of_is_inj_of_eq
    (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left))) bv_refl
    (inf_le_left.trans inf_le_right) inf_le_right

theorem is_inj_of_injectiveValue {D A f : bSet β} {Γ : β}
    (hf : Γ ≤ is_function D A f) (hi : Γ ≤ injectiveValue D f) : Γ ≤ is_inj f := by
  apply le_iInf; intro x
  apply le_iInf; intro y
  apply le_iInf; intro z
  apply le_iInf; intro w
  rw [← _root_.deduction]
  have hΓ : Γ ⊓ (pair x z ∈ᴮ f ⊓ pair y w ∈ᴮ f ⊓ (z =ᴮ w)) ≤ Γ := inf_le_left
  have hp : Γ ⊓ (pair x z ∈ᴮ f ⊓ pair y w ∈ᴮ f ⊓ (z =ᴮ w)) ≤ pair x z ∈ᴮ f :=
    inf_le_right.trans (inf_le_left.trans inf_le_left)
  have hq : Γ ⊓ (pair x z ∈ᴮ f ⊓ pair y w ∈ᴮ f ⊓ (z =ᴮ w)) ≤ pair y w ∈ᴮ f :=
    inf_le_right.trans (inf_le_left.trans inf_le_right)
  have he : Γ ⊓ (pair x z ∈ᴮ f ⊓ pair y w ∈ᴮ f ⊓ (z =ᴮ w)) ≤ z =ᴮ w :=
    inf_le_right.trans inf_le_right
  apply eq_of_injectiveValue (hΓ.trans hi)
    (mem_domain_of_is_function hp (hΓ.trans hf))
    (mem_domain_of_is_function hq (hΓ.trans hf)) hp
  exact bv_rw' he (ϕ := fun t => pair y t ∈ᴮ f)
    (h_congr := B_ext_pair_mem_right) (H_new := hq)

theorem injectionValue_eq (D A f : bSet β) :
    assignmentValue D A f ⊓ injectiveValue D f = is_injective_function D A f := by
  rw [assignmentValue_eq_is_function]
  apply le_antisymm
  · exact le_inf inf_le_left (is_inj_of_injectiveValue inf_le_left inf_le_right)
  · exact inf_le_inf_left _ (is_inj_le_injectiveValue D f)

open Scotts.FOL.SetCardinality Scotts.FOL.Satisfaction

def injectionFormula : L.BoundedFormula Empty 3 := injectionF (varT 0) (varT 1) (varT 2) 3
def bijectionFormula : L.BoundedFormula Empty 3 := bijectionF (varT 0) (varT 1) (varT 2) 3

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem injectionFormula_realize (D A f : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons f (.cons A (.cons D .nil)))
      (tr injectionFormula) .nil = is_injective_function D A f := by
  rw [← injectionValue_eq]
  simp only [injectionFormula, injectionF, injectiveF, assignmentF, isFunF, appF,
    allIn, exIn, allF, exF, andF, impF, memF, eqF, varT, pairT,
    tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem bijectionFormula_realize (D A f : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons f (.cons A (.cons D .nil)))
      (tr bijectionFormula) .nil = is_injective_function D A f ⊓ is_surj D A f := by
  simp only [bijectionFormula, bijectionF, andF, tr_inf, boolean_realize_bounded_formula_and]
  change boolean_realize_bounded_formula (S := V β) (.cons f (.cons A (.cons D .nil)))
    (tr injectionFormula) .nil ⊓ _ = _
  rw [injectionFormula_realize]
  congr 1
  simp only [ontoF, appF, allIn, exIn, allF, exF, andF, impF, memF, varT, pairT,
    tr_inf, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem countableFormula_realize (A : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons A .nil)
      (tr countableFormula) .nil = injects_into A omega := by
  have he : (⨆ f : bSet β, is_injective_function A omega f) = injects_into A omega :=
    le_antisymm (injects_into_of_injection_into le_rfl) (injection_into_of_injects_into le_rfl)
  rw [← he]
  simp only [countableFormula, exF, tr_ex, boolean_realize_bounded_formula_ex, V_exists]
  apply iSup_congr; intro f
  rw [← injectionValue_eq]
  simp only [injectionF, injectiveF, assignmentF, isFunF, appF,
    allIn, exIn, allF, exF, andF, impF, memF, eqF, varT, omT, pairT,
    tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

theorem sameCardinalityFormula_realize (A B : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons B (.cons A .nil))
      (tr sameCardinalityFormula) .nil =
      ⨆ f : bSet β, is_injective_function A B f ⊓ is_surj A B f := by
  simp only [sameCardinalityFormula, exF, tr_ex, boolean_realize_bounded_formula_ex, V_exists]
  apply iSup_congr; intro f
  exact bijectionFormula_realize A B f

end Scotts.Forcing.FunctionPredicates
end Mod_Scotts_Forcing_FunctionPredicates

section Mod_Scotts_Forcing_ArithmeticOperations
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual Boolean semantics of binary arithmetic operation graphs. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticOperations

open FiniteCheck TupleAssignments

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def triple (x y z : bSet β) : bSet β := pair (pair x y) z

noncomputable def binaryValue (D f : bSet β) : β :=
  (⨅ x : bSet β, imp (x ∈ᴮ D) (⨅ y : bSet β, imp (y ∈ᴮ D)
    (⨆ z : bSet β, (z ∈ᴮ D) ⊓ ((triple x y z ∈ᴮ f) ⊓
      ⨅ w : bSet β, imp (triple x y w ∈ᴮ f) (w =ᴮ z))))) ⊓
  (⨅ t : bSet β, imp (t ∈ᴮ f) (⨆ x : bSet β, (x ∈ᴮ D) ⊓
    ⨆ y : bSet β, (y ∈ᴮ D) ⊓ ⨆ z : bSet β, (z ∈ᴮ D) ⊓ (t =ᴮ triple x y z)))

noncomputable def numeral (n : ℕ) : bSet β := check (PSet.ofNat n)

theorem numeral_mem_omega (n : ℕ) : (⊤ : β) ≤ (numeral n : bSet β) ∈ᴮ omega :=
  mem_check_of_mem (x := PSet.omega) (i := ULift.up n)

/-- A concrete name whose graph consists of the ordinary natural-number operation. -/
noncomputable def operation (op : ℕ → ℕ → ℕ) : bSet β :=
  Scotts.Cohen.familyName (fun mn : ℕ × ℕ =>
    triple (numeral mn.1) (numeral mn.2) (numeral (op mn.1 mn.2)))

theorem mem_operation (op : ℕ → ℕ → ℕ) (t : bSet β) :
    t ∈ᴮ operation op = ⨆ mn : ℕ × ℕ,
      t =ᴮ triple (numeral mn.1) (numeral mn.2) (numeral (op mn.1 mn.2)) :=
  Scotts.Cohen.mem_familyName _ _

theorem operation_value (op : ℕ → ℕ → ℕ) (m n : ℕ) (z : bSet β) :
    triple (numeral m) (numeral n) z ∈ᴮ operation op = z =ᴮ numeral (op m n) := by
  rw [mem_operation]
  apply le_antisymm
  · apply iSup_le
    rintro ⟨i, j⟩
    by_cases hi : m = i
    · subst i
      by_cases hj : n = j
      · subst j
        exact eq_of_eq_pair_right
      · exact (((eq_of_eq_pair_left.trans eq_of_eq_pair_right).trans_eq
          (check_nat_ne hj)).trans bot_le)
    · exact (((eq_of_eq_pair_left.trans eq_of_eq_pair_left).trans_eq
        (check_nat_ne hi)).trans bot_le)
  · exact le_iSup_of_le (m, n) (pair_congr bv_refl le_rfl)

theorem operation_entry (op : ℕ → ℕ → ℕ) (m n : ℕ) :
    (⊤ : β) ≤ triple (numeral m) (numeral n) (numeral (op m n)) ∈ᴮ operation op := by
  rw [operation_value]
  exact bv_refl

/-- Totality, uniqueness and the no-junk condition hold in the actual Boolean universe. -/
theorem operation_binary (op : ℕ → ℕ → ℕ) :
    (⊤ : β) ≤ binaryValue omega (operation op) := by
  apply le_inf
  · apply le_iInf; intro x; rw [← deduction]
    apply le_iInf; intro y; rw [← deduction]
    apply le_of_locally_le
    intro Γ hΓ hle
    obtain ⟨m, Δ₁, h₁, h₁Γ, hx⟩ := eq_check_of_mem_check hΓ
      (hle.trans (inf_le_left.trans inf_le_right))
    obtain ⟨n, Δ, hΔ, hΔ₁, hy⟩ := eq_check_of_mem_check h₁
      (h₁Γ.trans (hle.trans inf_le_right))
    have hxy : Δ ≤ pair x y =ᴮ pair (numeral m.down) (numeral n.down) :=
      pair_congr (hΔ₁.trans hx) hy
    refine ⟨Δ, hΔ, hΔ₁.trans h₁Γ, le_iSup_of_le (numeral (op m.down n.down)) ?_⟩
    apply le_inf (le_top.trans (numeral_mem_omega _))
    apply le_inf
    · exact subst_congr_mem_left' (bv_symm (pair_congr hxy bv_refl))
        (le_top.trans (operation_entry op m.down n.down))
    · apply le_iInf; intro z; rw [← deduction]
      exact (subst_congr_mem_left' (pair_congr (inf_le_left.trans hxy) bv_refl)
        inf_le_right).trans_eq (operation_value op m.down n.down z)
  · apply le_iInf; intro t; rw [← deduction, mem_operation, inf_iSup_eq]
    apply iSup_le
    rintro ⟨m, n⟩
    apply le_iSup_of_le (numeral m)
    apply le_inf (le_top.trans (numeral_mem_omega m))
    apply le_iSup_of_le (numeral n)
    apply le_inf (le_top.trans (numeral_mem_omega n))
    exact le_iSup_of_le (numeral (op m n))
      (le_inf (le_top.trans (numeral_mem_omega _)) inf_le_right)

section Formula

open Fol Erdos501.FOL Scotts.Arithmetic.SetCodes

def binaryOperationFormula : L.BoundedFormula Empty 2 := binaryOperationF (varT 0) (varT 1) 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem binaryOperationFormula_realize (D f : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons f (.cons D .nil))
      (tr binaryOperationFormula) .nil = binaryValue D f := by
  simp only [binaryOperationFormula, binaryOperationF, andF, allIn, exIn, allF, exF,
    impF, memF, eqF, varT, pairT, tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

end Formula

end Scotts.Forcing.ArithmeticOperations
end Mod_Scotts_Forcing_ArithmeticOperations

section Mod_Scotts_Forcing_SyntaxDecomposition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Recognized compound codes locally decompose into their genuine ground subtrees. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.SyntaxDecomposition

open SyntaxGrounding TreeCertificateTruth SatisfactionConstruction FiniteCheck
open Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem tagB_reflect {i j : ℕ} {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ (tagB i : bSet β) =ᴮ tagB j) : i = j := by
  have he : Γ ≤ check (tagP i) =ᴮ check (tagP j) :=
    bv_trans (le_top.trans (bv_symm (tagB_check i)))
      (bv_trans h (le_top.trans (tagB_check j)))
  apply tag_injective
  exact (tagP_mk i).symm.trans ((ZFSet.sound (check_eq_reflect hΓ he)).trans (tagP_mk j))

theorem treeName_mem_catalogue (p : Tree) :
    (⊤ : β) ≤ treeName p ∈ᴮ check catalogue :=
  subst_congr_mem_left' (bv_symm (treeName_check p))
    (mem_check_of_mem (x := catalogue) (i := p))

theorem exists_local_imp (p q : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ binaryB 3 p q ∈ᴮ check catalogue) :
    ∃ (a b : Tree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (Δ ≤ p =ᴮ treeName a) ∧ (Δ ≤ q =ᴮ treeName b) := by
  obtain ⟨r, Δ, hΔ, hle, he⟩ := eq_check_of_mem_check hΓ h
  have hr : Δ ≤ binaryB 3 p q =ᴮ treeName r :=
    bv_trans he (le_top.trans (bv_symm (treeName_check r)))
  cases r with
  | falsum =>
    have ht : (3 : ℕ) = 0 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | equal i j =>
    have ht : (3 : ℕ) = 1 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | mem i j =>
    have ht : (3 : ℕ) = 2 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | all a =>
    have ht : (3 : ℕ) = 4 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | imp a b =>
    exact ⟨a, b, Δ, hΔ, hle,
      (hr.trans eq_of_eq_pair_right).trans eq_of_eq_pair_left,
      (hr.trans eq_of_eq_pair_right).trans eq_of_eq_pair_right⟩

theorem exists_local_all (p : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ allB p ∈ᴮ check catalogue) :
    ∃ (a : Tree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ p =ᴮ treeName a := by
  obtain ⟨r, Δ, hΔ, hle, he⟩ := eq_check_of_mem_check hΓ h
  have hr : Δ ≤ allB p =ᴮ treeName r :=
    bv_trans he (le_top.trans (bv_symm (treeName_check r)))
  cases r with
  | falsum =>
    have ht : (4 : ℕ) = 0 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | equal i j =>
    have ht : (4 : ℕ) = 1 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | mem i j =>
    have ht : (4 : ℕ) = 2 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | imp a b =>
    have ht : (4 : ℕ) = 3 := tagB_reflect hΔ (hr.trans eq_of_eq_pair_left)
    omega
  | all a => exact ⟨a, Δ, hΔ, hle, hr.trans eq_of_eq_pair_right⟩

/-- The ground catalogue satisfies the actual Boolean subformula-closure clauses. -/
theorem catalogue_subformulas :
    (⊤ : β) ≤ SatisfactionClauses.subformulasValue (check catalogue) := by
  apply le_inf
  · apply le_iInf; intro p
    apply le_iInf; intro q
    rw [← deduction]
    apply le_of_locally_le
    intro Γ hΓ hle
    obtain ⟨a, b, Δ, hΔ, hΔΓ, hp, hq⟩ := exists_local_imp p q hΓ (hle.trans inf_le_right)
    exact ⟨Δ, hΔ, hΔΓ, le_inf
      (subst_congr_mem_left' (bv_symm hp) (le_top.trans (treeName_mem_catalogue a)))
      (subst_congr_mem_left' (bv_symm hq) (le_top.trans (treeName_mem_catalogue b)))⟩
  · apply le_iInf; intro p
    rw [← deduction]
    apply le_of_locally_le
    intro Γ hΓ hle
    obtain ⟨a, Δ, hΔ, hΔΓ, hp⟩ := exists_local_all p hΓ (hle.trans inf_le_right)
    exact ⟨Δ, hΔ, hΔΓ,
      subst_congr_mem_left' (bv_symm hp) (le_top.trans (treeName_mem_catalogue a))⟩

end Scotts.Forcing.SyntaxDecomposition
end Mod_Scotts_Forcing_SyntaxDecomposition

section Mod_Scotts_Cohen_RelativeIntertwinerLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Completion of local intertwiners through coordinate envelopes

The stage factors may be arbitrary presented images. On a common positive
left condition, their actions and their coordinate envelopes have ground
readings. The coordinate sandwich limit then intertwines the completed
actions, with the same condition and every stage value retained.
-/

namespace Scotts.Cohen.RelativeIntertwinerLimits

open Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms RelativeCoordinateLimits

variable {I X : Type} [TopologicalSpace X] [Nonempty X] [Uncountable I]
variable {J K : Type*} [SemilatticeSup K] [Nonempty K]

/-- A coherent sandwich of local intertwiners completes to a ground
isomorphism of the common coordinate union, with local readings and actual
intertwining on its entire completion. -/
theorem exists_sandwich_intertwiner
    (g h : J → leftFixer X (Set I)) (a : RegularOpens X) (ha : ⊥ < a)
    (C D : K → PresentedFactor I)
    (hCmono : Monotone (fun k => (C k).carrier))
    (hDmono : Monotone (fun k => (D k).carrier))
    (S : K → Set I) (hS : Monotone S)
    (hCupper : ∀ k, (C k).carrier ⊆ coordinateFactor (S k))
    (hDupper : ∀ k, (D k).carrier ⊆ coordinateFactor (S k))
    (hCcofinal : ∀ k, ∃ l, coordinateFactor (S k) ⊆ (C l).carrier)
    (hDcofinal : ∀ k, ∃ l, coordinateFactor (S k) ⊆ (D l).carrier)
    (p : ∀ k, (C k).carrier ≃o (D k).carrier)
    (hp : ∀ i j (hij : i ≤ j) (b : (C i).carrier),
      (p j ⟨b.val, hCmono hij b.property⟩).val = (p i b).val)
    (c : ∀ k, J → (C k).carrier ≃o (C k).carrier)
    (d : ∀ k, J → (D k).carrier ≃o (D k).carrier)
    (hcread : ∀ k j (b : (C k).carrier),
      leftHom a ⊓ (g j).val (rightHom b.val) = leftHom a ⊓ rightHom (c k j b).val)
    (hdread : ∀ k j (b : (D k).carrier),
      leftHom a ⊓ (h j).val (rightHom b.val) = leftHom a ⊓ rightHom (d k j b).val)
    (hinter : ∀ k j b, p k (c k j b) = d k j (p k b))
    (u v : ∀ k, J → coordinateFactor (S k) ≃o coordinateFactor (S k))
    (huread : ∀ k j (b : coordinateFactor (S k)),
      leftHom a ⊓ (g j).val (rightHom b.val) = leftHom a ⊓ rightHom (u k j b).val)
    (hvread : ∀ k j (b : coordinateFactor (S k)),
      leftHom a ⊓ (h j).val (rightHom b.val) = leftHom a ⊓ rightHom (v k j b).val) :
    ∃ (Φ : coordinateFactor (⋃ k, S k) ≃o coordinateFactor (⋃ k, S k))
      (U V : J → coordinateFactor (⋃ k, S k) ≃o coordinateFactor (⋃ k, S k)),
      (∀ k (b : (C k).carrier) (hb : b.val ∈ coordinateFactor (⋃ k, S k)),
        (Φ ⟨b.val, hb⟩).val = (p k b).val) ∧
      (∀ j (b : coordinateFactor (⋃ k, S k)),
        leftHom a ⊓ (g j).val (rightHom b.val) = leftHom a ⊓ rightHom (U j b).val) ∧
      (∀ j (b : coordinateFactor (⋃ k, S k)),
        leftHom a ⊓ (h j).val (rightHom b.val) = leftHom a ⊓ rightHom (V j b).val) ∧
      ∀ j b, Φ (U j b) = V j (Φ b) := by
  classical
  obtain ⟨Φ, hΦ⟩ := exists_coordinate_sandwich_limit C D hCmono hDmono S S hS hS
    hCupper hDupper hCcofinal hDcofinal p hp
  choose U _ hU using fun j => exists_union_reading (g j) a ha S hS
    (fun k => u k j) (fun k b => huread k j b)
  choose V _ hV using fun j => exists_union_reading (h j) a ha S hS
    (fun k => v k j) (fun k b => hvread k j b)
  let T := ⋃ k, S k
  let w := factorAutoExtension T Φ
  let G := fun j => factorAutoExtension T (U j)
  let H := fun j => factorAutoExtension T (V j)
  have hC (k : K) : (C k).carrier ⊆ coordinateFactor T :=
    fun _ hb => (hCupper k hb).mono (Set.subset_iUnion S k)
  have hD (k : K) : (D k).carrier ⊆ coordinateFactor T :=
    fun _ hb => (hDupper k hb).mono (Set.subset_iUnion S k)
  have hG (k : K) (j : J) (b : (C k).carrier) : G j b.val = (c k j b).val := by
    calc
      G j b.val = (U j ⟨b.val, hC k b.property⟩).val :=
        factorAutoExtension_apply T (U j) ⟨b.val, hC k b.property⟩
      _ = (c k j b).val := cut_right_injective a ha
        ((hU j ⟨b.val, hC k b.property⟩).symm.trans (hcread k j b))
  have hH (k : K) (j : J) (b : (D k).carrier) : H j b.val = (d k j b).val := by
    calc
      H j b.val = (V j ⟨b.val, hD k b.property⟩).val :=
        factorAutoExtension_apply T (V j) ⟨b.val, hD k b.property⟩
      _ = (d k j b).val := cut_right_injective a ha
        ((hV j ⟨b.val, hD k b.property⟩).symm.trans (hdread k j b))
  have hw (k : K) (b : (C k).carrier) : w b.val = (p k b).val :=
    (factorAutoExtension_apply T Φ ⟨b.val, hC k b.property⟩).trans
      (hΦ k b (hC k b.property))
  have heq (j : J) (b : coordinateFactor T) : w (G j b.val) = H j (w b.val) := by
    apply eq_on_coordinateFactor_of_bits T ((G j).trans w) (w.trans (H j)) _ b
    intro i hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    obtain ⟨l, hl⟩ := hCcofinal k
    let b₀ : (C l).carrier := ⟨coordinateBit i, hl (coordinateBit_supported hik)⟩
    change w (G j b₀.val) = H j (w b₀.val)
    rw [hG l j b₀, hw l (c l j b₀), hw l b₀, hH l j (p l b₀)]
    exact congrArg Subtype.val (hinter l j b₀)
  refine ⟨Φ, U, V, hΦ, hU, hV, ?_⟩
  intro j b
  apply Subtype.ext
  have hb := heq j b
  change factorAutoExtension T Φ (factorAutoExtension T (U j) b.val) =
    factorAutoExtension T (V j) (factorAutoExtension T Φ b.val) at hb
  rw [factorAutoExtension_apply T (U j) b, factorAutoExtension_apply T Φ (U j b),
    factorAutoExtension_apply T Φ b, factorAutoExtension_apply T (V j) (Φ b)] at hb
  exact hb

end Scotts.Cohen.RelativeIntertwinerLimits
end Mod_Scotts_Cohen_RelativeIntertwinerLimits

section Mod_Scotts_Cohen_GenericConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Well-founded simultaneous construction of generic-family multipliers

At each stage, take the completed union separately on every row, then resolve the scheduled
requirement on its countably many participating rows. Proper initial segments are countable;
the final schedule may have length omega-one. Full ambient automorphisms are obtained by the
proved coordinate-union completion. The cardinal estimate needed to enumerate all actual
requirements is kept separate from this construction.
-/

namespace Scotts.Cohen

universe u v w z
variable {I : Type u} {R : Type v} {L : Type w} {ι : Type z}

namespace GenericConstruction

variable [Uncountable I] [LinearOrder ι] [WellFoundedLT ι]
variable [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : R → CoordinatePartialAuto I) (q : R → L → Algebra I ≃o Algebra I)
variable (tasks : ι → GenericRequirement I R L)

def InitialGood (i : ι) (prev : ∀ j, j < i → R → CoordinatePartialAuto I) : Prop :=
  (∀ j : Set.Iio i, ∀ r, (prev j.val j.property r).Extends (p₀ r)) ∧
  ∀ j k : Set.Iio i, j ≤ k →
    ∀ r, (prev k.val k.property r).Extends (prev j.val j.property r)

/-- The fallback makes the recursive function total. The invariant below proves it is
never used along the actual well-founded construction. -/
noncomputable def scheduledStep (i : ι)
    (prev : ∀ j, j < i → R → CoordinatePartialAuto I) : R → CoordinatePartialAuto I := by
  classical
  exact if hg : InitialGood p₀ i prev then
    let p := fun r => CoordinatePartialAuto.unionWithBase (p₀ r)
      (fun j : Set.Iio i => prev j.val j.property r)
      (fun j => hg.1 j r) (fun {j k} h => hg.2 j k h r)
    ((tasks i).exists_resolving_extension q p).choose
  else p₀

omit [WellFoundedLT ι] in
theorem scheduledStep_spec (i : ι)
    (prev : ∀ j, j < i → R → CoordinatePartialAuto I)
    (hg : InitialGood p₀ i prev) :
    let p := scheduledStep p₀ q tasks i prev
    (∀ r, (p r).Extends (p₀ r)) ∧ (tasks i).Resolved q p ∧
      ∀ j : Set.Iio i, ∀ r, (p r).Extends (prev j.val j.property r) := by
  classical
  let p := fun r => CoordinatePartialAuto.unionWithBase (p₀ r)
    (fun j : Set.Iio i => prev j.val j.property r)
    (fun j => hg.1 j r) (fun {j k} h => hg.2 j k h r)
  have hs := ((tasks i).exists_resolving_extension q p).choose_spec
  dsimp only [scheduledStep]
  rw [dif_pos hg]
  refine ⟨fun r => (hs.1 r).trans (CoordinatePartialAuto.unionWithBase_extends_base _ _ _ _),
    hs.2, ?_⟩
  intro j r
  exact (hs.1 r).trans (CoordinatePartialAuto.unionWithBase_extends _ _ _ _ j)

noncomputable def scheduledStage : ι → R → CoordinatePartialAuto I :=
  wellFounded_lt.fix (scheduledStep p₀ q tasks)

theorem scheduledStage_eq (i : ι) : scheduledStage p₀ q tasks i =
    scheduledStep p₀ q tasks i (fun j _ => scheduledStage p₀ q tasks j) :=
  WellFounded.fix_eq _ _ _

theorem scheduledStage_properties (i : ι) :
    let p := scheduledStage p₀ q tasks i
    (∀ r, (p r).Extends (p₀ r)) ∧ (tasks i).Resolved q p ∧
      ∀ j, j < i → ∀ r, (p r).Extends (scheduledStage p₀ q tasks j r) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hg : InitialGood p₀ i (fun j _ => scheduledStage p₀ q tasks j) := by
      refine ⟨fun j => (ih j.val j.property).1, ?_⟩
      intro j k hjk r
      rcases lt_or_eq_of_le hjk with hjk | hjk
      · exact (ih k.val k.property).2.2 j.val hjk r
      · subst k
        exact (scheduledStage p₀ q tasks j.val r).extends_refl
    have hs := scheduledStep_spec p₀ q tasks i _ hg
    rw [scheduledStage_eq p₀ q tasks i]
    exact ⟨hs.1, hs.2.1, fun j hj => hs.2.2 ⟨j, hj⟩⟩

theorem scheduledStage_monotone : ∀ ⦃i j : ι⦄, i ≤ j → ∀ r,
    (scheduledStage p₀ q tasks j r).Extends (scheduledStage p₀ q tasks i r) := by
  intro i j hij r
  rcases lt_or_eq_of_le hij with hij | hij
  · exact (scheduledStage_properties p₀ q tasks j).2.2 i hij r
  · subst j
    exact (scheduledStage p₀ q tasks i r).extends_refl

/-- Genuine simultaneous ambient multipliers satisfying every scheduled requirement.
This includes an omega-one schedule; only its proper initial segments must be countable. -/
theorem exists_satisfying_schedule [Nonempty ι] :
    ∃ g : R → Algebra I ≃o Algebra I,
      (∀ r (b : coordinateFactor (p₀ r).coordinates), g r b.val = ((p₀ r).iso b).val) ∧
      ∀ i, (tasks i).Satisfied q g := by
  classical
  choose g hg using fun r => CoordinatePartialAuto.exists_full_extension
    (fun i => scheduledStage p₀ q tasks i r)
    (fun {_ _} hij => scheduledStage_monotone p₀ q tasks hij r)
  refine ⟨g, ?_, ?_⟩
  · intro r b
    let i := Classical.arbitrary ι
    have hi := (scheduledStage_properties p₀ q tasks i).1 r
    exact (hg r i ⟨b.val, b.property.mono hi.coordinates⟩).trans
      (hi.apply b (b.property.mono hi.coordinates))
  · intro i
    exact GenericRequirement.Resolved.satisfied (tasks i) q
      (scheduledStage_properties p₀ q tasks i).2.1 g (fun r b => hg r i b)

/-- Once a schedule enumerates all actual requirements, their antecedents and witnessing
placements hold for every requirement, with the prescribed initial maps unchanged. -/
theorem exists_satisfying_all [Nonempty ι] (htasks : Function.Surjective tasks) :
    ∃ g : R → Algebra I ≃o Algebra I,
      (∀ r (b : coordinateFactor (p₀ r).coordinates), g r b.val = ((p₀ r).iso b).val) ∧
      ∀ d : GenericRequirement I R L, d.Satisfied q g := by
  obtain ⟨g, hg, hall⟩ := exists_satisfying_schedule p₀ q tasks
  exact ⟨g, hg, fun d => by obtain ⟨i, rfl⟩ := htasks d; exact hall i⟩

end GenericConstruction

/-- A family realizes every compatible countable system of local factor automorphisms
after a common placement fixing the base. All factors and maps here are the actual ones. -/
def IsGenericFamily (g : R → Algebra I ≃o Algebra I) : Prop :=
  ∀ d : GenericRequirement I R Unit, d.Satisfied (fun _ _ => OrderIso.refl _) g

/-- Simultaneous satisfaction of the matrix requirements makes every selection generic.
The selector need not be injective. -/
theorem generic_of_all_requirements (q : R → L → Algebra I ≃o Algebra I)
    (g : R → Algebra I ≃o Algebra I)
    (hg : ∀ d : GenericRequirement I R L, d.Satisfied q g) (f : R → L) :
    IsGenericFamily (fun r => (q r (f r)).trans (g r)) := by
  intro d
  let d' : GenericRequirement I R L := {
    rows := d.rows
    countable_rows := d.countable_rows
    selection := fun r => f r.val
    base := d.base
    target := d.target
    strong := d.strong
    baseAction := d.baseAction
    targetAction := d.targetAction
    agrees := d.agrees }
  exact hg d'

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericConstruction

section Mod_Scotts_Cohen_GenericRequirementSupport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Resolving one requirement while retaining all other rows

Resolution only reads the rows participating in its requirement. Consequently
an arbitrary resolving extension may be reset to the original partial family
on every other row, without any sparsity assumption on that family.
-/

namespace Scotts.Cohen

universe u v w
variable {I : Type u} {R : Type v} {L : Type w}

namespace GenericRequirement

variable (d : GenericRequirement I R L) (q : R → L → Algebra I ≃o Algebra I)

/-- Monotonicity only requires extension on the participating rows. -/
theorem Resolved.mono_on_rows {p p' : R → CoordinatePartialAuto I}
    (h : d.Resolved q p)
    (hext : ∀ r, r ∈ d.rows → (p' r).Extends (p r)) : d.Resolved q p' := by
  rcases h with ⟨k, b, hb, hne⟩ | ⟨a, hafix, ha⟩
  · have he := hext k.val k.property
    have hb' := hb.mono he.coordinates
    refine Or.inl ⟨k, b, hb', ?_⟩
    rwa [he.apply ⟨_, hb⟩ hb']
  · refine Or.inr ⟨a, hafix, ?_⟩
    intro k b
    obtain ⟨hb, heq⟩ := ha k b
    have he := hext k.val k.property
    have hb' := hb.mono he.coordinates
    exact ⟨hb', (he.apply ⟨_, hb⟩ hb').trans heq⟩

/-- Changing nonparticipating rows has no effect on resolution. -/
theorem Resolved.congr_rows {p p' : R → CoordinatePartialAuto I}
    (heq : ∀ r, r ∈ d.rows → p r = p' r) :
    d.Resolved q p ↔ d.Resolved q p' := by
  constructor
  · intro h
    apply h.mono_on_rows d q
    intro r hr
    rw [heq r hr]
    exact (p' r).extends_refl
  · intro h
    apply h.mono_on_rows d q
    intro r hr
    rw [heq r hr]
    exact (p' r).extends_refl

/-- Resolve a requirement by extending its rows, leaving every other row
literally unchanged. No hypothesis on the support of the initial family is
needed. -/
theorem exists_resolving_extension_preserving_rows [Uncountable I]
    (p : R → CoordinatePartialAuto I) :
    ∃ p' : R → CoordinatePartialAuto I,
      (∀ r, (p' r).Extends (p r)) ∧ d.Resolved q p' ∧
        ∀ r, r ∉ d.rows → p' r = p r := by
  classical
  obtain ⟨s, hs, hd⟩ := d.exists_resolving_extension q p
  let p' : R → CoordinatePartialAuto I := fun r =>
    if r ∈ d.rows then s r else p r
  have hrows : ∀ r, r ∈ d.rows → s r = p' r := by
    intro r hr
    simp only [p', if_pos hr]
  refine ⟨p', ?_, (Resolved.congr_rows d q hrows).mp hd, ?_⟩
  · intro r
    by_cases hr : r ∈ d.rows
    · simpa only [p', if_pos hr] using hs r
    · simpa only [p', if_neg hr] using (p r).extends_refl
  · intro r hr
    simp only [p', if_neg hr]

end GenericRequirement
end Scotts.Cohen
end Mod_Scotts_Cohen_GenericRequirementSupport

section Mod_Scotts_Cohen_RelativeGenericRequirements
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Relative genericity requirements and local partial-map certificates

The matrix entries are actual product automorphisms fixing the left factor.
A certificate reads the required matrix values on a single left condition as
ground values in the current partial factors. Its obstruction branch retains a
native inequality; positivity of the left condition turns this into an actual
contradiction to relative base compatibility. Certificates persist through
partial-map extensions and left-condition refinements.
-/

open Flypitch Flypitch.RegularOpens
open Scotts.Forcing.ProductAlgebra (leftHom rightHom cut_right_injective)
open Scotts.Forcing.ProductRelativeAutomorphisms (leftFixer)

namespace Scotts.Cohen.GenericRequirement

universe v w
variable {I X : Type} {R : Type v} {L : Type w}
  [TopologicalSpace X] [Nonempty X]

variable (d : GenericRequirement I R L)
  (Q : R → L → leftFixer X (Set I)) (a : RegularOpens X)

def RelativeBaseCompatible (g : R → leftFixer X (Set I)) : Prop :=
  ∀ k (b : d.base),
    leftHom a ⊓ (g k.val).val ((Q k.val (d.selection k)).val (rightHom b.val)) =
      leftHom a ⊓ rightHom (d.baseAction k b).val

def RelativeWitness (g : R → leftFixer X (Set I)) : Prop :=
  ∃ z : Algebra I ≃o Algebra I,
    (∀ b : d.base, z b.val = b.val) ∧
    ∀ k (b : d.target),
      leftHom a ⊓ (g k.val).val ((Q k.val (d.selection k)).val (rightHom (z b.val))) =
        leftHom a ⊓ rightHom (z (d.targetAction k b).val)

/-- Genericity on the retained left condition for the actual relative matrix. -/
def RelativeSatisfied (g : R → leftFixer X (Set I)) : Prop :=
  d.RelativeBaseCompatible Q a g → d.RelativeWitness Q a g

/-- Either one read base value contradicts compatibility, or one ground
placement has all its required values read in the actual partial domains. -/
def RelativeResolved (p : R → CoordinatePartialAuto I) : Prop :=
  (∃ k, ∃ b : d.base, ∃ c : coordinateFactor (p k.val).coordinates,
    leftHom a ⊓ (Q k.val (d.selection k)).val (rightHom b.val) =
      leftHom a ⊓ rightHom c.val ∧
    ((p k.val).iso c).val ≠ (d.baseAction k b).val) ∨
  ∃ z : Algebra I ≃o Algebra I,
    (∀ b : d.base, z b.val = b.val) ∧
    ∀ k (b : d.target), ∃ c : coordinateFactor (p k.val).coordinates,
      leftHom a ⊓ (Q k.val (d.selection k)).val (rightHom (z b.val)) =
        leftHom a ⊓ rightHom c.val ∧
      ((p k.val).iso c).val = z (d.targetAction k b).val

omit [Nonempty X] in
/-- Restricting a left cut preserves every equality already valid on it. -/
theorem restrict_relative_cut {a' a : RegularOpens X} (haa : a' ≤ a)
    {b c : Scotts.Forcing.ProductAlgebra.Algebra X (Set I)}
    (h : leftHom a ⊓ b = leftHom a ⊓ c) :
    leftHom a' ⊓ b = leftHom a' ⊓ c := by
  have hh := congrArg (fun z => leftHom a' ⊓ z) h
  have hle := OrderHomClass.monotone (leftHom (X := X) (Y := Set I)) haa
  simpa only [← inf_assoc, inf_eq_left.mpr hle] using hh

/-- A relative automorphism preserves the left cut when applied to a reading. -/
theorem apply_relative_cut (g : leftFixer X (Set I)) (a : RegularOpens X)
    {b c : Scotts.Forcing.ProductAlgebra.Algebra X (Set I)}
    (h : leftHom a ⊓ b = leftHom a ⊓ c) :
    leftHom a ⊓ g.val b = leftHom a ⊓ g.val c := by
  have hh := congrArg g.val h
  simpa only [map_inf, g.property a] using hh

theorem RelativeResolved.mono_rows {p p' : R → CoordinatePartialAuto I}
    (h : d.RelativeResolved Q a p)
    (hext : ∀ k : d.rows, (p' k.val).Extends (p k.val)) :
    d.RelativeResolved Q a p' := by
  rcases h with ⟨k, b, c, hread, hne⟩ | ⟨z, hzfix, hz⟩
  · let c' : coordinateFactor (p' k.val).coordinates :=
      includeCoordinateFactor (hext k).coordinates c
    refine Or.inl ⟨k, b, c', hread, ?_⟩
    exact fun heq => hne (((hext k).apply c c'.property).symm.trans heq)
  · refine Or.inr ⟨z, hzfix, ?_⟩
    intro k b
    obtain ⟨c, hread, heq⟩ := hz k b
    let c' : coordinateFactor (p' k.val).coordinates :=
      includeCoordinateFactor (hext k).coordinates c
    exact ⟨c', hread, ((hext k).apply c c'.property).trans heq⟩

theorem RelativeResolved.mono {p p' : R → CoordinatePartialAuto I}
    (h : d.RelativeResolved Q a p) (hext : ∀ r, (p' r).Extends (p r)) :
    d.RelativeResolved Q a p' :=
  h.mono_rows d Q a (fun k => hext k.val)

theorem RelativeResolved.restrict {p : R → CoordinatePartialAuto I}
    (h : d.RelativeResolved Q a p) {a' : RegularOpens X} (haa : a' ≤ a) :
    d.RelativeResolved Q a' p := by
  rcases h with ⟨k, b, c, hread, hne⟩ | ⟨z, hzfix, hz⟩
  · exact Or.inl ⟨k, b, c, restrict_relative_cut haa hread, hne⟩
  · refine Or.inr ⟨z, hzfix, ?_⟩
    intro k b
    obtain ⟨c, hread, heq⟩ := hz k b
    exact ⟨c, restrict_relative_cut haa hread, heq⟩

/-- Rows not participating in the requirement may be reset arbitrarily. -/
theorem RelativeResolved.congr_rows {p p' : R → CoordinatePartialAuto I}
    (h : d.RelativeResolved Q a p) (heq : ∀ k : d.rows, p' k.val = p k.val) :
    d.RelativeResolved Q a p' := by
  apply h.mono_rows d Q a
  intro k
  rw [heq k]
  exact (p k.val).extends_refl

/-- A positive certificate guarantees the relative requirement for every
actual family extending its partial factor actions on the same condition. -/
theorem RelativeResolved.satisfied {p : R → CoordinatePartialAuto I}
    (h : d.RelativeResolved Q a p) (ha : ⊥ < a)
    (g : R → leftFixer X (Set I))
    (hg : ∀ r (c : coordinateFactor (p r).coordinates),
      leftHom a ⊓ (g r).val (rightHom c.val) =
        leftHom a ⊓ rightHom ((p r).iso c).val) :
    d.RelativeSatisfied Q a g := by
  intro hbase
  rcases h with ⟨k, b, c, hread, hne⟩ | ⟨z, hzfix, hz⟩
  · have he := ((apply_relative_cut (g k.val) a hread).trans (hg k.val c)).symm.trans
      (hbase k b)
    exact False.elim (hne (cut_right_injective a ha he))
  · refine ⟨z, hzfix, ?_⟩
    intro k b
    obtain ⟨c, hread, heq⟩ := hz k b
    exact ((apply_relative_cut (g k.val) a hread).trans (hg k.val c)).trans
      (congrArg (fun z => leftHom a ⊓ rightHom z) heq)

/-- The zero left condition has a trivial witness, independently of any
partial-map certificate. -/
theorem relativeWitness_bot (g : R → leftFixer X (Set I)) :
    d.RelativeWitness Q ⊥ g := by
  refine ⟨OrderIso.refl _, fun _ => rfl, ?_⟩
  intro k b
  simp only [map_bot, bot_inf_eq]

theorem relativeSatisfied_bot (g : R → leftFixer X (Set I)) :
    d.RelativeSatisfied Q ⊥ g :=
  fun _ => relativeWitness_bot d Q g

end Scotts.Cohen.GenericRequirement
end Mod_Scotts_Cohen_RelativeGenericRequirements

section Mod_Scotts_Cohen_RequirementCounting
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual requirements, without redundant presentation witnesses, fit an
aleph-one schedule under CH. Empty row sets are included. -/

namespace Scotts.Cohen

universe u

def CountableSet (α : Type u) := {s : Set α // s.Countable}

namespace CountableSet

noncomputable def code {α : Type u} (s : CountableSet α) : ℕ → Option α :=
  (((s.property.image some).insert none).exists_eq_range ⟨none, Set.mem_insert _ _⟩).choose

theorem code_range {α : Type u} (s : CountableSet α) :
    Set.range s.code = insert none (some '' s.val) :=
  (((s.property.image some).insert none).exists_eq_range ⟨none, Set.mem_insert _ _⟩).choose_spec.symm

theorem mem_code_range {α : Type u} (s : CountableSet α) (a : α) :
    some a ∈ Set.range s.code ↔ a ∈ s.val := by
  rw [code_range]
  simp

theorem code_injective {α : Type u} : Function.Injective (code : CountableSet α → ℕ → Option α) := by
  intro s t h
  apply Subtype.ext
  apply Set.ext
  intro a
  rw [← mem_code_range s a, h, mem_code_range]

end CountableSet

theorem countableSet_cardinal_le_continuum {α : Type u}
    (hα : Cardinal.mk α ≤ Cardinal.continuum) :
    Cardinal.mk (CountableSet α) ≤ Cardinal.continuum := by
  have ho : Cardinal.mk (Option α) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_option]
    calc
      Cardinal.mk α + 1 ≤ Cardinal.continuum + 1 := by
        simpa only [add_comm] using add_le_add_right hα 1
      _ = Cardinal.continuum := Cardinal.add_eq_left Cardinal.aleph0_le_continuum
        (Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum)
  exact (Cardinal.mk_le_of_injective CountableSet.code_injective).trans
    (sequence_cardinal_le_continuum ho)

theorem countable_function_cardinal_le_continuum {α β : Type u} [Countable α]
    (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    Cardinal.mk (α → β) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id]
  exact ((Cardinal.power_le_power_right hβ).trans
    (Cardinal.power_le_power_left Cardinal.continuum_ne_zero (Cardinal.mk_le_aleph0))).trans_eq
      Cardinal.continuum_power_aleph0

theorem prod_cardinal_le_continuum {α β : Type u}
    (hα : Cardinal.mk α ≤ Cardinal.continuum) (hβ : Cardinal.mk β ≤ Cardinal.continuum) :
    Cardinal.mk (α × β) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.lift_id]
  exact (mul_le_mul' hα hβ).trans_eq Cardinal.continuum_mul_self

theorem sigma_cardinal_le_continuum {α : Type u} {β : α → Type u}
    (hα : Cardinal.mk α ≤ Cardinal.continuum)
    (hβ : ∀ a, Cardinal.mk (β a) ≤ Cardinal.continuum) :
    Cardinal.mk (Σ a, β a) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_sigma]
  calc
    Cardinal.sum (fun a => Cardinal.mk (β a)) ≤ Cardinal.sum (fun _ : α => Cardinal.continuum) :=
      Cardinal.sum_le_sum _ _ hβ
    _ = Cardinal.mk α * Cardinal.continuum := Cardinal.sum_const' _ _
    _ ≤ Cardinal.continuum * Cardinal.continuum := mul_le_mul' hα le_rfl
    _ = Cardinal.continuum := Cardinal.continuum_mul_self

variable {I R L : Type u}

namespace GenericRequirement

def baseFactor (d : GenericRequirement I R L) : SmallFactor I :=
  ⟨d.base, by
    obtain ⟨s, t, ht, hst, g, hb, _⟩ := d.strong
    exact ⟨⟨s, ht.mono hst, g⟩, hb⟩⟩

def targetFactor (d : GenericRequirement I R L) : SmallFactor I :=
  ⟨d.target, by
    obtain ⟨s, t, ht, hst, g, hb, hd⟩ := d.strong
    exact ⟨⟨t, ht, g⟩, hd⟩⟩

def CountingData (I R L : Type u) :=
  Σ rows : CountableSet R, (rows.val → L) ×
    (Σ C : SmallFactor I, Σ D : SmallFactor I,
      (rows.val → C.val ≃o C.val) × (rows.val → D.val ≃o D.val))

def countingData (d : GenericRequirement I R L) : CountingData I R L :=
  ⟨⟨d.rows, d.countable_rows⟩, d.selection, d.baseFactor, d.targetFactor, d.baseAction, d.targetAction⟩

theorem countingData_injective :
    Function.Injective (countingData : GenericRequirement I R L → CountingData I R L) := by
  rintro ⟨r, hr, s, C, D, hstrong, b, t, hagree⟩
    ⟨r', hr', s', C', D', hstrong', b', t', hagree'⟩ heq
  have hrEq : r = r' := congrArg (fun a => a.1.val) heq
  subst r'
  have htail := eq_of_heq (Sigma.mk.inj heq).2
  have hs : s = s' := congrArg Prod.fst htail
  subst s'
  have hpairs := congrArg Prod.snd htail
  have hC : C = C' := congrArg (fun a => a.1.val) hpairs
  subst C'
  have hDs := eq_of_heq (Sigma.mk.inj hpairs).2
  have hD : D = D' := congrArg (fun a => a.1.val) hDs
  subst D'
  have hmaps := eq_of_heq (Sigma.mk.inj hDs).2
  have hb : b = b' := congrArg Prod.fst hmaps
  have ht : t = t' := congrArg Prod.snd hmaps
  subst b' t'
  rfl

end GenericRequirement

theorem genericRequirement_cardinal_le_continuum [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hL : Cardinal.mk L ≤ Cardinal.continuum) :
    Cardinal.mk (GenericRequirement I R L) ≤ Cardinal.continuum := by
  apply (Cardinal.mk_le_of_injective GenericRequirement.countingData_injective).trans
  apply sigma_cardinal_le_continuum (countableSet_cardinal_le_continuum hR)
  intro rows
  let : Countable rows.val := rows.property.to_subtype
  apply prod_cardinal_le_continuum (countable_function_cardinal_le_continuum hL)
  apply sigma_cardinal_le_continuum (smallFactor_cardinal_le_continuum hI)
  intro C
  apply sigma_cardinal_le_continuum (smallFactor_cardinal_le_continuum hI)
  intro D
  have hmap (A : SmallFactor I) : Cardinal.mk (A.val ≃o A.val) ≤ Cardinal.continuum :=
    (Cardinal.mk_le_of_injective (SmallFactor.localMapCode_injective A A)).trans
      (sequence_cardinal_le_continuum (algebra_cardinal_le_continuum hI))
  exact prod_cardinal_le_continuum (countable_function_cardinal_le_continuum (hmap C))
    (countable_function_cardinal_le_continuum (hmap D))

theorem genericRequirement_cardinal_le_aleph_one [Uncountable I]
    (hCH : Cardinal.continuum.{u} = Cardinal.aleph 1)
    (hI : Cardinal.mk I ≤ Cardinal.aleph 1)
    (hR : Cardinal.mk R ≤ Cardinal.aleph 1)
    (hL : Cardinal.mk L ≤ Cardinal.aleph 1) :
    Cardinal.mk (GenericRequirement I R L) ≤ Cardinal.aleph 1 := by
  have h := genericRequirement_cardinal_le_continuum
    (I := I) (R := R) (L := L) (hCH ▸ hI) (hCH ▸ hR) (hCH ▸ hL)
  exact h.trans_eq hCH

end Scotts.Cohen
end Mod_Scotts_Cohen_RequirementCounting

section Mod_Scotts_Cohen_ScheduledProjectionTree
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Relative splitting while scheduling a dense family from the entire
ambient algebra. The support may grow to include each newly scheduled value;
one coordinate beyond that support suffices at each step. Unlike a tree
restricted to the original factor, this tree yields dense rectangles whenever
the scheduled family is dense in the entire target. -/

namespace Scotts.Cohen.ScheduledTree

open Set Scotts.Forcing

variable {I β : Type} [NontrivialCompleteBooleanAlgebra β]
variable (j : CompleteLatticeHom β (Algebra I)) (S : ℕ → Set I)

structure Node (n : ℕ) where
  value : Algebra I
  supported : Supports (S n) value.val
  projection : completeProjection j value = ⊤

structure Split (d : ℕ → Algebra I) (n : ℕ) (p : Node j S n) where
  left : Node j S (n + 1)
  right : Node j S (n + 1)
  leftCoefficient : β
  rightCoefficient : β
  join : left.value ⊔ right.value = p.value
  disjoint : Disjoint left.value right.value
  represents : p.value ⊓ d n =
    (left.value ⊓ j leftCoefficient) ⊔ (right.value ⊓ j rightCoefficient)

variable (hj : Function.Injective j)
  (hjrange : ∀ n b, Supports (S n) (j b).val)
  (fresh : ℕ → I) (hfresh : ∀ n, fresh n ∉ S n)
  (hnext : ∀ n, insert (fresh n) (S n) ⊆ S (n + 1))
  (d : ℕ → Algebra I) (hd : ∀ n, Supports (S n) (d n).val)

noncomputable def splitNode (n : ℕ) (p : Node j S n) : Split j S d n p :=
  Classical.choice (by
    obtain ⟨x, y, u, v, hjoin, hxy, hxp, hyp, hrep, hxs, hys, _⟩ :=
      exists_supported_projection_split j (S n) (hjrange n) p.value (d n)
        p.supported (hd n) (fresh n) (hfresh n)
    exact ⟨{
      left := ⟨x, hxs.mono (hnext n), hxp.trans p.projection⟩
      right := ⟨y, hys.mono (hnext n), hyp.trans p.projection⟩
      leftCoefficient := u
      rightCoefficient := v
      join := hjoin
      disjoint := hxy
      represents := hrep }⟩)

noncomputable def node : (l : List Bool) → Node j S l.length
  | [] => {
      value := ⊤
      supported := fun _ _ _ => Iff.rfl
      projection := by simpa only [map_top] using projection_embed j hj (⊤ : β) }
  | b :: l =>
      let t := splitNode j S hjrange fresh hfresh hnext d hd l.length (node l)
      if b then t.left else t.right

noncomputable def value (l : List Bool) : Algebra I :=
  (node j S hj hjrange fresh hfresh hnext d hd l).value

@[simp] theorem value_nil : value j S hj hjrange fresh hfresh hnext d hd [] = ⊤ := rfl

theorem value_projection (l : List Bool) :
    completeProjection j (value j S hj hjrange fresh hfresh hnext d hd l) = ⊤ :=
  (node j S hj hjrange fresh hfresh hnext d hd l).projection

theorem value_supported (l : List Bool) :
    Supports (S l.length) (value j S hj hjrange fresh hfresh hnext d hd l).val :=
  (node j S hj hjrange fresh hfresh hnext d hd l).supported

theorem children_join (l : List Bool) :
    value j S hj hjrange fresh hfresh hnext d hd (true :: l) ⊔
      value j S hj hjrange fresh hfresh hnext d hd (false :: l) =
        value j S hj hjrange fresh hfresh hnext d hd l :=
  (splitNode j S hjrange fresh hfresh hnext d hd l.length
    (node j S hj hjrange fresh hfresh hnext d hd l)).join

theorem children_disjoint (l : List Bool) :
    Disjoint (value j S hj hjrange fresh hfresh hnext d hd (true :: l))
      (value j S hj hjrange fresh hfresh hnext d hd (false :: l)) :=
  (splitNode j S hjrange fresh hfresh hnext d hd l.length
    (node j S hj hjrange fresh hfresh hnext d hd l)).disjoint

theorem children_represent (l : List Bool) :
    ∃ u v : β, value j S hj hjrange fresh hfresh hnext d hd l ⊓ d l.length =
      (value j S hj hjrange fresh hfresh hnext d hd (true :: l) ⊓ j u) ⊔
      (value j S hj hjrange fresh hfresh hnext d hd (false :: l) ⊓ j v) := by
  let t := splitNode j S hjrange fresh hfresh hnext d hd l.length
    (node j S hj hjrange fresh hfresh hnext d hd l)
  exact ⟨t.leftCoefficient, t.rightCoefficient, t.represents⟩

/-- The chosen support schedule is sufficient for actual density in the
whole target algebra, not just generation of the original factor. -/
theorem rectangles_dense (hdense : PositiveDense (Set.range d)) :
    PositiveDense (treeRectangles j (value j S hj hjrange fresh hfresh hnext d hd)) :=
  positiveDense_treeRectangles j _ d (value_nil j S hj hjrange fresh hfresh hnext d hd)
    (children_join j S hj hjrange fresh hfresh hnext d hd)
    (value_projection j S hj hjrange fresh hfresh hnext d hd)
    (children_represent j S hj hjrange fresh hfresh hnext d hd) hdense

end Scotts.Cohen.ScheduledTree
end Mod_Scotts_Cohen_ScheduledProjectionTree

section Mod_Scotts_Cohen_RelativeGenericityBelow
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The relative dense-family theorem below arbitrary conditions from the
base factor. In particular the truth value of density in the smaller Boolean
universe implies the truth value of meeting the family in the full universe;
density need not be forced globally. -/

namespace Scotts.Cohen

open Set bSet Scotts.Forcing Flypitch.RegularOpens OpenReading
open scoped Flypitch

variable {I : Type}

theorem coordinateReal_meets_supported_dense_below (e : ℕ ↪ I)
    (d : Condition ℕ → Algebra I) (Γ : Algebra I)
    (hΓ : Supports (Set.range e)ᶜ Γ.val)
    (hs : ∀ q, Supports (Set.range e)ᶜ (d q).val)
    (hdense : ∀ p : Condition ℕ,
      Γ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d q.val) :
    Γ ≤ ⨆ q : Condition ℕ, d q ⊓ coordinateRealHom e q.value := by
  let d' := fun q => Γᶜ ⊔ d q
  have hs' : ∀ q, Supports (Set.range e)ᶜ (d' q).val := by
    intro q
    apply supports_of_toggle_fixed
    intro a ha
    change toggleAuto a (Γᶜ ⊔ d q) = Γᶜ ⊔ d q
    rw [map_sup, map_compl', toggleAuto_eq_of_support hΓ ha,
      toggleAuto_eq_of_support (hs q) ha]
  have hd' : ∀ p : Condition ℕ,
      (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d' q.val) = ⊤ := by
    intro p
    apply top_unique
    have h1 : Γᶜ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d' q.val :=
      le_iSup_of_le ⟨p, le_rfl⟩ le_sup_left
    have h2 : Γ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, d' q.val :=
      (hdense p).trans (iSup_mono fun _ => le_sup_right)
    exact (compl_sup_eq_top (x := Γ)).ge.trans (sup_le h1 h2)
  have hhit := coordinateReal_meets_supported_dense e d' hs' hd'
  calc
    Γ = Γ ⊓ ⊤ := (inf_top_eq Γ).symm
    _ = Γ ⊓ (⨆ q : Condition ℕ, d' q ⊓ coordinateRealHom e q.value) := by rw [hhit]
    _ = ⨆ q : Condition ℕ, Γ ⊓ (d' q ⊓ coordinateRealHom e q.value) := inf_iSup_eq _ _
    _ ≤ ⨆ q : Condition ℕ, d q ⊓ coordinateRealHom e q.value := by
      apply iSup_mono
      intro q
      change Γ ⊓ ((Γᶜ ⊔ d q) ⊓ _) ≤ _
      rw [← inf_assoc, inf_sup_left, inf_compl_eq_bot, bot_sup_eq]
      exact inf_le_inf inf_le_right le_rfl

theorem coordinateReal_meets_dense_name_below (e : ℕ ↪ I) (D : bSet (Algebra I))
    (Γ : Algebra I) (hΓ : Supports (Set.range e)ᶜ Γ.val)
    (hs : ∀ q : Condition ℕ,
      Supports (Set.range e)ᶜ (check (conditionCode q) ∈ᴮ D).val)
    (hdense : ∀ p : Condition ℕ,
      Γ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, check (conditionCode q.val) ∈ᴮ D) :
    Γ ≤ openValue D (coordinateReal e) := by
  apply (coordinateReal_meets_supported_dense_below e _ Γ hΓ hs hdense).trans
  apply iSup_le
  intro q
  apply le_iSup_of_le (check (finiteCode q.positive))
  apply le_iSup_of_le (check (finiteCode q.negative))
  apply le_inf
  · have he : (⊤ : Algebra I) ≤ check (conditionCode q) =ᴮ
        pair (check (finiteCode q.positive)) (check (finiteCode q.negative)) := check_pset_pair
    exact mem_congr (le_top.trans he) bv_refl inf_le_left
  · rw [patternValue_of_hom_bits (coordinateRealHom e) (coordinateReal e)
      (fun n => by rw [coordinateReal, nameBits_realName, coordinateRealHom_coordinateBit])]
    exact inf_le_right

open Fol Erdos501.FOL

/-- Density is evaluated in the actual smaller Boolean model, and its image
implies meeting in the larger model. This is a relative genericity theorem for
all lifted names and all base truth values, not just globally dense names. -/
theorem coordinateReal_relative_genericity (s : Set I) (e : ℕ ↪ I)
    (he : ∀ n, e n ∉ s) (D : bSet (Algebra s)) :
    coordinateHom s (boolean_realize_bounded_formula (S := V (Algebra s))
      (.cons D (.cons (check refinementTable) .nil)) (tr densityFormula) .nil) ≤
    boolean_realize_bounded_formula (S := V (Algebra I))
      (.cons (coordinateReal e) (.cons (homName (coordinateHom s) D) .nil))
      (tr openFormula) .nil := by
  rw [densityFormula_realize, openFormula_realize]
  have hmem : ∀ q : Condition ℕ,
      check (conditionCode q) ∈ᴮ homName (coordinateHom s) D =
        coordinateHom s (check (conditionCode q) ∈ᴮ D) := by
    intro q
    rw [← homName_check (coordinateHom s) (conditionCode q), homName_mem]
  have hsub : s ⊆ (Set.range e)ᶜ := by
    rintro i hi ⟨n, rfl⟩
    exact he n hi
  apply coordinateReal_meets_dense_name_below
  · exact (coordinateProjection_preimage_supported s _).mono hsub
  · intro q
    rw [hmem q]
    exact (coordinateProjection_preimage_supported s _).mono hsub
  · intro p
    simp only [hmem, ← map_iSup]
    apply OrderHomClass.monotone (coordinateHom s)
    rw [densityValue_check]
    exact iInf_le _ p

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeGenericityBelow

section Mod_Scotts_Forcing_GroundDefinitionElimination
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Eliminating the auxiliary rank parameter from ground definitions

The pure formula existentially quantifies the reflected rank, recognizing it by
the actual rank-level formula at an ordinal parameter. Its candidate is required
to belong to that rank. Thus neither a class predicate nor the extension's rank
segment is retained as an extra allowed parameter.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def domainInsertion {n} (i : Fin (n + 2)) : Fin (n + 3) :=
  if h : i.val < n then ⟨i.val + 1, by omega⟩
  else if h' : i.val = n then 0 else ⟨n + 2, by omega⟩

def rankVariables (n : ℕ) (i : Fin 2) : Fin (n + 3) :=
  if i.val = 0 then 0 else ⟨n + 1, by omega⟩

/-- Free context: the original variables, followed by the ordinal and the ground trace. -/
def boundedDefinitionFormula {n} (φ : bounded_formula language n) (i : Fin n) :
    bounded_formula L_ZFC (n + 2) :=
  bd_ex (bd_and
    (NativeRenaming.formula (Erdos501.FOL.tr Scotts.FOL.RankLevels.rankLevelFormula)
      (rankVariables n))
    (bd_and (pureMem (bd_var ⟨i.val + 1, by omega⟩) (bd_var 0))
      (NativeRenaming.formula (pureTrace φ .nil) domainInsertion)))

noncomputable def boundedDefinitionValue {n} (θ G : bSet β)
    (φ : bounded_formula language n) (i : Fin n) (v : DVec (bSet β) n) : β :=
  ⨆ A : bSet β, RankLevelUniqueness.rankLevelValue θ A ⊓
    ((v.nth i.val i.isLt ∈ᴮ A) ⊓
      boolean_realize_bounded_formula (S := V β) ((v.concat A).concat G)
        (pureTrace φ .nil) .nil)

private theorem environment_rank_nth {n} (v : DVec (bSet β) n) (A G : bSet β) :
    ((v.concat A).concat G).nth n (by omega) = A := by
  rw [DVec.concat_nth _ _ _ _ (Nat.lt_succ_self n), DVec.concat_nth_last]

private theorem environment_original_nth {n} (v : DVec (bSet β) n) (A G : bSet β)
    (i : Fin n) : ((v.concat A).concat G).nth i.val (by omega) = v.nth i.val i.isLt := by
  rw [DVec.concat_nth _ _ _ _ (by omega), DVec.concat_nth _ _ _ _ i.isLt]

private theorem domainInsertion_environment {n} (v : DVec (bSet β) n) (θ A G : bSet β)
    (i : Fin (n + 2)) :
    (DVec.cons A ((v.concat θ).concat G)).nth (domainInsertion i).val (domainInsertion i).isLt =
      ((v.concat A).concat G).nth i.val i.isLt := by
  unfold domainInsertion
  split_ifs with h h'
  · simp only [DVec.nth]
    rw [environment_original_nth v θ G ⟨i.val, h⟩,
      environment_original_nth v A G ⟨i.val, h⟩]
  · change A = ((v.concat A).concat G).nth i.val i.isLt
    simpa only [h'] using (environment_rank_nth v A G).symm
  · have hi : i.val = n + 1 := by omega
    simp only [DVec.nth]
    simp only [hi, DVec.concat_nth_last]

theorem boundedDefinitionFormula_realize {n} (φ : bounded_formula language n)
    (i : Fin n) (v : DVec (bSet β) n) (θ G : bSet β) :
    boolean_realize_bounded_formula (S := V β) ((v.concat θ).concat G)
      (boundedDefinitionFormula φ i) .nil = boundedDefinitionValue θ G φ i v := by
  unfold boundedDefinitionFormula
  erw [boolean_realize_bounded_formula_ex]
  unfold boundedDefinitionValue
  apply iSup_congr
  intro A
  erw [boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_and]
  have hr := NativeRenaming.formula_realize (S := V β)
    (Erdos501.FOL.tr Scotts.FOL.RankLevels.rankLevelFormula) (rankVariables n)
    (.cons A ((v.concat θ).concat G)) (.cons A (.cons θ .nil)) .nil
    (fun j => by
      fin_cases j
      · rfl
      · change (((v.concat θ).concat G).nth n _) = θ
        exact environment_rank_nth v θ G)
  have hp := NativeRenaming.formula_realize (S := V β) (pureTrace φ .nil) domainInsertion
    (.cons A ((v.concat θ).concat G)) ((v.concat A).concat G) .nil
    (domainInsertion_environment v θ A G)
  erw [hr, hp, RankLevelUniqueness.rankLevelFormula_realize]
  change _ ⊓ (((v.concat θ).concat G).nth i.val _ ∈ᴮ A ⊓ _) = _
  rw [environment_original_nth v θ G i]

private theorem domain_environment_congr {n} (v : DVec (bSet β) n)
    (A B G : bSet β) {Γ : β} (hAB : Γ ≤ A =ᴮ B) :
    ∀ i : Fin (n + 2), Γ ≤ ((v.concat A).concat G).nth i.val i.isLt =ᴮ
      ((v.concat B).concat G).nth i.val i.isLt := by
  induction v with
  | nil =>
    intro i
    fin_cases i
    · exact hAB
    · exact bv_refl
  | cons x v ih =>
    intro i
    exact Fin.cases bv_refl (fun j => ih j) i

theorem pureTrace_domain_congr {n} (φ : bounded_formula language n)
    (v : DVec (bSet β) n) (A B G : bSet β) {Γ : β} (hAB : Γ ≤ A =ᴮ B) :
    Γ ⊓ boolean_realize_bounded_formula (S := V β) ((v.concat A).concat G)
        (pureTrace φ .nil) .nil ≤
      boolean_realize_bounded_formula (S := V β) ((v.concat B).concat G)
        (pureTrace φ .nil) .nil := by
  apply le_trans (b := (⨅ i : Fin (n + 2), (V β).eq
    (((v.concat A).concat G).nth i.val i.isLt)
    (((v.concat B).concat G).nth i.val i.isLt)) ⊓
    boolean_realize_bounded_formula (S := V β) ((v.concat A).concat G) (pureTrace φ .nil) .nil)
  · exact inf_le_inf_right _ (le_iInf (domain_environment_congr v A B G hAB))
  · exact boolean_realize_bounded_formula_congr
      (inferInstance : Nonempty (V β)) ((v.concat A).concat G) ((v.concat B).concat G)
      (pureTrace φ .nil) .nil

theorem boundedDefinitionValue_spec (α : Ordinal) {n}
    (φ : bounded_formula language n) (i : Fin n) (v : DVec (bSet β) n) {Γ : β}
    (hm : ∀ j : Fin n, j ≠ i → Γ ≤ v.nth j.val j.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α)) :
    Γ ≤ (boundedDefinitionValue (check (reflectionOrdinal (β := β) α).toPSet)
      (check (RankHierarchy.groundRank (reflectionOrdinal (β := β) α))) φ i v ⇔
      ((v.nth i.val i.isLt ∈ᴮ RankHierarchy.stage (reflectionOrdinal (β := β) α)) ⊓
        realize φ v)) := by
  let θ := reflectionOrdinal (β := β) α
  let S : bSet β := RankHierarchy.stage θ
  let G : bSet β := check (RankHierarchy.groundRank θ)
  have forward : Γ ⊓ boundedDefinitionValue (check θ.toPSet) G φ i v ≤
      (v.nth i.val i.isLt ∈ᴮ S) ⊓ realize φ v := by
    rw [boundedDefinitionValue, inf_iSup_eq]
    apply iSup_le
    intro A
    let Δ := Γ ⊓ (RankLevelUniqueness.rankLevelValue (check θ.toPSet) A ⊓
      ((v.nth i.val i.isLt ∈ᴮ A) ⊓
        boolean_realize_bounded_formula (S := V β) ((v.concat A).concat G)
          (pureTrace φ .nil) .nil))
    have hA : Δ ≤ A =ᴮ S :=
      (le_inf (inf_le_right.trans inf_le_left)
        (le_top.trans (RankHierarchy.stage_rankLevel θ))).trans
          (RankLevelUniqueness.rankLevel_unique θ A S)
    have hc : Δ ≤ v.nth i.val i.isLt ∈ᴮ S :=
      subst_congr_mem_right' hA (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hall : ∀ j : Fin n, Δ ≤ v.nth j.val j.isLt ∈ᴮ S := by
      intro j
      by_cases hj : j = i
      · simpa only [hj] using hc
      · exact inf_le_left.trans (hm j hj)
    have hp : Δ ≤ boolean_realize_bounded_formula (S := V β) ((v.concat S).concat G)
        (pureTrace φ .nil) .nil :=
      (le_inf le_rfl (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans
        (pureTrace_domain_congr φ v A S G hA)
    exact le_inf hc ((bv_biimp_iff.mp (reflectionOrdinal_pureTrace α φ v)
      (le_iInf hall)).mpr hp)
  apply bv_biimp_iff.mpr
  intro Δ hΔ
  constructor
  · intro h
    exact (le_inf hΔ h).trans forward
  · intro h
    have hall : ∀ j : Fin n, Δ ≤ v.nth j.val j.isLt ∈ᴮ S := by
      intro j
      by_cases hj : j = i
      · simpa only [hj] using h.trans inf_le_left
      · exact hΔ.trans (hm j hj)
    apply le_iSup_of_le S
    refine le_inf (le_top.trans (RankHierarchy.stage_rankLevel θ)) (le_inf (h.trans inf_le_left) ?_)
    exact (bv_biimp_iff.mp (reflectionOrdinal_pureTrace α φ v) (le_iInf hall)).mp
      (h.trans inf_le_right)

/-- The same result stated directly for the actual pure first-order formula. -/
theorem boundedDefinitionFormula_spec (α : Ordinal) {n}
    (φ : bounded_formula language n) (i : Fin n) (v : DVec (bSet β) n) {Γ : β}
    (hm : ∀ j : Fin n, j ≠ i → Γ ≤ v.nth j.val j.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α)) :
    Γ ≤ (boolean_realize_bounded_formula (S := V β)
      ((v.concat (check (reflectionOrdinal (β := β) α).toPSet)).concat
        (check (RankHierarchy.groundRank (reflectionOrdinal (β := β) α))))
      (boundedDefinitionFormula φ i) .nil ⇔
      ((v.nth i.val i.isLt ∈ᴮ RankHierarchy.stage (reflectionOrdinal (β := β) α)) ⊓
        realize φ v)) := by
  rw [boundedDefinitionFormula_realize]
  exact boundedDefinitionValue_spec α φ i v hm

noncomputable def tupleRank {n} (v : DVec (bSet β) n) : Ordinal :=
  ⨆ i : Fin n, Order.succ (dom (v.nth i.val i.isLt)).rank

theorem tuple_mem_reflection {n} (v : DVec (bSet β) n) (i : Fin n) :
    (⊤ : β) ≤ v.nth i.val i.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) (tupleRank v)) :=
  mem_of_mem_subset
    (RankHierarchy.subset_stage_of_le
      ((Ordinal.le_iSup _ i).trans (lt_reflectionOrdinal (tupleRank v)).le))
    (RankHierarchy.name_mem_succ_rank (v.nth i.val i.isLt))

/-- A unique expanded definition yields a genuine pure definition with only one
additional ordinal and one additional ground-set parameter. -/
theorem eliminate_unique_definition {n} (φ : bounded_formula language (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) {Γ : β}
    (hdef : Γ ≤ uniqueDefinitionValue φ p x) :
    ∃ (θ : Ordinal) (G : PSet) (ψ : bounded_formula L_ZFC (n + 3)),
      Γ ≤ (boolean_realize_bounded_formula (S := V β)
        (.cons x ((p.concat (check θ.toPSet)).concat (check G))) ψ .nil) ⊓
        ⨅ y : bSet β, imp
          (boolean_realize_bounded_formula (S := V β)
            (.cons y ((p.concat (check θ.toPSet)).concat (check G))) ψ .nil)
          (y =ᴮ x) := by
  let α := tupleRank (.cons x p)
  let θ := reflectionOrdinal (β := β) α
  let G := RankHierarchy.groundRank θ
  let ψ := boundedDefinitionFormula φ (0 : Fin (n + 1))
  have hm (y : bSet β) (j : Fin (n + 1)) (hj : j ≠ 0) :
      Γ ≤ (DVec.cons y p).nth j.val j.isLt ∈ᴮ RankHierarchy.stage θ := by
    revert hj
    refine Fin.cases ?_ (fun k _ => ?_) j
    · exact fun h => (h rfl).elim
    · exact le_top.trans (tuple_mem_reflection (.cons x p) k.succ)
  have hs (y : bSet β) := boundedDefinitionFormula_spec α φ
    (0 : Fin (n + 1)) (.cons y p) (hm y)
  refine ⟨θ, G, ψ, le_inf ?_ ?_⟩
  · apply (bv_biimp_iff.mp (hs x) le_rfl).mpr
    exact le_inf (le_top.trans (tuple_mem_reflection (.cons x p) 0))
      (hdef.trans inf_le_left)
  · apply le_iInf
    intro y
    apply bv_imp_iff.mpr
    intro Δ hΔ hy
    have hφ := ((bv_biimp_iff.mp (hs y) hΔ).mp hy).trans inf_le_right
    exact bv_imp_iff.mp ((hdef.trans inf_le_right).trans (iInf_le _ y)) hΔ hφ

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundDefinitionElimination

section Mod_Scotts_Arithmetic_Saturation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A uniform first-order set-theoretic predicate for countable saturation.
The semantic equivalence below uses genuine arithmetic formulas and their
finite parameter rows. It is a theorem about the standard `ZFSet` universe;
transfer to Boolean-valued models is a separate part of the consistency proof. -/

open FirstOrder FirstOrder.Language Erdos501.FOL Scotts.ModelTheory

namespace Scotts.Arithmetic.Saturation

open SetCodes SyntaxTrees TypeRows RowPredicates ElementaryMaps
open Scotts.SetTheory.SatisfactionCodes Scotts.SetTheory.AssignmentGraphs

noncomputable section

def sequenceGraph {c : Code.{0}} (r : ℕ → Row c) : ZFSet.{0} :=
  ZFSet.range fun i : ℕ => ZFSet.pair (natSet i) (r i).code

theorem pair_mem_sequenceGraph_iff {c : Code.{0}} (r : ℕ → Row c)
    (i : ℕ) (s : ZFSet.{0}) :
    ZFSet.pair (natSet i) s ∈ sequenceGraph r ↔ s = (r i).code := by
  constructor
  · intro h
    obtain ⟨j, hj⟩ := ZFSet.mem_range.mp h
    obtain ⟨he, hs⟩ := ZFSet.pair_inj.mp hj
    have hji := natSet_injective he
    subst j
    exact hs.symm
  · rintro rfl
    exact ZFSet.mem_range_self (f := fun j : ℕ => ZFSet.pair (natSet j) (r j).code) i

def RowSequence (D R : ZFSet.{0}) : Prop :=
  ∃ P, (∀ r ∈ P, ValidRow D r) ∧ TotalFunctionGraph ZFSet.omega P R

theorem rowSequence_sequenceGraph (c : Code.{0}) (r : ℕ → Row c) :
    RowSequence c.domain (sequenceGraph r) := by
  refine ⟨ZFSet.range fun i => (r i).code, ?_, ?_, ?_⟩
  · intro s hs
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hs
    exact (validRow_iff c _).mpr ⟨r i, rfl⟩
  · intro i hi
    obtain ⟨j, rfl⟩ := mem_omega_iff_natSet.mp hi
    exact ⟨(r j).code, ZFSet.mem_range_self j,
      (pair_mem_sequenceGraph_iff r j _).mpr rfl,
      fun s hs => (pair_mem_sequenceGraph_iff r j s).mp hs⟩
  · intro z hz
    obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨natSet i, natSet_mem_omega i, (r i).code, ZFSet.mem_range_self i, rfl⟩

theorem rowSequence_iff (c : Code.{0}) (R : ZFSet.{0}) :
    RowSequence c.domain R ↔ ∃ r : ℕ → Row c, sequenceGraph r = R := by
  constructor
  · rintro ⟨P, hP, hg⟩
    have hr : ∀ i : ℕ, ∃ r : Row c, ZFSet.pair (natSet i) r.code ∈ R := by
      intro i
      obtain ⟨s, hsP, hs, _⟩ := hg.1 (natSet i) (natSet_mem_omega i)
      obtain ⟨r, rfl⟩ := (validRow_iff c s).mp (hP s hsP)
      exact ⟨r, hs⟩
    choose r hr using hr
    refine ⟨r, ZFSet.ext fun z => ?_⟩
    constructor
    · intro hz
      obtain ⟨i, rfl⟩ := ZFSet.mem_range.mp hz
      exact hr i
    · intro hz
      obtain ⟨i, hi, s, _, rfl⟩ := hg.2 z hz
      obtain ⟨j, rfl⟩ := mem_omega_iff_natSet.mp hi
      obtain ⟨t, _, _, ht⟩ := hg.1 (natSet j) (natSet_mem_omega j)
      have hs : s = (r j).code := (ht s hz).trans (ht (r j).code (hr j)).symm
      exact (pair_mem_sequenceGraph_iff r j s).mpr hs
  · rintro ⟨r, rfl⟩
    exact rowSequence_sequenceGraph c r

def RowsHold (c : Code.{0}) (R I x : ZFSet.{0}) : Prop :=
  ∀ i ∈ I, ∀ r, ZFSet.pair i r ∈ R → RowTruth c.domain c.zero c.one c.add c.mul r x

theorem rowsHold_prefix_iff (c : Code.{0}) (r : ℕ → Row c) (k : ℕ) (x : c.domain) :
    RowsHold c (sequenceGraph r) (natSet k) x.val ↔ ∀ i < k, (r i).Realize x := by
  constructor
  · intro h i hi
    exact (rowTruth_iff c (r i) x).mp (h (natSet i) (natSet_mem_natSet.mpr hi)
      (r i).code ((pair_mem_sequenceGraph_iff r i _).mpr rfl))
  · intro h i hi s hs
    obtain ⟨j, rfl⟩ := mem_natSet_iff_fin.mp hi
    have hs' := (pair_mem_sequenceGraph_iff r j.val s).mp hs
    rw [hs']
    exact (rowTruth_iff c (r j.val) x).mpr (h j.val j.isLt)

theorem rowsHold_all_iff (c : Code.{0}) (r : ℕ → Row c) (x : c.domain) :
    RowsHold c (sequenceGraph r) ZFSet.omega x.val ↔ ∀ i, (r i).Realize x := by
  constructor
  · intro h i
    exact (rowTruth_iff c (r i) x).mp (h (natSet i) (natSet_mem_omega i)
      (r i).code ((pair_mem_sequenceGraph_iff r i _).mpr rfl))
  · intro h i hi s hs
    obtain ⟨j, rfl⟩ := mem_omega_iff_natSet.mp hi
    have hs' := (pair_mem_sequenceGraph_iff r j s).mp hs
    rw [hs']
    exact (rowTruth_iff c (r j) x).mpr (h j)

def SetSaturated (c : Code.{0}) : Prop :=
  ∀ R, RowSequence c.domain R →
    (∀ k ∈ ZFSet.omega, ∃ x ∈ c.domain, RowsHold c R k x) →
    ∃ x ∈ c.domain, RowsHold c R ZFSet.omega x

attribute [local instance] Code.decodedStructure

theorem setSaturated_iff (c : Code.{0}) :
    SetSaturated c ↔ CountablySaturated language c.domain := by
  rw [← prefixRowsSaturated_iff]
  constructor
  · intro h r hf
    have hfin : ∀ k ∈ ZFSet.omega, ∃ x ∈ c.domain,
        RowsHold c (sequenceGraph r) k x := by
      intro k hk
      obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hk
      obtain ⟨x, hx⟩ := hf n
      exact ⟨x.val, x.property, (rowsHold_prefix_iff c r n x).mpr hx⟩
    obtain ⟨x, hxD, hx⟩ := h (sequenceGraph r) (rowSequence_sequenceGraph c r) hfin
    exact ⟨⟨x, hxD⟩, (rowsHold_all_iff c r ⟨x, hxD⟩).mp hx⟩
  · intro h R hR hf
    obtain ⟨r, rfl⟩ := (rowSequence_iff c R).mp hR
    have hfin : ∀ k : ℕ, ∃ x : c.domain, ∀ i < k, (r i).Realize x := by
      intro k
      obtain ⟨x, hxD, hx⟩ := hf (natSet k) (natSet_mem_omega k)
      exact ⟨⟨x, hxD⟩, (rowsHold_prefix_iff c r k ⟨x, hxD⟩).mp hx⟩
    obtain ⟨x, hx⟩ := h r hfin
    exact ⟨x.val, x.property, (rowsHold_all_iff c r x).mpr hx⟩

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem saturatedFormula_realize_iff (c : Code.{0}) :
    saturatedFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] ↔
      SetSaturated c := by
  simp only [saturatedFormula, saturatedF, rowSequenceF, rowsHoldF,
    andF, allF, exF, allIn, exIn, impF, BoundedFormula.realize_inf,
    BoundedFormula.realize_all, BoundedFormula.realize_ex, BoundedFormula.realize_imp,
    validRowPredF_realize, rowTruthPredF_realize]
  simp [Scotts.FOL.Satisfaction.assignmentF, isFunF, appF, andF, allIn, exIn, allF, exF,
    impF, BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, memF_realize, eqF_realize, varT, pairT, omT,
    SetSaturated, RowSequence, RowsHold, TotalFunctionGraph]

/-- The uniform predicate expresses exactly countable saturation of the
decoded arithmetic structure, with respect to actual parameter formulas. -/
theorem saturatedFormula_iff (c : Code.{0}) :
    saturatedFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul] ↔
      CountablySaturated language c.domain :=
  (saturatedFormula_realize_iff c).trans (setSaturated_iff c)

end

end Scotts.Arithmetic.Saturation
end Mod_Scotts_Arithmetic_Saturation


