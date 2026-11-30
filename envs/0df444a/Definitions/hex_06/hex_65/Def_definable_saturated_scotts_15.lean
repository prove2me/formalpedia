-- Prove2me | Definitions.hex_06.hex_65.Def_definable_saturated_scotts_15
-- name    : definable_saturated_scotts_15
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:25:34.595284+00:00
-- url     : https://prove2.me/theorems/066537b7-ddb2-523e-a995-274e7b2bc26c
-- title:
--   Definable saturated arithmetic: forcing and category library (part 15)
-- statement:
--   Part 15 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Arithmetic.SyntaxRecognition, Scotts.Forcing.BoundedDefinitions, Scotts.Forcing.RankHierarchyGraph, Scotts.Forcing.PureBooleanSyntax, Scotts.Forcing.TupleAssignments, Scotts.Cohen.CoordinateAutoLimits, Scotts.Cohen.GenericStep, Scotts.Cohen.CoordinateGenericReal, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_64.hex_56.Def_definable_saturated_scotts_14
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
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
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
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
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.LocallyClosed
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_Arithmetic_SyntaxRecognition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A first-order syntax predicate recognizes exactly the finite arithmetic
formula trees. Accepted codes therefore always have genuine Mathlib formulas. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.Arithmetic.SyntaxRecognition

open SetCodes SyntaxTrees Satisfaction Scotts.SetTheory.SatisfactionCodes
open Scotts.SetTheory.AssignmentGraphs Scotts.SetTheory.FormulaTrees
open Scotts.FOL.Satisfaction (tagT)

namespace Sem

def constructorClosed (T F : ZFSet.{0}) : Prop :=
  Satisfaction.Sem.bot ∈ F ∧
  (∀ t ∈ T, ∀ s ∈ T, Satisfaction.Sem.equal t s ∈ F) ∧
  (∀ φ ∈ F, ∀ ψ ∈ F, Satisfaction.Sem.imp φ ψ ∈ F) ∧
  (∀ φ ∈ F, Satisfaction.Sem.all φ ∈ F)

def formulaCode (φ : ZFSet.{0}) : Prop :=
  ∀ T F, TermEvaluation.Sem.constructorClosed T → constructorClosed T F → φ ∈ F

end Sem

theorem allFormulaCodes_constructorClosed :
    Sem.constructorClosed TermEvaluation.allTermCodes allFormulaCodes := by
  refine ⟨code_mem_allFormulaCodes .falsum, ?_, ?_, ?_⟩
  · intro t ht s hs
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp ht
    obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hs
    exact code_mem_allFormulaCodes (.equal p q)
  · intro φ hφ ψ hψ
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp hφ
    obtain ⟨q, rfl⟩ := ZFSet.mem_range.mp hψ
    exact code_mem_allFormulaCodes (.imp p q)
  · intro φ hφ
    obtain ⟨p, rfl⟩ := ZFSet.mem_range.mp hφ
    exact code_mem_allFormulaCodes (.all p)

theorem code_mem_of_constructorClosed {T F : ZFSet.{0}}
    (hT : TermEvaluation.Sem.constructorClosed T) (hF : Sem.constructorClosed T F)
    (φ : FormulaTree) : φ.code ∈ F := by
  induction φ with
  | falsum => exact hF.1
  | equal t s =>
    exact hF.2.1 t.code (TermEvaluation.code_mem_of_constructorClosed hT t)
      s.code (TermEvaluation.code_mem_of_constructorClosed hT s)
  | imp φ ψ ihφ ihψ => exact hF.2.2.1 φ.code ihφ ψ.code ihψ
  | all φ ih => exact hF.2.2.2 φ.code ih

theorem formulaCode_iff (φ : ZFSet.{0}) : Sem.formulaCode φ ↔ ∃ p : FormulaTree, p.code = φ := by
  constructor
  · intro h
    exact ZFSet.mem_range.mp (h TermEvaluation.allTermCodes allFormulaCodes
      TermEvaluation.allTermCodes_constructorClosed allFormulaCodes_constructorClosed)
  · rintro ⟨p, rfl⟩ T F hT hF
    exact code_mem_of_constructorClosed hT hF p

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl
@[simp] private theorem std_empty (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.emptyset v = ∅ := rfl
@[simp] private theorem std_pow (v : Fin 1 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.powerset v = ZFSet.powerset (v 0) := rfl

private theorem realize_tagT (k n : ℕ) (v : Empty ⊕ Fin n → ZFSet.{0}) :
    (tagT k n).realize v = tag k := by
  induction k with
  | zero => simp [tagT, empT, tag]
  | succ k ih =>
    change ZFSet.powerset ((tagT k n).realize v) = tag (k + 1)
    rw [ih]
    simp [tag, Nat.cast_add, ZFSet.vonNeumann_add_one]

private theorem termConstructor_realize {e : Empty → ZFSet.{0}} (T : ZFSet.{0}) :
    TermEvaluation.constructorClosedFormula.Realize e ![T] ↔
      TermEvaluation.Sem.constructorClosed T := by
  rw [show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  exact TermEvaluation.constructorClosedFormula_realize_iff T

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem formulaCodeFormula_realize_iff (φ : ZFSet.{0}) :
    formulaCodeFormula.Realize default ![φ] ↔ Sem.formulaCode φ := by
  simp only [formulaCodeFormula, formulaCodeF, allF, BoundedFormula.realize_all,
    impF, BoundedFormula.realize_imp, andF, BoundedFormula.realize_inf,
    termConstructorClosedF, Scotts.FOL.Composition.predicateF_one_realize,
    termConstructor_realize]
  simp [constructorClosedF, botT, equalT, impT, allT, andsF, allIn, allF, impF, andF,
    memF, varT, pairT, empT, BoundedFormula.Realize, BoundedFormula.realize_inf,
    Relations.boundedFormula₂, Relations.boundedFormula,
    Sem.formulaCode, Sem.constructorClosed, Satisfaction.Sem.bot, Satisfaction.Sem.equal,
    Satisfaction.Sem.imp, Satisfaction.Sem.all, FormulaTree.code, realize_tagT]

theorem formulaCodeFormula_iff (φ : ZFSet.{0}) :
    formulaCodeFormula.Realize default ![φ] ↔ ∃ p : FormulaTree, p.code = φ :=
  (formulaCodeFormula_realize_iff φ).trans (formulaCode_iff φ)

attribute [local instance] Code.decodedStructure

/-- Every recognized code gives the satisfaction relation of a genuine
Mathlib arithmetic formula at the specified finite arity. -/
theorem recognized_code_has_formula {f : ZFSet.{0}}
    (hf : formulaCodeFormula.Realize default ![f]) (c : Code.{0}) (n : ℕ) :
    ∃ φ : language.Formula (Fin n), ∀ v : Fin n → c.domain,
      satisfactionFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul,
        f, natSet n, assignmentGraph fun i => (v i).val] ↔ φ.Realize v := by
  obtain ⟨p, rfl⟩ := (formulaCodeFormula_iff f).mp hf
  refine ⟨Scotts.FOL.Composition.freeFormula (p.toFormula n), fun v => ?_⟩
  exact (satisfactionFormula_tree_iff c p v).trans
    ((Scotts.FOL.Composition.freeFormula_realize (p.toFormula n) v).trans
      (p.toFormula_realize_iff v)).symm

end Scotts.Arithmetic.SyntaxRecognition
end Mod_Scotts_Arithmetic_SyntaxRecognition

section Mod_Scotts_Forcing_BoundedDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Unique definitions evaluated in a named set

A literal formula saying that precisely one member of a named domain satisfies
another literal formula defines an invariant name whenever its parameters are
fixed. This does not assume correctness or existence of a satisfaction certificate.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BoundedDefinitions

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

open Expanded

/-- Restrict an actual formula to the domain stored at parameter index `d`. -/
def boundedPredicateFormula {n : ℕ} (φ : bounded_formula L_ZFC (n + 1))
    (d : Fin n) : bounded_formula L_ZFC (n + 1) :=
  bd_and (mem' (bd_var ⟨0, by omega⟩) (bd_var ⟨d.val + 1, by omega⟩)) φ

theorem boundedPredicateFormula_realize {n : ℕ}
    (φ : bounded_formula L_ZFC (n + 1)) (d : Fin n)
    (p : DVec (bSet β) n) (x : bSet β) :
    Expanded.definitionValue (boundedPredicateFormula φ d) p x =
      (x ∈ᴮ p.nth d.val d.isLt) ⊓ Expanded.definitionValue φ p x := by
  rw [Expanded.definitionValue, boundedPredicateFormula, boolean_realize_bounded_formula_and]
  rfl

/-- The literal bounded biconditional appearing in the uniform OD definition. -/
noncomputable def boundedCharacterizationValue {n : ℕ}
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n)
    (A x : bSet β) : β :=
  (x ∈ᴮ A) ⊓ ⨅ y : bSet β, imp (y ∈ᴮ A)
    (_root_.biimp (Expanded.definitionValue φ p y) (y =ᴮ x))

theorem boundedCharacterization_unique {n : ℕ}
    (φ : bounded_formula L_ZFC (n + 1)) (d : Fin n)
    (p : DVec (bSet β) n) (x : bSet β) :
    boundedCharacterizationValue φ p (p.nth d.val d.isLt) x ≤
      Expanded.uniqueDefinitionValue (boundedPredicateFormula φ d) p x := by
  let Γ := boundedCharacterizationValue φ p (p.nth d.val d.isLt) x
  have hx : Γ ≤ x ∈ᴮ p.nth d.val d.isLt := inf_le_left
  have hclause (y : bSet β) : Γ ⊓ (y ∈ᴮ p.nth d.val d.isLt) ≤
      _root_.biimp (Expanded.definitionValue φ p y) (y =ᴮ x) := by
    exact (le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ y)))
      inf_le_right).trans bv_imp_elim
  have htrue : Γ ≤ Expanded.definitionValue φ p x := by
    have hb := (le_inf le_rfl hx).trans (hclause x)
    exact (le_inf (hb.trans inf_le_right) bv_refl).trans bv_imp_elim
  apply le_inf
  · rw [boundedPredicateFormula_realize]
    exact le_inf hx htrue
  · apply le_iInf
    intro y
    rw [← _root_.deduction]
    rw [boundedPredicateFormula_realize]
    have hm : Γ ⊓ ((y ∈ᴮ p.nth d.val d.isLt) ⊓ Expanded.definitionValue φ p y) ≤
        _root_.biimp (Expanded.definitionValue φ p y) (y =ᴮ x) :=
      (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (hclause y)
    exact (le_inf (hm.trans inf_le_left) (inf_le_right.trans inf_le_right)).trans
      bv_imp_elim

/-- Invariance follows from the actual formula and its bounded uniqueness clause. -/
theorem boundedCharacterization_fixed {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 1)) (d : Fin n)
    (p : DVec (bSet β) n) (x : bSet β) {Γ : β} (hΓ : σ Γ = Γ)
    (hp : ∀ i : Fin n, Γ ≤ mapName σ (p.nth i.val i.isLt) =ᴮ p.nth i.val i.isLt)
    (hdef : Γ ≤ boundedCharacterizationValue φ p (p.nth d.val d.isLt) x) :
    Γ ≤ mapName σ x =ᴮ x :=
  Expanded.uniquely_defined_fixed_of_forced_parameters σ (boundedPredicateFormula φ d)
    p x hΓ hp (hdef.trans (boundedCharacterization_unique φ d p x))

end Scotts.Forcing.BoundedDefinitions
end Mod_Scotts_Forcing_BoundedDefinitions

section Mod_Scotts_Forcing_RankHierarchyGraph
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The constructed hierarchy satisfies the literal rank-level predicate

The graph below is a genuine name with a set of ordinal-indexed entries. Its
evaluation at check ordinals is proved directly. This connects actual recursive
rank names to the first-order hierarchy formula, without assuming existence.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.RankHierarchy

open RankLevelUniqueness
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def graph (θ : Ordinal) : bSet β :=
  .mk (Shrink (Set.Iic θ))
    (fun i => let δ := (equivShrink (Set.Iic θ)).symm i
      pair (check δ.val.toPSet) (stage δ.val)) (fun _ => ⊤)

theorem mem_graph (θ : Ordinal) (z : bSet β) :
    (z ∈ᴮ graph θ) = ⨆ δ : Set.Iic θ, z =ᴮ pair (check δ.val.toPSet) (stage δ.val) := by
  change (⨆ i : Shrink (Set.Iic θ), (⊤ : β) ⊓
    (z =ᴮ pair (check ((equivShrink (Set.Iic θ)).symm i).val.toPSet)
      (stage ((equivShrink (Set.Iic θ)).symm i).val))) = _
  simp only [top_inf_eq]
  exact (equivShrink (Set.Iic θ)).symm.iSup_comp
    (g := fun δ : Set.Iic θ => z =ᴮ pair (check δ.val.toPSet) (stage δ.val))

private theorem check_ordinal_eq_bot {α δ : Ordinal} (h : α ≠ δ) :
    ((check α.toPSet : bSet β) =ᴮ check δ.toPSet) = ⊥ := by
  apply check_bv_eq_bot_of_not_equiv
  intro he
  apply h
  have hr := PSet.rank_congr he
  simpa only [Ordinal.rank_toPSet] using hr

theorem graph_at (θ δ : Ordinal) (hδ : δ ≤ θ) (V : bSet β) :
    (pair (check δ.toPSet) V ∈ᴮ graph θ) = (V =ᴮ stage δ) := by
  rw [mem_graph]
  apply le_antisymm
  · apply iSup_le
    intro γ
    by_cases he : δ = γ.val
    · exact he ▸ (pair_eq_pair_iff.mp le_rfl).2
    · exact (((pair_eq_pair_iff.mp le_rfl).1).trans_eq
        (check_ordinal_eq_bot he)).trans bot_le
  · apply le_iSup_of_le ⟨δ, hδ⟩
    exact pair_congr bv_refl le_rfl

private theorem inSuccessor_check {δ θ : Ordinal} (h : δ ≤ θ) :
    (⊤ : β) ≤ inSuccessorValue (check δ.toPSet) (check θ.toPSet) := by
  rcases lt_or_eq_of_le h with h | rfl
  · exact (check_mem (PSet.mk_mem_mk_of_lt h)).trans le_sup_left
  · exact bv_refl.trans le_sup_right

theorem graph_shape (θ : Ordinal) :
    (⊤ : β) ≤ hierarchyShapeValue (check θ.toPSet) (graph θ) := by
  apply le_iInf
  intro z
  rw [← deduction, top_inf_eq, mem_graph]
  apply iSup_le
  intro δ
  apply le_iSup_of_le (check δ.val.toPSet)
  apply le_inf (le_top.trans (inSuccessor_check δ.property))
  exact le_iSup_of_le (stage δ.val) le_rfl

private theorem total_at_check (θ δ : Ordinal) (hδ : δ ≤ θ) (i : bSet β) :
    (i =ᴮ check δ.toPSet) ≤ ⨆ V : bSet β,
      (pair i V ∈ᴮ graph θ) ⊓ ⨅ W : bSet β, imp (pair i W ∈ᴮ graph θ) (W =ᴮ V) := by
  apply le_iSup_of_le (stage δ)
  apply le_inf
  · exact subst_congr_mem_left' (bv_symm (pair_congr le_rfl bv_refl))
      ((show (⊤ : β) ≤ pair (check δ.toPSet) (stage δ) ∈ᴮ graph θ by
        rw [graph_at θ δ hδ]; exact bv_refl).trans' le_top)
  · apply le_iInf
    intro W
    rw [← deduction]
    have h := subst_congr_mem_left' (pair_congr inf_le_left bv_refl)
      (show (i =ᴮ check δ.toPSet) ⊓ (pair i W ∈ᴮ graph θ) ≤ pair i W ∈ᴮ graph θ from
        inf_le_right)
    simpa only [graph_at θ δ hδ] using h

theorem graph_total (θ : Ordinal) :
    (⊤ : β) ≤ hierarchyTotalValue (check θ.toPSet) (graph θ) := by
  apply le_iInf
  intro i
  rw [← deduction, top_inf_eq]
  apply sup_le
  · rw [check_unfold, mem_unfold]
    apply iSup_le
    intro j
    obtain ⟨δ, hδ, hj⟩ := Ordinal.mem_toPSet_iff.mp (PSet.func_mem θ.toPSet j)
    exact (bv_trans inf_le_right (check_bv_eq hj)).trans
      (total_at_check θ δ hδ.le i)
  · exact total_at_check θ θ le_rfl i

private theorem predecessor_ext (h x : bSet β) :
    B_ext (fun i => predecessorValue h i x) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_mem_right B_ext_const)

theorem predecessor_at_check (θ δ : Ordinal) (hδ : δ ≤ θ) (x : bSet β) :
    predecessorValue (graph θ) (check δ.toPSet) x = (x ∈ᴮ stage δ) := by
  apply le_antisymm
  · apply FiniteCheck.le_of_locally_le
    intro Γ hΓ hp
    obtain ⟨j, hj⟩ := nonzero_inf_of_nonzero_le_supr hΓ hp
    let Δ := Γ ⊓ ((j ∈ᴮ check δ.toPSet) ⊓
      ⨆ U : bSet β, (pair j U ∈ᴮ graph θ) ⊓ (x ⊆ᴮ U))
    have hΔ : ⊥ < Δ := hj
    obtain ⟨t, Δ₁, hΔ₁, h₁, ht⟩ := eq_check_of_mem_check hΔ
      (show Δ ≤ j ∈ᴮ check δ.toPSet from inf_le_right.trans inf_le_left)
    obtain ⟨γ, hγ, htγ⟩ := Ordinal.mem_toPSet_iff.mp (PSet.func_mem δ.toPSet t)
    have he : Δ₁ ≤ j =ᴮ check γ.toPSet := bv_trans ht (check_bv_eq htγ)
    have hex : Δ₁ ≤ ⨆ U : bSet β, (pair j U ∈ᴮ graph θ) ⊓ (x ⊆ᴮ U) :=
      h₁.trans (inf_le_right.trans inf_le_right)
    obtain ⟨U, hU⟩ := nonzero_inf_of_nonzero_le_supr hΔ₁ hex
    let Δ₂ := Δ₁ ⊓ ((pair j U ∈ᴮ graph θ) ⊓ (x ⊆ᴮ U))
    have hm : Δ₂ ≤ pair (check γ.toPSet) U ∈ᴮ graph θ :=
      subst_congr_mem_left' (pair_congr (inf_le_left.trans he) bv_refl)
        (inf_le_right.trans inf_le_left)
    have heU : Δ₂ ≤ U =ᴮ stage γ := by simpa only [graph_at θ γ (hγ.le.trans hδ)] using hm
    have hs : Δ₂ ≤ x ⊆ᴮ stage γ :=
      (le_inf (inf_le_right.trans inf_le_right) heU).trans subst_congr_subset_right
    exact ⟨Δ₂, hU, inf_le_left.trans (h₁.trans inf_le_left),
      mem_stage_of_subset hγ hs⟩
  · rw [mem_stage]
    apply iSup_le
    intro γ
    apply le_iSup_of_le (check γ.val.toPSet)
    apply le_inf (check_mem (PSet.mk_mem_mk_of_lt γ.property))
    apply le_iSup_of_le (stage γ.val)
    apply le_inf
    · rw [graph_at θ γ.val (γ.property.le.trans hδ)]
      exact bv_refl
    · exact le_rfl

theorem graph_recursion (θ : Ordinal) :
    (⊤ : β) ≤ hierarchyRecursionValue (graph θ) := by
  apply le_iInf
  intro i
  apply le_iInf
  intro V
  rw [← deduction, top_inf_eq, mem_graph]
  apply iSup_le
  intro δ
  apply le_iInf
  intro x
  rw [bv_biimp_iff]
  intro Γ hΓ
  have hi := (pair_eq_pair_iff.mp hΓ).1
  have hV := (pair_eq_pair_iff.mp hΓ).2
  constructor
  · intro hx
    have hs : Γ ≤ x ∈ᴮ stage δ.val := subst_congr_mem_right' hV hx
    have hp : Γ ≤ predecessorValue (graph θ) (check δ.val.toPSet) x := by
      rwa [predecessor_at_check θ δ.val δ.property]
    exact (le_inf (bv_symm hi) hp).trans
      (predecessor_ext (graph θ) x (check δ.val.toPSet) i)
  · intro hp
    have hs := (le_inf hi hp).trans
      (predecessor_ext (graph θ) x i (check δ.val.toPSet))
    dsimp only at hs
    rw [predecessor_at_check θ δ.val δ.property] at hs
    exact subst_congr_mem_right' (bv_symm hV) hs

/-- The constructed graph satisfies all clauses of the actual hierarchy predicate. -/
theorem graph_hierarchy (θ : Ordinal) :
    (⊤ : β) ≤ hierarchyValue (check θ.toPSet) (graph θ) :=
  le_inf (graph_total θ) (le_inf (graph_shape θ) (graph_recursion θ))

/-- Existence for the literal rank-level predicate at every check ordinal. -/
theorem stage_rankLevel (θ : Ordinal) :
    (⊤ : β) ≤ rankLevelValue (check θ.toPSet) (stage θ) := by
  apply le_iSup_of_le (graph θ)
  apply le_inf (graph_hierarchy θ)
  rw [graph_at θ θ le_rfl]
  exact bv_refl

end Scotts.Forcing.RankHierarchy
end Mod_Scotts_Forcing_RankHierarchyGraph

section Mod_Scotts_Forcing_PureBooleanSyntax
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Membership-only syntax with direct Boolean semantics.  This syntax is an
intermediate representation for eliminating the interpreted set functions; no
standard-model semantic transfer is used. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.PureBooleanSyntax

inductive Formula : ℕ → Type
  | falsum {n : ℕ} : Formula n
  | equal {n : ℕ} (i j : Fin n) : Formula n
  | mem {n : ℕ} (i j : Fin n) : Formula n
  | imp {n : ℕ} (p q : Formula n) : Formula n
  | all {n : ℕ} (p : Formula (n + 1)) : Formula n

variable {n : ℕ}

def Formula.neg (p : Formula n) : Formula n := .imp p .falsum
def Formula.conj (p q : Formula n) : Formula n := (Formula.imp p q.neg).neg
def Formula.disj (p q : Formula n) : Formula n := .imp p.neg q
def Formula.iff (p q : Formula n) : Formula n := (Formula.imp p q).conj (.imp q p)
def Formula.ex (p : Formula (n + 1)) : Formula n := (Formula.all p.neg).neg

def Formula.rename : {n : ℕ} → Formula n → {m : ℕ} → (Fin n → Fin m) → Formula m
  | _, .falsum, _, _ => .falsum
  | _, .equal i j, _, f => .equal (f i) (f j)
  | _, .mem i j, _, f => .mem (f i) (f j)
  | _, .imp p q, _, f => .imp (p.rename f) (q.rename f)
  | _, .all p, _, f => .all (p.rename (NativeRenaming.lift f))

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def Formula.value : {n : ℕ} → Formula n → (Fin n → bSet β) → β
  | _, .falsum, _ => ⊥
  | _, .equal i j, v => v i =ᴮ v j
  | _, .mem i j, v => v i ∈ᴮ v j
  | _, .imp p q, v => _root_.imp (p.value v) (q.value v)
  | _, .all p, v => ⨅ x, p.value (Fin.cons x v)

@[simp] theorem value_neg {n} (p : Formula n) (v : Fin n → bSet β) :
    p.neg.value v = (p.value v)ᶜ := by simp [Formula.neg, Formula.value, imp]

@[simp] theorem value_conj {n} (p q : Formula n) (v : Fin n → bSet β) :
    (p.conj q).value v = p.value v ⊓ q.value v := by
  simp [Formula.conj, Formula.value, imp]

@[simp] theorem value_disj {n} (p q : Formula n) (v : Fin n → bSet β) :
    (p.disj q).value v = p.value v ⊔ q.value v := by
  simp [Formula.disj, Formula.value, imp]

@[simp] theorem value_iff {n} (p q : Formula n) (v : Fin n → bSet β) :
    (p.iff q).value v = (p.value v ⇔ q.value v) := by
  simp [Formula.iff, Formula.value, _root_.biimp]

@[simp] theorem value_ex {n} (p : Formula (n + 1)) (v : Fin n → bSet β) :
    p.ex.value v = ⨆ x, p.value (Fin.cons x v) := by
  simp [Formula.ex, Formula.value, compl_iInf]

theorem value_rename : ∀ {n} (p : Formula n) {m} (f : Fin n → Fin m)
    (v : Fin m → bSet β), (p.rename f).value v = p.value (v ∘ f)
  | _, .falsum, _, _, _ => rfl
  | _, .equal _ _, _, _, _ => rfl
  | _, .mem _ _, _, _, _ => rfl
  | _, .imp p q, _, f, v => by simp only [Formula.rename, Formula.value, value_rename]
  | _, .all p, _, f, v => by
    simp only [Formula.rename, Formula.value, value_rename]
    apply iInf_congr
    intro x
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    rfl

def Formula.native : {n : ℕ} → Formula n → bounded_formula L_ZFC n
  | _, .falsum => .bd_falsum
  | _, .equal i j => .bd_equal (.bd_var i) (.bd_var j)
  | _, .mem i j => .bd_apprel (.bd_apprel (.bd_rel .ε) (.bd_var i)) (.bd_var j)
  | _, .imp p q => .bd_imp p.native q.native
  | _, .all p => .bd_all p.native

theorem native_realize : ∀ {n} (p : Formula n) (v : DVec (bSet β) n),
    boolean_realize_bounded_formula (S := V β) v p.native .nil =
      p.value (fun i => v.nth i.val i.isLt)
  | _, .falsum, _ => rfl
  | _, .equal _ _, _ => rfl
  | _, .mem _ _, _ => rfl
  | _, .imp p q, v => by
    simp only [Formula.native, boolean_realize_bounded_formula, Formula.value]
    erw [native_realize p v, native_realize q v]
  | _, .all p, v => by
    change (⨅ x : bSet β, boolean_realize_bounded_formula (S := V β) (.cons x v)
      p.native .nil) = _
    simp only [Formula.value]
    apply iInf_congr
    intro x
    erw [native_realize]
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    rfl

end Scotts.Forcing.PureBooleanSyntax
end Mod_Scotts_Forcing_PureBooleanSyntax

section Mod_Scotts_Forcing_TupleAssignments
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Canonical finite tuple graphs satisfy the actual Boolean assignment clauses. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.TupleAssignments

open AssignmentLocalization FiniteCheck
open Scotts.SetTheory.SatisfactionCodes Scotts.SetTheory.AssignmentGraphs

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem check_nat_ne {i j : ℕ} (h : i ≠ j) :
    ((check (PSet.ofNat i) : bSet β) =ᴮ check (PSet.ofNat j)) = ⊥ := by
  apply check_bv_eq_bot_of_not_equiv
  intro he
  apply h
  apply natSet_injective
  exact (natSet_eq_mk_ofNat i).trans ((ZFSet.sound he).trans (natSet_eq_mk_ofNat j).symm)

/-- The graph of a tuple has the expected exact evaluation, without any assumed function predicate. -/
theorem tupleGraph_pair_value {n : ℕ} (v : Fin n → bSet β) (i : Fin n) (x : bSet β) :
    pair (check (PSet.ofNat i.val)) x ∈ᴮ tupleGraph v = x =ᴮ v i := by
  rw [mem_tupleGraph]
  apply le_antisymm
  · apply iSup_le; intro j
    by_cases hij : i = j
    · subst j
      exact eq_of_eq_pair_right
    · have hn : i.val ≠ j.val := fun he => hij (Fin.ext he)
      exact (eq_of_eq_pair_left.trans_eq (check_nat_ne hn)).trans bot_le
  · exact le_iSup_of_le i (pair_congr bv_refl le_rfl)

theorem tupleGraph_pair_outside {n i : ℕ} (v : Fin n → bSet β) (hi : n ≤ i) (x : bSet β) :
    pair (check (PSet.ofNat i)) x ∈ᴮ tupleGraph v = ⊥ := by
  rw [mem_tupleGraph]
  apply le_antisymm _ bot_le
  apply iSup_le; intro j
  exact eq_of_eq_pair_left.trans_eq (check_nat_ne (by omega : i ≠ j.val))

theorem tupleGraph_assignment {n : ℕ} (A : bSet β) (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ A) : Γ ≤ assignmentValue (check (domainP n)) A (tupleGraph v) := by
  apply le_inf
  · apply le_iInf; intro x; rw [← deduction]
    apply le_of_locally_le
    intro Δ hΔ hle
    obtain ⟨i, Θ, hΘ, hΘΔ, hi⟩ := eq_check_of_mem_check hΔ (hle.trans inf_le_right)
    refine ⟨Θ, hΘ, hΘΔ, ?_⟩
    apply le_iSup_of_le (v i)
    refine le_inf (hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))) (le_inf ?_ ?_)
    · exact subst_congr_mem_left' (pair_congr (bv_symm hi) bv_refl)
        (show Θ ≤ pair (check (PSet.ofNat i.val)) (v i) ∈ᴮ tupleGraph v by
          exact bv_refl.trans_eq (tupleGraph_pair_value v i (v i)).symm)
    · apply le_iInf; intro y; rw [← deduction]
      have hy : Θ ⊓ (pair x y ∈ᴮ tupleGraph v) ≤
          pair (check (PSet.ofNat i.val)) y ∈ᴮ tupleGraph v :=
        subst_congr_mem_left' (pair_congr (inf_le_left.trans hi) bv_refl) inf_le_right
      exact hy.trans_eq (tupleGraph_pair_value v i y)
  · apply le_iInf; intro z; rw [← deduction, mem_tupleGraph, inf_iSup_eq]
    apply iSup_le; intro i
    apply le_iSup_of_le (check (PSet.ofNat i.val))
    apply le_inf (mem_check_of_mem (x := domainP n) (i := i))
    apply le_iSup_of_le (v i)
    exact le_inf (inf_le_left.trans (hv i)) inf_le_right

theorem tupleGraph_snoc {n : ℕ} (v : Fin n → bSet β) (x : bSet β) :
    (⊤ : β) ≤ tupleGraph (Fin.snoc v x) =ᴮ
      bSet.insert1 (pair (check (PSet.ofNat n)) x) (tupleGraph v) := by
  apply mem_ext
  · apply le_iInf; intro z; rw [← deduction, mem_tupleGraph, inf_iSup_eq]
    apply iSup_le; intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last, Fin.val_last]
      have hm : z ∈ᴮ bSet.insert1 (pair (check (PSet.ofNat n)) x) (tupleGraph v) =
          (z =ᴮ pair (check (PSet.ofNat n)) x) ⊔ (z ∈ᴮ tupleGraph v) := mem_insert1
      exact (inf_le_right.trans le_sup_left).trans_eq hm.symm
    · simp only [Fin.snoc_castSucc, Fin.val_castSucc]
      have hm : (⊤ : β) ⊓ (z =ᴮ pair (check (PSet.ofNat j.val)) (v j)) ≤ z ∈ᴮ tupleGraph v := by
        rw [mem_tupleGraph]
        exact le_iSup_of_le j inf_le_right
      have hins : z ∈ᴮ bSet.insert1 (pair (check (PSet.ofNat n)) x) (tupleGraph v) =
          (z =ᴮ pair (check (PSet.ofNat n)) x) ⊔ (z ∈ᴮ tupleGraph v) := mem_insert1
      exact (hm.trans le_sup_right).trans_eq hins.symm
  · apply le_iInf; intro z; rw [← deduction]
    have hm : z ∈ᴮ bSet.insert1 (pair (check (PSet.ofNat n)) x) (tupleGraph v) =
        (z =ᴮ pair (check (PSet.ofNat n)) x) ⊔ (z ∈ᴮ tupleGraph v) := mem_insert1
    rw [hm, inf_sup_left, mem_tupleGraph, mem_tupleGraph]
    apply sup_le
    · apply le_iSup_of_le (Fin.last n)
      simpa only [Fin.snoc_last, Fin.val_last] using
        (show (⊤ : β) ⊓ (z =ᴮ pair (check (PSet.ofNat n)) x) ≤
          z =ᴮ pair (check (PSet.ofNat n)) x from inf_le_right)
    · rw [inf_iSup_eq]
      apply iSup_le; intro i
      apply le_iSup_of_le i.castSucc
      simpa only [Fin.snoc_castSucc, Fin.val_castSucc] using
        (show (⊤ : β) ⊓ (z =ᴮ pair (check (PSet.ofNat i.val)) (v i)) ≤
          z =ᴮ pair (check (PSet.ofNat i.val)) (v i) from inf_le_right)

theorem domainP_check_ofNat (n : ℕ) :
    (⊤ : β) ≤ check (domainP n) =ᴮ check (PSet.ofNat n) :=
  check_bv_eq (ZFSet.exact ((domainP_mk n).trans (natSet_eq_mk_ofNat n)))

theorem successor_domainP (n : ℕ) :
    (⊤ : β) ≤ bSet.insert1 (check (domainP n)) (check (domainP n)) =ᴮ
      check (domainP (n + 1)) := by
  have h := B_congr_succ (domainP_check_ofNat (β := β) n)
  change (⊤ : β) ≤ bSet.succ (check (domainP n)) =ᴮ check (domainP (n + 1))
  apply bv_trans h
  rw [← check_succ_eq_succ_check]
  exact bv_symm (domainP_check_ofNat (n + 1))

theorem append_tupleGraph {n : ℕ} (v : Fin n → bSet β) (x : bSet β) :
    (⊤ : β) ≤ bSet.insert1 (pair (check (domainP n)) x) (tupleGraph v) =ᴮ
      tupleGraph (Fin.snoc v x) :=
  bv_trans (subst_congr_insert1_left' (pair_congr (domainP_check_ofNat n) bv_refl))
    (bv_symm (tupleGraph_snoc v x))

end Scotts.Forcing.TupleAssignments
end Mod_Scotts_Forcing_TupleAssignments

section Mod_Scotts_Cohen_CoordinateAutoLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Coherent automorphisms on an arbitrary coordinate union

The union need not cover all ambient coordinates. Extend each stage independently by the
identity outside the union; the enlarged stages do cover all coordinates, so the actual
finite-condition limit theorem applies. Restriction gives the needed local limit without
assuming that the uncompleted union of the stages is already a complete algebra.
-/

open Scotts.Forcing

namespace Scotts.Cohen

universe u v
variable {I : Type u} {K : Type v}

theorem eq_on_coordinateFactor_of_bits (s : Set I) (g h : Algebra I ≃o Algebra I)
    (heq : ∀ i ∈ s, g (coordinateBit i) = h (coordinateBit i))
    (b : coordinateFactor s) : g b.val = h b.val := by
  have hf : ∀ i ∈ s, (g.trans h.symm) (coordinateBit i) = coordinateBit i := by
    intro i hi
    change h.symm (g (coordinateBit i)) = coordinateBit i
    rw [heq i hi, OrderIso.symm_apply_apply]
  have hb := fixed_of_coordinateBits (g.trans h.symm) hf b.property
  change h.symm (g b.val) = b.val at hb
  have hb' := congrArg h hb
  rwa [OrderIso.apply_symm_apply] at hb'

/-- A coordinate-factor preserving ambient automorphism also preserves its positive part. -/
theorem image_positiveCoordinateFactor (s : Set I) (g : Algebra I ≃o Algebra I)
    (hg : ∀ b, Supports s (g b).val ↔ Supports s b.val) :
    g '' positiveCoordinateFactor s = positiveCoordinateFactor s := by
  apply (image_eq_self_iff_mem _ _).mpr
  intro b
  change (Supports s (g b).val ∧ ⊥ < g b) ↔ (Supports s b.val ∧ ⊥ < b)
  rw [hg b]
  have hpos : ⊥ < g b ↔ ⊥ < b := by
    conv_lhs => lhs; rw [← g.map_bot]
    exact g.lt_iff_lt
  rw [hpos]

/-- Complete any coherent directed system of coordinate-factor automorphisms. The output
is an actual ambient automorphism, preserves the union factor, and fixes its complement. -/
theorem exists_coordinate_union_extension [SemilatticeSup K] [Nonempty K]
    (S : K → Set I) (hS : Monotone S)
    (σ : ∀ k, coordinateFactor (S k) ≃o coordinateFactor (S k))
    (hσ : ∀ i j (hij : i ≤ j) (b : coordinateFactor (S i)),
      (σ j (includeCoordinateFactor (hS hij) b)).val = (σ i b).val) :
    ∃ Φ : Algebra I ≃o Algebra I,
      (∀ k (b : coordinateFactor (S k)), Φ b.val = (σ k b).val) ∧
      (∀ b, Supports (⋃ k, S k) (Φ b).val ↔ Supports (⋃ k, S k) b.val) ∧
      ∀ b : coordinateFactor ((⋃ k, S k)ᶜ), Φ b.val = b.val := by
  classical
  let T := ⋃ k, S k
  let R := fun k => S k ∪ Tᶜ
  let a := fun k => factorAutoExtension (S k) (σ k)
  have hR : Monotone R := by
    intro i j hij
    exact Set.union_subset_union (hS hij) Set.Subset.rfl
  have hcover : ∀ i : I, ∃ k, i ∈ R k := by
    intro i
    by_cases hi : i ∈ T
    · obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
      exact ⟨k, Or.inl hik⟩
    · exact ⟨Classical.arbitrary K, Or.inr hi⟩
  have haR : ∀ k b, Supports (R k) (a k b).val ↔ Supports (R k) b.val :=
    fun k => factorAutoExtension_preserves_superset (S k) (R k) Set.subset_union_left (σ k)
  have haa : ∀ i j (hij : i ≤ j) (b : coordinateFactor (R i)), a j b.val = a i b.val := by
    intro i j hij b
    apply eq_on_coordinateFactor_of_bits (R i) (a j) (a i) _ b
    intro k hk
    rcases hk with hk | hk
    · change factorAutoExtension (S j) (σ j) (coordinateBit k) =
        factorAutoExtension (S i) (σ i) (coordinateBit k)
      rw [factorAutoExtension_apply (S j) (σ j)
        ⟨coordinateBit k, coordinateBit_supported (hS hij hk)⟩]
      rw [factorAutoExtension_apply (S i) (σ i)
        ⟨coordinateBit k, coordinateBit_supported hk⟩]
      exact hσ i j hij ⟨coordinateBit k, coordinateBit_supported hk⟩
    · have hki : k ∉ S i := fun h => hk (Set.mem_iUnion.mpr ⟨i, h⟩)
      have hkj : k ∉ S j := fun h => hk (Set.mem_iUnion.mpr ⟨j, h⟩)
      change factorAutoExtension (S j) (σ j) (coordinateBit k) =
        factorAutoExtension (S i) (σ i) (coordinateBit k)
      rw [factorAutoExtension_complement (S j) (σ j)
        ⟨coordinateBit k, coordinateBit_supported hkj⟩]
      rw [factorAutoExtension_complement (S i) (σ i)
        ⟨coordinateBit k, coordinateBit_supported hki⟩]
  let F : CoherentSystem (Algebra I) (Algebra I) K := {
    source := fun k => positiveCoordinateFactor (R k)
    target := fun k => positiveCoordinateFactor (R k)
    source_mono := fun _ _ hij _ hb => ⟨hb.1.mono (hR hij), hb.2⟩
    target_mono := fun _ _ hij _ hb => ⟨hb.1.mono (hR hij), hb.2⟩
    iso := fun k => imageOntoOrderIso (a k) _ _ (image_positiveCoordinateFactor (R k) (a k) (haR k))
    coherent := fun i j hij b => haa i j hij ⟨b.val, b.property.1⟩ }
  obtain ⟨Φ, hΦ, _⟩ := exists_unique_coordinate_limit_iso R R hR hR hcover hcover F
    (fun _ => rfl) (fun _ => rfl)
  have hΦR : ∀ k (b : coordinateFactor (R k)), Φ b.val = a k b.val := by
    intro k b
    by_cases hb : b.val = ⊥
    · rw [hb, Φ.map_bot, (a k).map_bot]
    · exact hΦ k ⟨b.val, b.property, bot_lt_iff_ne_bot.mpr hb⟩
  have hΦS : ∀ k (b : coordinateFactor (S k)), Φ b.val = (σ k b).val := by
    intro k b
    exact (hΦR k (includeCoordinateFactor Set.subset_union_left b)).trans
      (factorAutoExtension_apply (S k) (σ k) b)
  have hf : ∀ i ∈ T, Supports T (Φ (coordinateBit i)).val := by
    intro i hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    rw [hΦS k ⟨coordinateBit i, coordinateBit_supported hik⟩]
    exact (σ k ⟨coordinateBit i, coordinateBit_supported hik⟩).property.mono
      (Set.subset_iUnion S k)
  have hi : ∀ i ∈ T, Supports T (Φ.symm (coordinateBit i)).val := by
    intro i hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    let b : coordinateFactor (S k) := ⟨coordinateBit i, coordinateBit_supported hik⟩
    have heq : Φ.symm (coordinateBit i) = ((σ k).symm b).val := by
      apply Φ.injective
      rw [OrderIso.apply_symm_apply, hΦS k, OrderIso.apply_symm_apply]
    rw [heq]
    exact ((σ k).symm b).property.mono (Set.subset_iUnion S k)
  refine ⟨Φ, hΦS, ?_, ?_⟩
  · intro b
    constructor
    · intro hb
      have h := supports_image_of_coordinateBits Φ.symm hi hb
      rw [OrderIso.symm_apply_apply] at h
      exact h
    · exact supports_image_of_coordinateBits Φ hf
  · intro b
    let k := Classical.arbitrary K
    have hbR : Supports (R k) b.val.val := b.property.mono Set.subset_union_right
    have hbcomp : Supports (S k)ᶜ b.val.val := b.property.mono
      (Set.compl_subset_compl.mpr (Set.subset_iUnion S k))
    exact (hΦR k ⟨b.val, hbR⟩).trans
      (factorAutoExtension_complement (S k) (σ k) ⟨b.val, hbcomp⟩)

/-- The actual automorphism on the completed union factor, retaining every stage map. -/
theorem exists_coordinate_union_auto [SemilatticeSup K] [Nonempty K]
    (S : K → Set I) (hS : Monotone S)
    (σ : ∀ k, coordinateFactor (S k) ≃o coordinateFactor (S k))
    (hσ : ∀ i j (hij : i ≤ j) (b : coordinateFactor (S i)),
      (σ j (includeCoordinateFactor (hS hij) b)).val = (σ i b).val) :
    ∃ Φ : coordinateFactor (⋃ k, S k) ≃o coordinateFactor (⋃ k, S k),
      ∀ k (b : coordinateFactor (S k)),
        (Φ (includeCoordinateFactor (Set.subset_iUnion S k) b)).val = (σ k b).val := by
  obtain ⟨Φ, hΦ, hpres, _⟩ := exists_coordinate_union_extension S hS σ hσ
  exact ⟨restrictFactorAuto (⋃ k, S k) Φ hpres, hΦ⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateAutoLimits

section Mod_Scotts_Cohen_GenericStep
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# A permanent step in the simultaneous generic-family construction

A countable collection of current coordinate-factor automorphisms can process one
genericity requirement simultaneously. The output records the relevant argument values
inside the new domains. Consequently its witness, or its disagreement with the required
base action, survives every subsequent extension of the partial maps.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u}

theorem image_symm_eq_self {α : Type*} [PartialOrder α] (g : α ≃o α) (C : Set α)
    (h : g '' C = C) : g.symm '' C = C := by
  have h' := congrArg (Set.image g.symm) h
  rw [symm_image_image] at h'
  exact h'.symm

/-- Process one simultaneous requirement on countably many rows. The disjunction is
between a permanently incompatible base value and one common placement whose prescribed
action is permanently fixed on the entire placed complete factor. -/
theorem exists_permanent_requirement_step [Uncountable I] {K : Type*} [Countable K]
    (p : K → Set I) (hp : ∀ k, (p k).Countable)
    (u₀ : ∀ k, coordinateFactor (p k) ≃o coordinateFactor (p k))
    (q : K → Algebra I ≃o Algebra I)
    (s t : Set I) (ht : t.Countable) (hst : s ⊆ t) (w : Algebra I ≃o Algebra I)
    (ρ : K → (w '' coordinateFactor s) ≃o (w '' coordinateFactor s))
    (τ : K → (w '' coordinateFactor t) ≃o (w '' coordinateFactor t))
    (hτ : ∀ k (b : w '' coordinateFactor s) (hb : b.val ∈ w '' coordinateFactor t),
      (τ k ⟨b.val, hb⟩).val = (ρ k b).val) :
    ∃ E : Set I, ∃ _ : E.Countable, ∃ hpE : ∀ k, p k ⊆ E,
      ∃ u : K → coordinateFactor E ≃o coordinateFactor E,
        (∀ k (b : coordinateFactor (p k)),
          (u k (includeCoordinateFactor (hpE k) b)).val = (u₀ k b).val) ∧
        ((∃ k, ∃ b : w '' coordinateFactor s, ∃ hb : q k b.val ∈ coordinateFactor E,
            (u k ⟨q k b.val, hb⟩).val ≠ (ρ k b).val) ∨
          ∃ a : Algebra I ≃o Algebra I,
            (∀ b : w '' coordinateFactor s, a b.val = b.val) ∧
            ∀ k (b : w '' coordinateFactor t),
              ∃ hb : q k (a b.val) ∈ coordinateFactor E,
                (u k ⟨q k (a b.val), hb⟩).val = a (τ k b).val) := by
  classical
  choose û hû using fun k =>
    exists_countable_coordinateFactor_extension (p k) (p k) (hp k) (hp k) (u₀ k)
  let Γ := Set.range q ∪ Set.range û ∪ {w}
  have hΓ : Γ.Countable :=
    ((Set.countable_range q).union (Set.countable_range û)).union (Set.countable_singleton w)
  have hseed : (t ∪ ⋃ k, p k).Countable :=
    ht.union (Set.countable_iUnion hp)
  obtain ⟨E, hE, hseedE, hEinv⟩ :=
    exists_countable_invariant_coordinateFactor Γ hΓ (t ∪ ⋃ k, p k) hseed
  have htE : t ⊆ E := Set.Subset.trans Set.subset_union_left hseedE
  have hsE : s ⊆ E := hst.trans htE
  have hpE : ∀ k, p k ⊆ E := by
    intro k i hi
    exact hseedE (Or.inr (Set.mem_iUnion.mpr ⟨k, hi⟩))
  have hqE : ∀ k, q k '' coordinateFactor E = coordinateFactor E :=
    fun k => hEinv (q k) (Or.inl (Or.inl ⟨k, rfl⟩))
  have hûE : ∀ k, û k '' coordinateFactor E = coordinateFactor E :=
    fun k => hEinv (û k) (Or.inl (Or.inr ⟨k, rfl⟩))
  have hwE : w '' coordinateFactor E = coordinateFactor E :=
    hEinv w (Or.inr rfl)
  have hCE : w '' coordinateFactor s ⊆ coordinateFactor E := by
    calc
      w '' coordinateFactor s ⊆ w '' coordinateFactor E :=
        Set.image_mono (fun _ hb => hb.mono hsE)
      _ = coordinateFactor E := hwE
  by_cases hagree : ∀ k (b : w '' coordinateFactor s), û k (q k b.val) = (ρ k b).val
  · let D : PresentedFactor I := ⟨t, ht, w⟩
    choose τ' hτ' using fun k => PresentedFactor.exists_extension D D (τ k)
    let σ := fun k => (q k).trans (û k)
    have hσbase : ∀ k, σ k '' (w '' coordinateFactor s) = w '' coordinateFactor s :=
      fun k => extension_image (ρ k) (σ k) (hagree k)
    have hσE : ∀ k, σ k '' (w '' coordinateFactor E) = w '' coordinateFactor E := by
      intro k
      rw [hwE, trans_image, hqE k, hûE k]
    have hτσ : ∀ k, ∀ b ∈ w '' coordinateFactor s, σ k b = τ' k b := by
      intro k b hb
      have hbt : b ∈ w '' coordinateFactor t :=
        Set.image_mono (fun _ hc => hc.mono hst) hb
      calc
        σ k b = (ρ k ⟨b, hb⟩).val := hagree k ⟨b, hb⟩
        _ = (τ k ⟨b, hbt⟩).val := (hτ k ⟨b, hb⟩ hbt).symm
        _ = τ' k b := (hτ' k ⟨b, hbt⟩).symm
    obtain ⟨U, a, g, hU, _hUE, hafix, haimage, hg⟩ :=
      simultaneous_presented_factor_amalgamation s E s t (ht.mono hst) hE ht hsE hst
        w w rfl σ τ' hσbase hσE
        (fun k => extension_image (τ k) (τ' k) (hτ' k)) hτσ
    let Γ' := Set.range g ∪ Set.range q ∪ {w}
    have hΓ' : Γ'.Countable :=
      ((Set.countable_range g).union (Set.countable_range q)).union (Set.countable_singleton w)
    obtain ⟨F, hF, hEUF, hFinv⟩ :=
      exists_countable_invariant_coordinateFactor Γ' hΓ' (E ∪ U) (hE.union hU)
    have hEF : E ⊆ F := Set.subset_union_left.trans hEUF
    have hUF : U ⊆ F := Set.subset_union_right.trans hEUF
    have hpF : ∀ k, p k ⊆ F := fun k => (hpE k).trans hEF
    have hgF : ∀ k, g k '' coordinateFactor F = coordinateFactor F :=
      fun k => hFinv (g k) (Or.inl (Or.inl ⟨k, rfl⟩))
    have hqF : ∀ k, q k '' coordinateFactor F = coordinateFactor F :=
      fun k => hFinv (q k) (Or.inl (Or.inr ⟨k, rfl⟩))
    have hwF : w '' coordinateFactor F = coordinateFactor F := hFinv w (Or.inr rfl)
    let v := fun k => (q k).symm.trans (g k)
    have hvF : ∀ k, v k '' coordinateFactor F = coordinateFactor F := by
      intro k
      rw [trans_image, image_symm_eq_self _ _ (hqF k), hgF k]
    have hvE : ∀ k (b : coordinateFactor E), v k b.val = û k b.val := by
      intro k b
      have hqbin : (q k).symm b.val ∈ coordinateFactor E :=
        ((image_eq_self_iff_mem _ _).mp (image_symm_eq_self _ _ (hqE k)) b.val).mpr b.property
      have hqbin' : (q k).symm b.val ∈ w '' coordinateFactor E := by
        rw [hwE]
        exact hqbin
      change g k ((q k).symm b.val) = û k b.val
      rw [(hg k).2.1 _ hqbin']
      change û k (q k ((q k).symm b.val)) = û k b.val
      rw [OrderIso.apply_symm_apply]
    let u := fun k => imageOntoOrderIso (v k) _ _ (hvF k)
    refine ⟨F, hF, hpF, u, ?_, Or.inr ⟨a, ?_, ?_⟩⟩
    · intro k b
      exact (hvE k (includeCoordinateFactor (hpE k) b)).trans (hû k b)
    · intro b
      exact hafix b.val b.property
    · intro k b
      have hab : a b.val ∈ w '' coordinateFactor (s ∪ U) := by
        rw [← haimage]
        exact Set.mem_image_of_mem a b.property
      have habF : a b.val ∈ coordinateFactor F := by
        have hsub : w '' coordinateFactor (s ∪ U) ⊆ w '' coordinateFactor F :=
          Set.image_mono (fun _ hc => hc.mono (Set.union_subset (hsE.trans hEF) hUF))
        have hmem := hsub hab
        rw [hwF] at hmem
        exact hmem
      have hqhabF : q k (a b.val) ∈ coordinateFactor F :=
        ((image_eq_self_iff_mem _ _).mp (hqF k) (a b.val)).mpr habF
      refine ⟨hqhabF, ?_⟩
      change g k ((q k).symm (q k (a b.val))) = a (τ k b).val
      rw [OrderIso.symm_apply_apply, (hg k).2.2 b.val b.property, hτ' k b]
      rfl
  · push Not at hagree
    obtain ⟨k, b, hb⟩ := hagree
    let u := fun j => imageOntoOrderIso (û j) _ _ (hûE j)
    have hqb : q k b.val ∈ coordinateFactor E :=
      ((image_eq_self_iff_mem _ _).mp (hqE k) b.val).mpr (hCE b.property)
    refine ⟨E, hE, hpE, u, ?_, Or.inl ⟨k, b, hqb, hb⟩⟩
    intro j c
    exact hû j c

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericStep

section Mod_Scotts_Cohen_CoordinateGenericReal
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Actual coordinate reals satisfy the literal ground-cover formula. Outside
any countable coordinate set in an uncountable Cohen space, one can choose such
a real on fresh coordinates. Ground-cover genericity here refers to the original
ground codes; genericity over the enlarged coordinate extension additionally
uses the forcing product theorem. -/

namespace Scotts.Cohen

open Set bSet Fol Erdos501.FOL OpenReading
open scoped Flypitch

variable {I : Type}

noncomputable def coordinateRealHom (e : ℕ ↪ I) :
    CompleteLatticeHom (Algebra ℕ) (Algebra I) :=
  (coordinateHom (Set.range e)).comp
    (CompleteLatticeHom.OrderIso.toCompleteLatticeHom
      (cohenReindex (Equiv.ofInjective e e.injective)))

@[simp] theorem coordinateRealHom_coordinateBit (e : ℕ ↪ I) (n : ℕ) :
    coordinateRealHom e (coordinateBit n) = coordinateBit (e n) := by
  change coordinateHom (Set.range e)
    (cohenReindex (Equiv.ofInjective e e.injective) (coordinateBit n)) = _
  rw [cohenReindex_bit, coordinateHom_coordinateBit]
  rfl

theorem coordinateRealHom_injective (e : ℕ ↪ I) :
    Function.Injective (coordinateRealHom e) :=
  (coordinateHom_injective (Set.range e)).comp
    (cohenReindex (Equiv.ofInjective e e.injective)).injective

noncomputable def coordinateReal (e : ℕ ↪ I) : bSet (Algebra I) :=
  realName (fun n => coordinateBit (e n))

theorem coordinateReal_subset_omega (e : ℕ ↪ I) :
    (⊤ : Algebra I) ≤ coordinateReal e ⊆ᴮ bSet.omega :=
  realName_subset_omega _

theorem coordinateReal_coverFormula (e : ℕ ↪ I) :
    (⊤ : Algebra I) ≤ boolean_realize_bounded_formula (S := V (Algebra I))
      (.cons (coordinateReal e) (.cons (check cohenCoverTable) .nil)) (tr coverFormula) .nil := by
  have h := coverFormula_realName_hom (coordinateRealHom e)
  simpa only [coordinateRealHom_coordinateBit, coordinateReal] using h

theorem coordinateReal_openFormula (e : ℕ ↪ I) (a : Algebra ℕ) :
    boolean_realize_bounded_formula (S := V (Algebra I))
      (.cons (coordinateReal e) (.cons (check (openCode a)) .nil)) (tr openFormula) .nil =
        coordinateRealHom e a := by
  apply openFormula_of_hom_bits
  intro n
  rw [coordinateReal, nameBits_realName, coordinateRealHom_coordinateBit]

/-- Literal coordinate disjointness supplies Boolean independence for all
supported values, including values with infinite support. -/
theorem supported_inf_pos {s t : Set I} (hst : Disjoint s t)
    {a b : Algebra I} (ha : Supports s a.val) (hb : Supports t b.val)
    (hapos : ⊥ < a) (hbpos : ⊥ < b) : ⊥ < a ⊓ b := by
  classical
  obtain ⟨x, hx⟩ := Flypitch.RegularOpens.bot_lt_iff.mp hapos
  obtain ⟨y, hy⟩ := Flypitch.RegularOpens.bot_lt_iff.mp hbpos
  let z : Set I := (x ∩ s) ∪ (y ∩ sᶜ)
  have hzA : z ∈ a.val := (ha x z (by
    intro i hi
    simp only [z, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, hi,
      and_true, not_true_eq_false, and_false, or_false])).mp hx
  have hzB : z ∈ b.val := (hb y z (by
    intro i hi
    have his : i ∉ s := fun his => Set.disjoint_left.mp hst his hi
    simp only [z, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, his,
      and_false, not_false_eq_true, and_true, false_or])).mp hy
  exact Flypitch.RegularOpens.bot_lt_iff.mpr ⟨z, hzA, hzB⟩

/-- There is an actual coordinate real outside any prescribed countable
coordinate set, and it satisfies the displayed first-order ground-cover formula. -/
theorem exists_fresh_coordinateReal [Uncountable I] (s : Set I) (hs : s.Countable) :
    ∃ e : ℕ ↪ I, (∀ n, e n ∉ s) ∧
      (⊤ : Algebra I) ≤ coordinateReal e ⊆ᴮ bSet.omega ∧
      (⊤ : Algebra I) ≤ boolean_realize_bounded_formula (S := V (Algebra I))
        (.cons (coordinateReal e) (.cons (check cohenCoverTable) .nil))
        (tr coverFormula) .nil := by
  classical
  have hsmall : Cardinal.mk s < Cardinal.mk I :=
    (Cardinal.le_aleph0_iff_set_countable.mpr hs).trans_lt Cardinal.aleph0_lt_mk
  have hcomp : Cardinal.mk {i : I // i ∉ s} = Cardinal.mk I :=
    Cardinal.mk_compl_of_infinite s hsmall
  have hle : Cardinal.mk ℕ ≤ Cardinal.mk {i : I // i ∉ s} := by
    rw [hcomp, Cardinal.mk_nat]
    exact Cardinal.aleph0_lt_mk.le
  obtain ⟨f⟩ := (Cardinal.le_def ℕ {i : I // i ∉ s}).mp hle
  let e : ℕ ↪ I := f.trans (Function.Embedding.subtype _)
  exact ⟨e, fun n => (f n).property, coordinateReal_subset_omega e, coordinateReal_coverFormula e⟩

end Scotts.Cohen
end Mod_Scotts_Cohen_CoordinateGenericReal

section Mod_Scotts_Forcing_LocalSameExtension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Localize literal genericity by mixing with the canonical presentation outside
the condition. Thus the same-extension theorem applies to arbitrary internally
quantified candidates; candidates need not be generic on the entire algebra. -/

namespace Scotts.Forcing

open bSet Lattice
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def genericPresentationValue (H : bSet β) : β :=
  GenericPresentationFormula.value H (check (coefficientCarrier β))
    (check (GenericPresentationFormula.meetTable β))
    (check (GenericPresentationFormula.complTable β))
    (check (GenericPresentationFormula.coverTable β))

theorem exists_global_generic_presentation (H : bSet β) (p : β)
    (hH : p ≤ genericPresentationValue H) :
    ∃ K : bSet β, IsGenericPresentation K ∧ p ≤ H =ᴮ K := by
  let K := two_term_mixture p pᶜ inf_compl_eq_bot H genericFilterName
  obtain ⟨hKH, hKG⟩ := mixing_lemma_two_term p pᶜ inf_compl_eq_bot H
    (genericFilterName (β := β))
  have hext : B_ext (genericPresentationValue : bSet β → β) :=
    GenericPresentationFormula.value_ext _ _ _ _
  have hpK : p ≤ genericPresentationValue K :=
    (le_inf (bv_symm hKH) hH).trans (hext H K)
  have hpcK : pᶜ ≤ genericPresentationValue K :=
    (le_inf (bv_symm hKG) (le_top.trans GenericPresentationFormula.genericFilterName_value)).trans
      (hext genericFilterName K)
  have hK : (⊤ : β) ≤ genericPresentationValue K := by
    rw [← sup_compl_eq_top (x := p)]
    exact sup_le hpK hpcK
  exact ⟨K, GenericPresentationFormula.isGenericPresentation_of_value K hK, bv_symm hKH⟩

namespace EvaluationCertificates

theorem evaluates_ext_filter (c x : bSet β) : B_ext (fun H => evaluatesValue H c x) := by
  have hb : ∀ φ ψ : bSet β → β, B_ext φ → B_ext ψ →
      B_ext (fun H => _root_.biimp (φ H) (ψ H)) := fun _ _ hφ hψ =>
    B_ext_inf (B_ext_imp (h₁ := hφ) (h₂ := hψ)) (B_ext_imp (h₁ := hψ) (h₂ := hφ))
  have hs : ∀ D f d z : bSet β, B_ext (fun H => stepValue H D f d z) := fun _ _ _ _ =>
    B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_iSup (h := fun _ =>
      B_ext_inf B_ext_mem_right B_ext_const)))
  have hr : ∀ D f : bSet β, B_ext (fun H => recursionValue H D f) := fun D f =>
    B_ext_iInf (h := fun d => B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const)
      (h₂ := B_ext_iInf (h := fun z => hb _ _ B_ext_const (hs D f d z)))))
  have hg : ∀ D f : bSet β, B_ext (fun H => graphValue H D f) := fun D f =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_const (B_ext_inf B_ext_const (hr D f)))
  exact B_ext_iSup (h := fun D => B_ext_iSup (h := fun f => B_ext_inf (hg D f) B_ext_const))

noncomputable def generatesValue (H : bSet β) : β :=
  ⨅ z : bSet β, ⨆ c : bSet β, GroundPredicate.value c ⊓ evaluatesValue H c z

theorem generates_ext_filter : B_ext (generatesValue : bSet β → β) :=
  B_ext_iInf (h := fun z => B_ext_iSup (h := fun c =>
    B_ext_inf B_ext_const (evaluates_ext_filter c z)))

/-- The actual genericity formula and actual internal generation assertion
locally imply presentation-independence for every invariant arbitrary-rank name. -/
theorem invariant_evaluation_eq_of_local_internal_generation
    (x : bSet β) (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (p : β) (hH : p ≤ genericPresentationValue H)
    (hc : p ≤ generatesValue H) : p ≤ evalCode H (nameCode x) =ᴮ x := by
  obtain ⟨K, hK, hHK⟩ := exists_global_generic_presentation H p hH
  have hgen : p ≤ generatesValue K :=
    (le_inf hHK hc).trans (generates_ext_filter H K)
  exact bv_trans (evalCode_filter_congr H K (nameCode x) hHK)
    (invariant_evaluation_eq_of_internal_generation x hx K hK p hgen)

end EvaluationCertificates
end Scotts.Forcing
end Mod_Scotts_Forcing_LocalSameExtension

section Mod_Scotts_Forcing_GroundReflectionTerms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The reflected rank is closed under the actual five native set functions. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem reflectionOrdinal_term_mem (α : Ordinal) {n}
    (t : bounded_term language n) (v : DVec (bSet β) n) {Γ : β}
    (hm : ∀ i : Fin n, Γ ≤ v.nth i.val i.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α)) :
    Γ ≤ boolean_realize_bounded_term (S := model β) v t .nil ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α) := by
  let ψ : bounded_formula language (n + 1) :=
    bd_equal (bd_var ⟨0, Nat.zero_lt_succ n⟩) (lift_bounded_term1 t)
  let y : bSet β := boolean_realize_bounded_term (S := model β) v t .nil
  have he (x : bSet β) : realize ψ (.cons x v) = (x =ᴮ y) := by
    change (model β).eq x
      (boolean_realize_bounded_term (S := model β) (.cons x v) (lift_bounded_term1 t) .nil) = _
    erw [boolean_realize_bounded_term_subst_lift]
    rfl
  have hex : Γ ≤ ⨆ x : bSet β, realize ψ (.cons x v) :=
    le_iSup_of_le y (by rw [he]; exact bv_refl)
  apply le_trans ((le_inf (le_iInf hm) hex).trans (reflectionOrdinal_exists α ψ v))
  apply iSup_le
  intro x
  rw [he]
  exact subst_congr_mem_left' inf_le_right inf_le_left

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundReflectionTerms

section Mod_Scotts_Arithmetic_ElementaryMaps
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Set-graph presentations of actual elementary embeddings between coded
arithmetic structures, leading to a uniform first-order predicate. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.Arithmetic.ElementaryMaps

open SetCodes SyntaxTrees Scotts.SetTheory.SatisfactionCodes Scotts.SetTheory.AssignmentGraphs

noncomputable section

def functionGraph {D E : ZFSet.{0}} (f : D → E) : ZFSet.{0} :=
  ZFSet.range fun x : D => ZFSet.pair x.val (f x).val

theorem pair_mem_functionGraph_iff {D E : ZFSet.{0}} (f : D → E) (x : D) (y : ZFSet.{0}) :
    ZFSet.pair x.val y ∈ functionGraph f ↔ y = (f x).val := by
  constructor
  · intro h
    obtain ⟨z, hz⟩ := ZFSet.mem_range.mp h
    obtain ⟨hx, hy⟩ := ZFSet.pair_inj.mp hz
    have hzx : z = x := Subtype.ext hx
    subst z
    exact hy.symm
  · rintro rfl
    exact ZFSet.mem_range_self (f := fun x : D => ZFSet.pair x.val (f x).val) x

theorem functionGraph_total {D E : ZFSet.{0}} (f : D → E) :
    TotalFunctionGraph D E (functionGraph f) := by
  constructor
  · intro x hx
    let a : D := ⟨x, hx⟩
    exact ⟨(f a).val, (f a).property, (pair_mem_functionGraph_iff f a _).mpr rfl,
      fun y hy => (pair_mem_functionGraph_iff f a y).mp hy⟩
  · intro z hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact ⟨x.val, x.property, (f x).val, (f x).property, rfl⟩

def graphFunction {D E g : ZFSet.{0}} (h : TotalFunctionGraph D E g) (x : D) : E :=
  ⟨Classical.choose (h.1 x.val x.property), (Classical.choose_spec (h.1 x.val x.property)).1⟩

theorem graphFunction_mem {D E g : ZFSet.{0}} (h : TotalFunctionGraph D E g) (x : D) :
    ZFSet.pair x.val (graphFunction h x).val ∈ g :=
  (Classical.choose_spec (h.1 x.val x.property)).2.1

theorem graphFunction_iff {D E g : ZFSet.{0}} (h : TotalFunctionGraph D E g) (x : D) (y : ZFSet.{0}) :
    ZFSet.pair x.val y ∈ g ↔ y = (graphFunction h x).val := by
  constructor
  · exact (Classical.choose_spec (h.1 x.val x.property)).2.2 y
  · rintro rfl
    exact graphFunction_mem h x

theorem functionGraph_graphFunction {D E g : ZFSet.{0}} (h : TotalFunctionGraph D E g) :
    functionGraph (graphFunction h) = g := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨x, rfl⟩ := ZFSet.mem_range.mp hz
    exact graphFunction_mem h x
  · intro hz
    obtain ⟨x, hx, y, _, rfl⟩ := h.2 z hz
    exact (pair_mem_functionGraph_iff (graphFunction h) ⟨x, hx⟩ y).mpr
      ((graphFunction_iff h ⟨x, hx⟩ y).mp hz)

attribute [local instance] Code.decodedStructure

/-- A set-graph condition expressed with actual first-order satisfaction. -/
def ElementaryGraph (c d : Code.{0}) (g : ZFSet.{0}) : Prop :=
  TotalFunctionGraph c.domain d.domain g ∧
  ∀ n, ∀ v : Fin n → c.domain, ∀ w : Fin n → d.domain,
    (∀ i, ZFSet.pair (v i).val (w i).val ∈ g) →
    ∀ φ : language.Formula (Fin n), φ.Realize v ↔ φ.Realize w

/-- This graph condition is exactly existence of an actual Mathlib elementary
embedding having the stated set as its entire graph. -/
theorem elementaryGraph_iff (c d : Code.{0}) (g : ZFSet.{0}) :
    ElementaryGraph c d g ↔ ∃ e : c.domain ↪ₑ[language] d.domain, functionGraph e = g := by
  constructor
  · rintro ⟨hg, hpres⟩
    let f : c.domain → d.domain := graphFunction hg
    let e : c.domain ↪ₑ[language] d.domain :=
      { toFun := f
        map_formula' := by
          intro n φ v
          exact (hpres n v (f ∘ v) (fun i => graphFunction_mem hg (v i)) φ).symm }
    exact ⟨e, functionGraph_graphFunction hg⟩
  · rintro ⟨e, rfl⟩
    refine ⟨functionGraph_total e, ?_⟩
    intro n v w hw φ
    have hwe : w = e ∘ v := by
      funext i
      exact Subtype.ext ((pair_mem_functionGraph_iff e (v i) (w i).val).mp (hw i))
    rw [hwe]
    exact (e.map_formula φ v).symm

/-- A relation between finite assignment graphs, expressed entirely with
membership and ordered pairs. -/
def AssignmentMap (n v w g : ZFSet.{0}) : Prop :=
  ∀ i ∈ n, ∀ x y, ZFSet.pair i x ∈ v → ZFSet.pair i y ∈ w → ZFSet.pair x y ∈ g

theorem assignmentMap_iff {D E : ZFSet.{0}} {n : ℕ}
    (v : Fin n → D) (w : Fin n → E) (g : ZFSet.{0}) :
    AssignmentMap (natSet n) (assignmentGraph fun i => (v i).val)
      (assignmentGraph fun i => (w i).val) g ↔ ∀ i, ZFSet.pair (v i).val (w i).val ∈ g := by
  constructor
  · intro h i
    exact h (natSet i.val) (natSet_mem_natSet.mpr i.isLt) _ _
      ((pair_mem_assignmentGraph_iff _ i _).mpr rfl)
      ((pair_mem_assignmentGraph_iff _ i _).mpr rfl)
  · intro h i hi x y hx hy
    obtain ⟨j, rfl⟩ := mem_natSet_iff_fin.mp hi
    have hx' := (pair_mem_assignmentGraph_iff _ j x).mp hx
    have hy' := (pair_mem_assignmentGraph_iff _ j y).mp hy
    rw [hx', hy']
    exact h j

/-- The proved certificate interpretation of the uniform arithmetic
satisfaction formula. -/
def SatCode (D z₀ z₁ plus times φ n v : ZFSet.{0}) : Prop :=
  ∃ T F E S, Satisfaction.Sem.recursion D z₀ z₁ plus times T F E S ∧
    φ ∈ F ∧ Satisfaction.Sem.holds S n φ v

theorem satCode_tree_iff (c : Code.{0}) (φ : FormulaTree) {n : ℕ} (v : Fin n → c.domain) :
    SatCode c.domain c.zero c.one c.add c.mul φ.code (natSet n)
      (assignmentGraph fun i => (v i).val) ↔ φ.Realize c v :=
  (Satisfaction.satisfactionFormula_realize_iff _ _ _ _ _ _ _ _).symm.trans
    (Satisfaction.satisfactionFormula_tree_iff c φ v)

def SetElementary (c d : Code.{0}) (g : ZFSet.{0}) : Prop :=
  TotalFunctionGraph c.domain d.domain g ∧
  ∀ n ∈ ZFSet.omega, ∀ v, TotalFunctionGraph n c.domain v →
    ∀ w, TotalFunctionGraph n d.domain w → AssignmentMap n v w g →
    ∀ φ, (∃ p : FormulaTree, p.code = φ) →
      (SatCode c.domain c.zero c.one c.add c.mul φ n v ↔
        SatCode d.domain d.zero d.one d.add d.mul φ n w)

theorem setElementary_iff (c d : Code.{0}) (g : ZFSet.{0}) :
    SetElementary c d g ↔ ElementaryGraph c d g := by
  constructor
  · rintro ⟨hg, hp⟩
    refine ⟨hg, ?_⟩
    intro n v w hw φ
    let p := SyntaxTrees.ofFormula (BoundedFormula.relabel Sum.inr φ)
    have h := hp (natSet n) (natSet_mem_omega n)
      (assignmentGraph fun i => (v i).val) (assignmentGraph_total v)
      (assignmentGraph fun i => (w i).val) (assignmentGraph_total w)
      ((assignmentMap_iff v w g).mpr hw) p.code ⟨p, rfl⟩
    exact ((satCode_tree_iff c p v).trans (formula_tree_realize_iff φ v)).symm.trans
      (h.trans ((satCode_tree_iff d p w).trans (formula_tree_realize_iff φ w)))
  · rintro ⟨hg, hp⟩
    refine ⟨hg, ?_⟩
    intro n hn v hv w hw hmap φ hφ
    obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hn
    obtain ⟨v, rfl⟩ := totalFunctionGraph_iff_exists_assignment.mp hv
    obtain ⟨w, rfl⟩ := totalFunctionGraph_iff_exists_assignment.mp hw
    obtain ⟨p, rfl⟩ := hφ
    let ψ := Scotts.FOL.Composition.freeFormula (p.toFormula n)
    have hs := hp n v w ((assignmentMap_iff v w g).mp hmap) ψ
    have hc : ψ.Realize v ↔ p.Realize c v :=
      (Scotts.FOL.Composition.freeFormula_realize (p.toFormula n) v).trans
        (p.toFormula_realize_iff v)
    have hd : ψ.Realize w ↔ p.Realize d w :=
      (Scotts.FOL.Composition.freeFormula_realize (p.toFormula n) w).trans
        (p.toFormula_realize_iff w)
    exact (satCode_tree_iff c p v).trans (hc.symm.trans (hs.trans
      (hd.trans (satCode_tree_iff d p w).symm)))

theorem syntax_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (t : Tm) (v : Fin n → ZFSet.{0}) :
    (syntaxF t n).Realize e v ↔
      ∃ p : FormulaTree, p.code = (t n).realize (Sum.elim e v) := by
  rw [syntaxF, Scotts.FOL.Composition.predicateF_realize_env]
  have ht : (fun i : Fin 1 => (![t] i n).realize (Sum.elim e v)) =
      ![(t n).realize (Sum.elim e v)] := by funext i; fin_cases i; rfl
  rw [ht]
  have he : e = (default : Empty → ZFSet.{0}) := Subsingleton.elim _ _
  rw [he]
  exact SyntaxRecognition.formulaCodeFormula_iff _

theorem sat_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (D z₀ z₁ plus times φ k g : Tm) (v : Fin n → ZFSet.{0}) :
    (satF D z₀ z₁ plus times φ k g n).Realize e v ↔
      SatCode ((D n).realize (Sum.elim e v)) ((z₀ n).realize (Sum.elim e v))
        ((z₁ n).realize (Sum.elim e v)) ((plus n).realize (Sum.elim e v))
        ((times n).realize (Sum.elim e v)) ((φ n).realize (Sum.elim e v))
        ((k n).realize (Sum.elim e v)) ((g n).realize (Sum.elim e v)) := by
  rw [satF, Scotts.FOL.Composition.predicateF_realize_env]
  have ht : (fun i : Fin 8 => (![D, z₀, z₁, plus, times, φ, k, g] i n).realize (Sum.elim e v)) =
      ![(D n).realize (Sum.elim e v), (z₀ n).realize (Sum.elim e v),
        (z₁ n).realize (Sum.elim e v), (plus n).realize (Sum.elim e v),
        (times n).realize (Sum.elim e v), (φ n).realize (Sum.elim e v),
        (k n).realize (Sum.elim e v), (g n).realize (Sum.elim e v)] := by
    funext i; fin_cases i <;> rfl
  rw [ht]
  have he : e = (default : Empty → ZFSet.{0}) := Subsingleton.elim _ _
  rw [he]
  exact Satisfaction.satisfactionFormula_realize_iff _ _ _ _ _ _ _ _

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl
@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl

theorem memF_realize {n : ℕ} {e : Empty → ZFSet.{0}} (s t : Tm) (v : Fin n → ZFSet.{0}) :
    (memF s t n).Realize e v ↔ (s n).realize (Sum.elim e v) ∈ (t n).realize (Sum.elim e v) := by
  simp [memF, Relations.boundedFormula₂, Relations.boundedFormula, BoundedFormula.Realize]

theorem eqF_realize {n : ℕ} {e : Empty → ZFSet.{0}} (s t : Tm) (v : Fin n → ZFSet.{0}) :
    (eqF s t n).Realize e v ↔ (s n).realize (Sum.elim e v) = (t n).realize (Sum.elim e v) := by
  simp [eqF, Term.bdEqual, BoundedFormula.Realize]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem elementaryMapFormula_realize_iff (c d : Code.{0}) (g : ZFSet.{0}) :
    elementaryMapFormula.Realize default
      ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul, g] ↔
        SetElementary c d g := by
  simp only [elementaryMapFormula, elementaryMapF, andF, allF, allIn, impF, iffF,
    BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_imp,
    BoundedFormula.realize_iff, syntax_realize, sat_realize]
  simp [Scotts.FOL.Satisfaction.assignmentF, assignmentMapF, isFunF, appF, andF,
    allIn, exIn, allF, exF, impF, BoundedFormula.realize_inf, BoundedFormula.realize_all,
    BoundedFormula.realize_ex, BoundedFormula.realize_imp, memF_realize, eqF_realize,
    varT, pairT, omT, SetElementary, TotalFunctionGraph, AssignmentMap]

/-- Exact semantics of the first-order predicate: it recognizes precisely
set graphs of genuine elementary embeddings of the decoded arithmetic models. -/
theorem elementaryMapFormula_iff (c d : Code.{0}) (g : ZFSet.{0}) :
    elementaryMapFormula.Realize default
      ![c.domain, c.zero, c.one, c.add, c.mul, d.domain, d.zero, d.one, d.add, d.mul, g] ↔
        ∃ e : c.domain ↪ₑ[language] d.domain, functionGraph e = g :=
  (elementaryMapFormula_realize_iff c d g).trans
    ((setElementary_iff c d g).trans (elementaryGraph_iff c d g))

end

end Scotts.Arithmetic.ElementaryMaps
end Mod_Scotts_Arithmetic_ElementaryMaps

section Mod_Scotts_Forcing_PureFunctionGraphs
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Explicit membership-only graphs of the five native set functions, with
semantics proved in the Boolean-valued universe. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.PureFunctionGraphs

open PureBooleanSyntax

variable {n : ℕ}

def emptyF (i : Fin n) : Formula n := .all (Formula.mem 0 i.succ).neg
def subsetF (i j : Fin n) : Formula n := .all (.imp (.mem 0 i.succ) (.mem 0 j.succ))
def singletonF (i j : Fin n) : Formula n :=
  .all ((Formula.mem 0 j.succ).iff (.equal 0 i.succ))
def unorderedPairF (i j k : Fin n) : Formula n :=
  .all ((Formula.mem 0 k.succ).iff ((Formula.equal 0 i.succ).disj (.equal 0 j.succ)))
def pairF (i j k : Fin n) : Formula n :=
  .all ((Formula.mem 0 k.succ).iff ((singletonF i.succ 0).disj
    (unorderedPairF i.succ j.succ 0)))
def successorF (i j : Fin n) : Formula n :=
  .all ((Formula.mem 0 j.succ).iff ((Formula.equal 0 i.succ).disj (.mem 0 i.succ)))
def powersetF (i j : Fin n) : Formula n :=
  .all ((Formula.mem 0 j.succ).iff (subsetF 0 i.succ))
def unionF (i j : Fin n) : Formula n :=
  .all ((Formula.mem 0 j.succ).iff
    ((Formula.mem 0 i.succ.succ).conj (.mem 1 0)).ex)
def inductiveF (i : Fin n) : Formula n :=
  ((emptyF 0).conj (.mem 0 i.succ)).ex.conj
    (.all (.imp (.mem 0 i.succ)
      ((successorF 1 0).conj (.mem 0 i.succ.succ)).ex))
def omegaF (i : Fin n) : Formula n :=
  (inductiveF i).conj (.all (.imp (inductiveF 0) (subsetF i.succ 0)))

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

private theorem mem_empty (z : bSet β) : z ∈ᴮ (∅ : bSet β) = ⊥ :=
  le_antisymm (bot_of_mem_empty le_rfl) bot_le

theorem equality_by_membership (x y : bSet β) :
    (⨅ z, (z ∈ᴮ x ⇔ z ∈ᴮ y)) = x =ᴮ y := by
  apply le_antisymm (bSet_axiom_of_extensionality x y)
  apply le_iInf
  intro z
  apply le_inf
  · rw [← deduction]
    exact subst_congr_mem_right' inf_le_left inf_le_right
  · rw [← deduction]
    exact subst_congr_mem_right' (bv_symm inf_le_left) inf_le_right

@[simp] theorem emptyF_value (i : Fin n) (v : Fin n → bSet β) :
    (emptyF i).value v = v i =ᴮ ∅ := by
  simp only [emptyF, Formula.value, value_neg, Fin.cons_zero, Fin.cons_succ]
  exact le_antisymm (empty_iff_forall_not_mem.mpr le_rfl)
    (empty_iff_forall_not_mem.mp le_rfl)

@[simp] theorem subsetF_value (i j : Fin n) (v : Fin n → bSet β) :
    (subsetF i j).value v = v i ⊆ᴮ v j := subset_unfold'.symm

@[simp] theorem singletonF_value (i j : Fin n) (v : Fin n → bSet β) :
    (singletonF i j).value v = v j =ᴮ ({v i} : bSet β) := by
  simp only [singletonF, Formula.value, value_iff, Fin.cons_succ, Fin.cons_zero]
  simpa only [mem_singleton_bSet, mem_empty, sup_bot_eq] using
    equality_by_membership (v j) ({v i} : bSet β)

@[simp] theorem unorderedPairF_value (i j k : Fin n) (v : Fin n → bSet β) :
    (unorderedPairF i j k).value v = v k =ᴮ ({v i, v j} : bSet β) := by
  simp only [unorderedPairF, Formula.value, value_iff, value_disj, Fin.cons_succ, Fin.cons_zero]
  simpa only [mem_insert1, mem_singleton_bSet, mem_empty, sup_bot_eq] using
    equality_by_membership (v k) ({v i, v j} : bSet β)

@[simp] theorem pairF_value (i j k : Fin n) (v : Fin n → bSet β) :
    (pairF i j k).value v = v k =ᴮ pair (v i) (v j) := by
  simp only [pairF, Formula.value, value_iff, value_disj, singletonF_value,
    unorderedPairF_value, Fin.cons_succ, Fin.cons_zero]
  simpa only [pair, mem_insert1, mem_singleton_bSet, mem_empty, sup_bot_eq] using
    equality_by_membership (v k) (pair (v i) (v j))

@[simp] theorem successorF_value (i j : Fin n) (v : Fin n → bSet β) :
    (successorF i j).value v = v j =ᴮ succ (v i) := by
  simp only [successorF, Formula.value, value_iff, value_disj, Fin.cons_succ, Fin.cons_zero]
  simpa only [succ, bSet.insert1, mem_insert, top_inf_eq]
    using equality_by_membership (v j) (succ (v i))

@[simp] theorem powersetF_value (i j : Fin n) (v : Fin n → bSet β) :
    (powersetF i j).value v = v j =ᴮ bv_powerset (v i) := by
  simp only [powersetF, Formula.value, value_iff, subsetF_value, Fin.cons_succ, Fin.cons_zero]
  have hm (z : bSet β) : z ⊆ᴮ v i = z ∈ᴮ bv_powerset (v i) :=
    le_antisymm (bv_powerset_spec.mp le_rfl) (bv_powerset_spec.mpr le_rfl)
  simp only [hm]
  exact equality_by_membership _ _

@[simp] theorem unionF_value (i j : Fin n) (v : Fin n → bSet β) :
    (unionF i j).value v = v j =ᴮ bv_union (v i) := by
  simp only [unionF, Formula.value, value_iff, value_ex, value_conj,
    Fin.cons_succ, Fin.cons_zero, Fin.cons_one]
  have hm (z : bSet β) : (⨆ w, w ∈ᴮ v i ⊓ z ∈ᴮ w) = z ∈ᴮ bv_union (v i) :=
    le_antisymm ((bv_union_spec_split _ _).mpr le_rfl) ((bv_union_spec_split _ _).mp le_rfl)
  simp only [hm]
  exact equality_by_membership _ _

/-- Equality witnesses can be eliminated against any actual extensional predicate. -/
theorem exists_equal (a : bSet β) (P : bSet β → β) (hP : B_ext P) :
    (⨆ x, (x =ᴮ a) ⊓ P x) = P a := by
  apply le_antisymm
  · apply iSup_le
    intro x
    exact hP x a
  · apply le_iSup_of_le a
    simp only [bv_eq_refl, top_inf_eq, le_refl]

noncomputable def inductiveValue (a : bSet β) : β :=
  (∅ ∈ᴮ a) ⊓ ⨅ x, imp (x ∈ᴮ a) (succ x ∈ᴮ a)

@[simp] theorem inductiveF_value (i : Fin n) (v : Fin n → bSet β) :
    (inductiveF i).value v = inductiveValue (v i) := by
  simp only [inductiveF, Formula.value, value_ex, value_conj, emptyF_value,
    successorF_value, Fin.cons_succ, Fin.cons_zero, Fin.cons_one]
  simp only [exists_equal _ _ B_ext_mem_left]
  rfl

theorem omega_inductive : (⊤ : β) ≤ inductiveValue (omega : bSet β) := by
  apply le_inf
  · exact subst_congr_mem_left' zero_eq_empty (of_nat_mem_omega (n := 0))
  · exact omega_closed_under_succ

theorem omega_least (a : bSet β) : inductiveValue a ≤ omega ⊆ᴮ a :=
  omega_is_omega.2 a inf_le_left inf_le_right

@[simp] theorem omegaF_value (i : Fin n) (v : Fin n → bSet β) :
    (omegaF i).value v = v i =ᴮ omega := by
  simp only [omegaF, value_conj, Formula.value, inductiveF_value, subsetF_value,
    Fin.cons_succ, Fin.cons_zero]
  apply le_antisymm
  · apply eq_of_subset_subset (v i) omega |>.trans'
    apply le_inf
    · exact (le_inf (inf_le_right.trans (iInf_le _ omega))
        (le_top.trans omega_inductive)).trans bv_imp_elim
    · exact inf_le_left.trans (omega_least (v i))
  · apply le_inf
    · unfold inductiveValue
      apply le_inf
      · exact subst_congr_mem_right' (bv_symm le_rfl)
          (le_top.trans (omega_inductive.trans inf_le_left))
      · apply le_iInf
        intro x
        rw [← deduction]
        have hx : (v i =ᴮ omega) ⊓ (x ∈ᴮ v i) ≤ x ∈ᴮ omega :=
          subst_congr_mem_right' inf_le_left inf_le_right
        have hs := (le_inf (le_top.trans (omega_closed_under_succ.trans
          (iInf_le _ x))) hx).trans bv_imp_elim
        exact subst_congr_mem_right' (bv_symm inf_le_left) hs
    · apply le_iInf
      intro a
      rw [← deduction]
      exact (le_inf (inf_le_right.trans (omega_least a)) inf_le_left).trans
        subst_congr_subset_left

end Scotts.Forcing.PureFunctionGraphs
end Mod_Scotts_Forcing_PureFunctionGraphs


