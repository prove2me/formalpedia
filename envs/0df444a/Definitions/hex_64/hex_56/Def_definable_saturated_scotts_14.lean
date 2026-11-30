-- Prove2me | Definitions.hex_64.hex_56.Def_definable_saturated_scotts_14
-- name    : definable_saturated_scotts_14
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:24:56.299687+00:00
-- url     : https://prove2.me/theorems/6456a251-b817-53a8-ab93-3cafbea523f5
-- title:
--   Definable saturated arithmetic: forcing and category library (part 14)
-- statement:
--   Part 14 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Arithmetic.Satisfaction, Scotts.Forcing.RankLevelUniqueness, Scotts.Forcing.TreeCertificateTruth, Scotts.Cohen.FactorAmalgamation, Scotts.Cohen.GenericRealFormula, Scotts.Cohen.GenericRealSupport, Scotts.Forcing.GenericPresentationTruth, Scotts.Forcing.SameExtensionCertificates, ... (9 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_3b.hex_45.Def_definable_saturated_scotts_13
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

section Mod_Scotts_Arithmetic_Satisfaction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Uniform first-order satisfaction for actual set-coded arithmetic structures.
Both term evaluation and formula truth are supplied by proved set certificates. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.Arithmetic.Satisfaction

open SetCodes SyntaxTrees Scotts.SetTheory.SatisfactionCodes
open Scotts.SetTheory.AssignmentGraphs Scotts.SetTheory.FormulaTrees
open Scotts.FOL.Satisfaction (tagT assignmentF appendF)

namespace Sem

noncomputable def bot : ZFSet.{0} := FormulaTree.falsum.code
noncomputable def equal (t s : ZFSet.{0}) := ZFSet.pair (tag 6) (ZFSet.pair t s)
noncomputable def imp (φ ψ : ZFSet.{0}) := ZFSet.pair (tag 7) (ZFSet.pair φ ψ)
noncomputable def all (φ : ZFSet.{0}) := ZFSet.pair (tag 8) φ
def holds := Scotts.FOL.Satisfaction.Sem.holds

def closed (T F : ZFSet.{0}) : Prop :=
  (∀ t s, equal t s ∈ F → t ∈ T ∧ s ∈ T) ∧
  (∀ φ ψ, imp φ ψ ∈ F → φ ∈ F ∧ ψ ∈ F) ∧
  (∀ φ, all φ ∈ F → φ ∈ F)

def equalClause (D E t s n v : ZFSet.{0}) : Prop :=
  ∃ x ∈ D, TermEvaluation.Sem.value E t n v x ∧ TermEvaluation.Sem.value E s n v x

def recursion (D z₀ z₁ plus times T F E S : ZFSet.{0}) : Prop :=
  TermEvaluation.Sem.recursion D z₀ z₁ plus times T E ∧ closed T F ∧
  ∀ n ∈ ZFSet.omega, ∀ v, Scotts.FOL.Satisfaction.Sem.assignment n D v →
    (bot ∈ F → ¬holds S n bot v) ∧
    (∀ t s, equal t s ∈ F → (holds S n (equal t s) v ↔ equalClause D E t s n v)) ∧
    (∀ φ ψ, imp φ ψ ∈ F → (holds S n (imp φ ψ) v ↔ (holds S n φ v → holds S n ψ v))) ∧
    (∀ φ, all φ ∈ F → (holds S n (all φ) v ↔
      ∀ x ∈ D, ∃ m w, Scotts.FOL.Satisfaction.Sem.succ n m ∧
        Scotts.FOL.Satisfaction.Sem.append n v x w ∧ holds S m φ w))

end Sem

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl
@[simp] private theorem std_empty (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.emptyset v = ∅ := rfl
@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl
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

private theorem predicateF_realize_empty {M : Type*} [L.Structure M] {n k : ℕ}
    {e : Empty → M} (φ : L.BoundedFormula Empty k) (ts : Fin k → Tm) (v : Fin n → M) :
    (Scotts.FOL.Composition.predicateF φ ts n).Realize e v ↔
      φ.Realize e (fun i => (ts i n).realize (Sum.elim e v)) := by
  have he : e = (default : Empty → M) := Subsingleton.elim _ _
  rw [he]
  exact Scotts.FOL.Composition.predicateF_realize φ ts v

private theorem termRecursionF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (ts : Fin 7 → Tm) (v : Fin n → ZFSet.{0}) :
    (Scotts.FOL.Composition.predicateF TermEvaluation.recursionFormula ts n).Realize e v ↔
      TermEvaluation.Sem.recursion
        ((ts 0 n).realize (Sum.elim default v)) ((ts 1 n).realize (Sum.elim default v))
        ((ts 2 n).realize (Sum.elim default v)) ((ts 3 n).realize (Sum.elim default v))
        ((ts 4 n).realize (Sum.elim default v)) ((ts 5 n).realize (Sum.elim default v))
        ((ts 6 n).realize (Sum.elim default v)) := by
  rw [predicateF_realize_empty]
  rw [show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  have hv : (fun i => (ts i n).realize (Sum.elim default v)) =
      ![(ts 0 n).realize (Sum.elim default v), (ts 1 n).realize (Sum.elim default v),
        (ts 2 n).realize (Sum.elim default v), (ts 3 n).realize (Sum.elim default v),
        (ts 4 n).realize (Sum.elim default v), (ts 5 n).realize (Sum.elim default v),
        (ts 6 n).realize (Sum.elim default v)] := by funext i; fin_cases i <;> rfl
  rw [hv, TermEvaluation.recursionFormula_realize_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem recursionFormula_realize_iff (D z₀ z₁ plus times T F E S : ZFSet.{0}) :
    recursionFormula.Realize default ![D, z₀, z₁, plus, times, T, F, E, S] ↔
      Sem.recursion D z₀ z₁ plus times T F E S := by
  rw [recursionFormula, recursionF, andF, BoundedFormula.realize_inf]
  change (_ ∧ _) ↔ (TermEvaluation.Sem.recursion D z₀ z₁ plus times T E ∧ _)
  apply and_congr
  · simp only [termRecursionF, termRecursionF_realize]
    rfl
  · simp [closedF, equalClauseF,
    TermEvaluation.valueF, holdsF, Scotts.FOL.Satisfaction.holdsF,
    botT, equalT, impT, allT, assignmentF, appendF, appF, isFunF, succF,
    andsF, allIn, exIn, allF, exF, andF, orF, impF, iffF, notF, memF, eqF,
    varT, pairT, omT, empT, BoundedFormula.Realize, BoundedFormula.realize_inf,
    BoundedFormula.realize_sup, BoundedFormula.realize_iff, Relations.boundedFormula₂,
    Relations.boundedFormula, Term.bdEqual, Term.realize, Sem.closed,
    Sem.equalClause, Sem.holds, Sem.bot, Sem.equal, Sem.imp, Sem.all, FormulaTree.code,
    TermEvaluation.Sem.value, Scotts.FOL.Satisfaction.Sem.assignment,
    Scotts.FOL.Satisfaction.Sem.holds, Scotts.FOL.Satisfaction.Sem.succ,
    Scotts.FOL.Satisfaction.Sem.append, realize_tagT]

theorem equal_clause_iff {D E t s n v : ZFSet.{0}} (x y : D)
    (ht : ∀ a : D, TermEvaluation.Sem.value E t n v a.val ↔ a = x)
    (hs : ∀ a : D, TermEvaluation.Sem.value E s n v a.val ↔ a = y) :
    Sem.equalClause D E t s n v ↔ x = y := by
  constructor
  · rintro ⟨z, hz, htz, hsz⟩
    exact ((ht ⟨z, hz⟩).mp htz).symm.trans ((hs ⟨z, hz⟩).mp hsz)
  · intro hxy
    exact ⟨x.val, x.property, (ht x).mpr rfl, (hs x).mpr hxy⟩

theorem recursion_holds_iff {c : Code.{0}} {T F E S : ZFSet.{0}}
    (h : Sem.recursion c.domain c.zero c.one c.add c.mul T F E S) (φ : FormulaTree) :
    ∀ {n : ℕ} (v : Fin n → c.domain), φ.code ∈ F →
      (Sem.holds S (natSet n) φ.code (assignmentGraph fun i => (v i).val) ↔ φ.Realize c v) := by
  induction φ with
  | falsum =>
    intro n v hφ
    exact iff_false_intro ((h.2.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v)).1 hφ)
  | equal t s =>
    intro n v hφ
    have hc := h.2.1.1 t.code s.code hφ
    exact ((h.2.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v)).2.1 t.code s.code hφ).trans
      (equal_clause_iff _ _ (TermEvaluation.recursion_value_iff h.1 t v hc.1)
        (TermEvaluation.recursion_value_iff h.1 s v hc.2))
  | imp φ ψ ihφ ihψ =>
    intro n v hφψ
    have hc := h.2.1.2.1 φ.code ψ.code hφψ
    exact ((h.2.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v)).2.2.1 φ.code ψ.code hφψ).trans
      (imp_congr (ihφ v hc.1) (ihψ v hc.2))
  | all φ ih =>
    intro n v hφall
    have hc := h.2.1.2.2 φ.code hφall
    refine ((h.2.2 _ (natSet_mem_omega n) _ (assignmentGraph_total v)).2.2.2 φ.code hφall).trans ?_
    constructor
    · intro hall x
      obtain ⟨m, w, hsucc, happend, htrue⟩ := hall x.val x.property
      have hm : m = natSet (n + 1) :=
        (Scotts.FOL.Satisfaction.succ_iff _ _).mp hsucc |>.trans (natSet_succ n).symm
      have hw : w = assignmentGraph (fun i => ((Fin.snoc v x : Fin (n + 1) → c.domain) i).val) :=
        ((Scotts.FOL.Satisfaction.append_iff _ _ _ _).mp happend).trans
          (Scotts.FOL.Satisfaction.assignmentGraph_snoc_subtype v x).symm
      rw [hm, hw] at htrue
      exact (ih (Fin.snoc v x) hc).mp htrue
    · intro hall x hx
      let a : c.domain := ⟨x, hx⟩
      refine ⟨natSet (n + 1),
        assignmentGraph (fun i => ((Fin.snoc v a : Fin (n + 1) → c.domain) i).val), ?_, ?_, ?_⟩
      · exact (Scotts.FOL.Satisfaction.succ_iff _ _).mpr (natSet_succ n)
      · exact (Scotts.FOL.Satisfaction.append_iff _ _ _ _).mpr
          (Scotts.FOL.Satisfaction.assignmentGraph_snoc_subtype v a)
      · exact (ih (Fin.snoc v a) hc).mpr (hall a)

noncomputable def allFormulaCodes : ZFSet.{0} := ZFSet.range FormulaTree.code

@[simp] theorem code_mem_allFormulaCodes (φ : FormulaTree) : φ.code ∈ allFormulaCodes :=
  ZFSet.mem_range_self φ

theorem equal_mem_allFormulaCodes {t s : ZFSet.{0}} (h : Sem.equal t s ∈ allFormulaCodes) :
    ∃ p q : TermTree, p.code = t ∧ q.code = s := by
  obtain ⟨φ, hφ⟩ := ZFSet.mem_range.mp h
  cases φ with
  | equal p q => exact ⟨p, q, ZFSet.pair_inj.mp (ZFSet.pair_inj.mp hφ).2⟩
  | falsum => simp [FormulaTree.code, Sem.equal, ZFSet.pair_inj] at hφ
  | imp p q => simp [FormulaTree.code, Sem.equal, ZFSet.pair_inj] at hφ
  | all p => simp [FormulaTree.code, Sem.equal, ZFSet.pair_inj] at hφ

theorem imp_mem_allFormulaCodes {φ ψ : ZFSet.{0}} (h : Sem.imp φ ψ ∈ allFormulaCodes) :
    ∃ p q : FormulaTree, p.code = φ ∧ q.code = ψ := by
  obtain ⟨t, ht⟩ := ZFSet.mem_range.mp h
  cases t with
  | imp p q => exact ⟨p, q, ZFSet.pair_inj.mp (ZFSet.pair_inj.mp ht).2⟩
  | falsum => simp [FormulaTree.code, Sem.imp, ZFSet.pair_inj] at ht
  | equal p q => simp [FormulaTree.code, Sem.imp, ZFSet.pair_inj] at ht
  | all p => simp [FormulaTree.code, Sem.imp, ZFSet.pair_inj] at ht

theorem all_mem_allFormulaCodes {φ : ZFSet.{0}} (h : Sem.all φ ∈ allFormulaCodes) :
    ∃ p : FormulaTree, p.code = φ := by
  obtain ⟨t, ht⟩ := ZFSet.mem_range.mp h
  cases t with
  | all p => exact ⟨p, (ZFSet.pair_inj.mp ht).2⟩
  | falsum => simp [FormulaTree.code, Sem.all, ZFSet.pair_inj] at ht
  | equal p q => simp [FormulaTree.code, Sem.all, ZFSet.pair_inj] at ht
  | imp p q => simp [FormulaTree.code, Sem.all, ZFSet.pair_inj] at ht

theorem allFormulaCodes_closed : Sem.closed TermEvaluation.allTermCodes allFormulaCodes := by
  refine ⟨?_, ?_, ?_⟩
  · intro t s h
    obtain ⟨p, q, rfl, rfl⟩ := equal_mem_allFormulaCodes h
    exact ⟨TermEvaluation.code_mem_allTermCodes p, TermEvaluation.code_mem_allTermCodes q⟩
  · intro φ ψ h
    obtain ⟨p, q, rfl, rfl⟩ := imp_mem_allFormulaCodes h
    exact ⟨code_mem_allFormulaCodes p, code_mem_allFormulaCodes q⟩
  · intro φ h
    obtain ⟨p, rfl⟩ := all_mem_allFormulaCodes h
    exact code_mem_allFormulaCodes p

abbrev Entry (D : ZFSet.{0}) := Σ _ : FormulaTree, Σ n : ℕ, Fin n → D

noncomputable def entryCode {D : ZFSet.{0}} (e : Entry D) : ZFSet.{0} :=
  ZFSet.pair e.1.code (ZFSet.pair (natSet e.2.1) (assignmentGraph fun i => (e.2.2 i).val))

theorem entryCode_injective (D : ZFSet.{0}) : Function.Injective (entryCode : Entry D → ZFSet.{0}) := by
  rintro ⟨φ, n, v⟩ ⟨ψ, m, w⟩ h
  obtain ⟨hφ, hn, hv⟩ := (ZFSet.pair_inj.mp h).imp_right ZFSet.pair_inj.mp
  have hφψ : φ = ψ := FormulaTree.code_injective hφ
  have hnm : n = m := natSet_injective hn
  subst ψ
  subst m
  have hvw : v = w := by
    have hvals := assignmentGraph_injective hv
    funext i
    exact Subtype.ext (congrFun hvals i)
  subst w
  rfl

noncomputable def satisfactionSet (c : Code.{0}) : ZFSet.{0} :=
  ZFSet.range fun e : {e : Entry c.domain // e.1.Realize c e.2.2} => entryCode e.val

theorem satisfactionSet_holds_iff (c : Code.{0}) (φ : FormulaTree) {n : ℕ} (v : Fin n → c.domain) :
    Sem.holds (satisfactionSet c) (natSet n) φ.code
      (assignmentGraph fun i => (v i).val) ↔ φ.Realize c v := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := ZFSet.mem_range.mp h
    have heq : e.val = ⟨φ, n, v⟩ := entryCode_injective c.domain he
    have ht : e.val.1.Realize c e.val.2.2 := e.property
    rw [heq] at ht
    exact ht
  · intro h
    exact ZFSet.mem_range_self (⟨⟨φ, n, v⟩, h⟩ : {e : Entry c.domain // e.1.Realize c e.2.2})

theorem satisfactionSet_recursion (c : Code.{0}) :
    Sem.recursion c.domain c.zero c.one c.add c.mul TermEvaluation.allTermCodes allFormulaCodes
      (TermEvaluation.evaluationSet c) (satisfactionSet c) := by
  refine ⟨TermEvaluation.evaluationSet_recursion c, allFormulaCodes_closed, ?_⟩
  intro n hn g hg
  obtain ⟨k, rfl⟩ := mem_omega_iff_natSet.mp hn
  obtain ⟨v, rfl⟩ := totalFunctionGraph_iff_exists_assignment.mp hg
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro _
    exact (satisfactionSet_holds_iff c .falsum v).not.mpr id
  · intro t s hts
    obtain ⟨p, q, rfl, rfl⟩ := equal_mem_allFormulaCodes hts
    exact (satisfactionSet_holds_iff c (.equal p q) v).trans
      (equal_clause_iff _ _ (TermEvaluation.evaluationSet_value_iff c p v)
        (TermEvaluation.evaluationSet_value_iff c q v)).symm
  · intro φ ψ hφψ
    obtain ⟨p, q, rfl, rfl⟩ := imp_mem_allFormulaCodes hφψ
    exact (satisfactionSet_holds_iff c (.imp p q) v).trans
      (imp_congr (satisfactionSet_holds_iff c p v).symm (satisfactionSet_holds_iff c q v).symm)
  · intro φ hφ
    obtain ⟨p, rfl⟩ := all_mem_allFormulaCodes hφ
    refine (satisfactionSet_holds_iff c (.all p) v).trans ?_
    constructor
    · intro hall x hx
      let a : c.domain := ⟨x, hx⟩
      refine ⟨natSet (k + 1),
        assignmentGraph (fun i => ((Fin.snoc v a : Fin (k + 1) → c.domain) i).val), ?_, ?_, ?_⟩
      · exact (Scotts.FOL.Satisfaction.succ_iff _ _).mpr (natSet_succ k)
      · exact (Scotts.FOL.Satisfaction.append_iff _ _ _ _).mpr
          (Scotts.FOL.Satisfaction.assignmentGraph_snoc_subtype v a)
      · exact (satisfactionSet_holds_iff c p (Fin.snoc v a)).mpr (hall a)
    · intro hall x
      obtain ⟨m, w, hsucc, happend, htrue⟩ := hall x.val x.property
      have hm : m = natSet (k + 1) :=
        (Scotts.FOL.Satisfaction.succ_iff _ _).mp hsucc |>.trans (natSet_succ k).symm
      have hw : w = assignmentGraph (fun i => ((Fin.snoc v x : Fin (k + 1) → c.domain) i).val) :=
        ((Scotts.FOL.Satisfaction.append_iff _ _ _ _).mp happend).trans
          (Scotts.FOL.Satisfaction.assignmentGraph_snoc_subtype v x).symm
      rw [hm, hw] at htrue
      exact (satisfactionSet_holds_iff c p (Fin.snoc v x)).mp htrue

private theorem recursionPredicate_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (ts : Fin 9 → Tm) (v : Fin n → ZFSet.{0}) :
    (Scotts.FOL.Composition.predicateF recursionFormula ts n).Realize e v ↔
      Sem.recursion
        ((ts 0 n).realize (Sum.elim default v)) ((ts 1 n).realize (Sum.elim default v))
        ((ts 2 n).realize (Sum.elim default v)) ((ts 3 n).realize (Sum.elim default v))
        ((ts 4 n).realize (Sum.elim default v)) ((ts 5 n).realize (Sum.elim default v))
        ((ts 6 n).realize (Sum.elim default v)) ((ts 7 n).realize (Sum.elim default v))
        ((ts 8 n).realize (Sum.elim default v)) := by
  rw [predicateF_realize_empty]
  rw [show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  have hv : (fun i => (ts i n).realize (Sum.elim default v)) =
      ![(ts 0 n).realize (Sum.elim default v), (ts 1 n).realize (Sum.elim default v),
        (ts 2 n).realize (Sum.elim default v), (ts 3 n).realize (Sum.elim default v),
        (ts 4 n).realize (Sum.elim default v), (ts 5 n).realize (Sum.elim default v),
        (ts 6 n).realize (Sum.elim default v), (ts 7 n).realize (Sum.elim default v),
        (ts 8 n).realize (Sum.elim default v)] := by funext i; fin_cases i <;> rfl
  rw [hv, recursionFormula_realize_iff]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem satisfactionFormula_realize_iff (D z₀ z₁ plus times φ n v : ZFSet.{0}) :
    satisfactionFormula.Realize default ![D, z₀, z₁, plus, times, φ, n, v] ↔
      ∃ T F E S, Sem.recursion D z₀ z₁ plus times T F E S ∧ φ ∈ F ∧ Sem.holds S n φ v := by
  simp only [satisfactionFormula, satisfactionF, exF, BoundedFormula.realize_ex,
    andsF, andF, BoundedFormula.realize_inf]
  apply exists_congr
  intro T
  apply exists_congr
  intro F
  apply exists_congr
  intro E
  apply exists_congr
  intro S
  apply and_congr
  · rw [recursionPredicate_realize]
    rfl
  · simp [holdsF, Scotts.FOL.Satisfaction.holdsF, memF, Relations.boundedFormula₂,
      Relations.boundedFormula, varT, pairT, BoundedFormula.Realize,
      Sem.holds, Scotts.FOL.Satisfaction.Sem.holds]

theorem satisfactionFormula_tree_iff (c : Code.{0}) (φ : FormulaTree) {n : ℕ} (v : Fin n → c.domain) :
    satisfactionFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul,
      φ.code, natSet n, assignmentGraph fun i => (v i).val] ↔ φ.Realize c v := by
  rw [satisfactionFormula_realize_iff]
  constructor
  · rintro ⟨T, F, E, S, h, hφ, hs⟩
    exact (recursion_holds_iff h φ v hφ).mp hs
  · intro hφ
    exact ⟨TermEvaluation.allTermCodes, allFormulaCodes, TermEvaluation.evaluationSet c,
      satisfactionSet c, satisfactionSet_recursion c, code_mem_allFormulaCodes φ,
      (satisfactionSet_holds_iff c φ v).mpr hφ⟩

attribute [local instance] Code.decodedStructure

/-- The one uniform set-theory formula defines satisfaction of every actual
Mathlib arithmetic formula on every finite assignment in a valid code. -/
theorem satisfactionFormula_formula_iff (c : Code.{0}) {n : ℕ}
    (φ : language.Formula (Fin n)) (v : Fin n → c.domain) :
    satisfactionFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul,
      (SyntaxTrees.ofFormula (BoundedFormula.relabel Sum.inr φ)).code, natSet n,
      assignmentGraph fun i => (v i).val] ↔ φ.Realize v :=
  (satisfactionFormula_tree_iff c _ v).trans (formula_tree_realize_iff φ v)

end Scotts.Arithmetic.Satisfaction
end Mod_Scotts_Arithmetic_Satisfaction

section Mod_Scotts_Forcing_RankLevelUniqueness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Uniqueness of the actual Boolean rank-level predicate

The proof compares two asserted hierarchy graphs by induction on a ground
ordinal, locally deciding members of its check name. No existence theorem for a
Boolean hierarchy and no transfer from standard-set semantics is assumed.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.RankLevelUniqueness

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def inSuccessorValue (i θ : bSet β) : β := (i ∈ᴮ θ) ⊔ (i =ᴮ θ)

noncomputable def hierarchyTotalValue (θ h : bSet β) : β :=
  ⨅ i : bSet β, imp (inSuccessorValue i θ) (⨆ V : bSet β,
    (pair i V ∈ᴮ h) ⊓ ⨅ W : bSet β, imp (pair i W ∈ᴮ h) (W =ᴮ V))

noncomputable def hierarchyShapeValue (θ h : bSet β) : β :=
  ⨅ z : bSet β, imp (z ∈ᴮ h) (⨆ i : bSet β, inSuccessorValue i θ ⊓
    ⨆ V : bSet β, z =ᴮ pair i V)

noncomputable def predecessorValue (h i x : bSet β) : β :=
  ⨆ j : bSet β, (j ∈ᴮ i) ⊓ ⨆ U : bSet β, (pair j U ∈ᴮ h) ⊓ (x ⊆ᴮ U)

noncomputable def hierarchyRecursionValue (h : bSet β) : β :=
  ⨅ i : bSet β, ⨅ V : bSet β, imp (pair i V ∈ᴮ h)
    (⨅ x : bSet β, _root_.biimp (x ∈ᴮ V) (predecessorValue h i x))

noncomputable def hierarchyValue (θ h : bSet β) : β :=
  hierarchyTotalValue θ h ⊓ (hierarchyShapeValue θ h ⊓ hierarchyRecursionValue h)

noncomputable def rankLevelValue (θ V : bSet β) : β :=
  ⨆ h : bSet β, hierarchyValue θ h ⊓ (pair θ V ∈ᴮ h)

private theorem local_iSup {ι : Type*} (f : ι → β) {Γ : β} (hΓ : ⊥ < Γ) (h : Γ ≤ ⨆ i, f i) :
    ∃ (i : ι) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

private theorem check_inSuccessor {a b : Ordinal} (hab : a ≤ b) :
    (⊤ : β) ≤ inSuccessorValue (check a.toPSet) (check b.toPSet) := by
  rcases lt_or_eq_of_le hab with h | rfl
  · exact (check_mem (PSet.mk_mem_mk_of_lt h)).trans le_sup_left
  · exact bv_refl.trans le_sup_right

private theorem hierarchy_total {θ h i : bSet β} {Γ : β}
    (hh : Γ ≤ hierarchyValue θ h) (hi : Γ ≤ inSuccessorValue i θ) :
    Γ ≤ ⨆ V : bSet β, (pair i V ∈ᴮ h) ⊓ ⨅ W : bSet β, imp (pair i W ∈ᴮ h) (W =ᴮ V) :=
  (le_inf (hh.trans (inf_le_left.trans (iInf_le _ i))) hi).trans bv_imp_elim

private theorem hierarchy_recursion {θ h i V : bSet β} {Γ : β}
    (hh : Γ ≤ hierarchyValue θ h) (hV : Γ ≤ pair i V ∈ᴮ h) (x : bSet β) :
    Γ ≤ _root_.biimp (x ∈ᴮ V) (predecessorValue h i x) :=
  ((le_inf (hh.trans (inf_le_right.trans (inf_le_right.trans
    ((iInf_le _ i).trans (iInf_le _ V))))) hV).trans bv_imp_elim).trans (iInf_le _ x)

/-- Comparing hierarchy values uses only actual Boolean totality and recursion. -/
theorem hierarchy_subset (α : Ordinal) (h k : bSet β) :
    ∀ (δ : Ordinal), δ ≤ α → ∀ (V W : bSet β) (Γ : β),
      Γ ≤ hierarchyValue (check α.toPSet) h → Γ ≤ hierarchyValue (check α.toPSet) k →
      Γ ≤ pair (check δ.toPSet) V ∈ᴮ h → Γ ≤ pair (check δ.toPSet) W ∈ᴮ k → Γ ≤ V ⊆ᴮ W := by
  intro δ
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    intro hδα V W Γ hh hk hV hW
    rw [subset_unfold']
    apply le_iInf; intro x; rw [← deduction]
    apply FiniteCheck.le_of_locally_le
    intro Δ hΔ hΔle
    have hΔΓ : Δ ≤ Γ := hΔle.trans inf_le_left
    have hp : Δ ≤ predecessorValue h (check δ.toPSet) x :=
      (le_inf ((hierarchy_recursion (hΔΓ.trans hh) (hΔΓ.trans hV) x).trans inf_le_left)
        (hΔle.trans inf_le_right)).trans bv_imp_elim
    obtain ⟨j, Δ₁, hΔ₁, h₁Δ, hj⟩ := local_iSup _ hΔ hp
    obtain ⟨t, Δ₂, hΔ₂, h₂₁, ht⟩ := eq_check_of_mem_check hΔ₁ (hj.trans inf_le_left)
    obtain ⟨γ, hγδ, htγ⟩ := Ordinal.mem_toPSet_iff.mp (PSet.func_mem δ.toPSet t)
    have hjγ : Δ₂ ≤ j =ᴮ check γ.toPSet := bv_trans ht (check_bv_eq htγ)
    obtain ⟨U, Δ₃, hΔ₃, h₃₂, hU⟩ := local_iSup _ hΔ₂ (h₂₁.trans (hj.trans inf_le_right))
    have h₃Γ : Δ₃ ≤ Γ := h₃₂.trans (h₂₁.trans (h₁Δ.trans hΔΓ))
    have hγU : Δ₃ ≤ pair (check γ.toPSet) U ∈ᴮ h :=
      subst_congr_mem_left' (pair_congr (h₃₂.trans hjγ) bv_refl) (hU.trans inf_le_left)
    have hkt := hierarchy_total (h₃Γ.trans hk)
      (show Δ₃ ≤ inSuccessorValue (check γ.toPSet) (check α.toPSet) from
        le_top.trans (check_inSuccessor (hγδ.le.trans hδα)))
    obtain ⟨T, Δ₄, hΔ₄, h₄₃, hT⟩ := local_iSup _ hΔ₃ hkt
    have h₄Γ : Δ₄ ≤ Γ := h₄₃.trans h₃Γ
    have hUT : Δ₄ ≤ U ⊆ᴮ T := ih γ hγδ (hγδ.le.trans hδα) U T Δ₄
      (h₄Γ.trans hh) (h₄Γ.trans hk) (h₄₃.trans hγU) (hT.trans inf_le_left)
    have hxT : Δ₄ ≤ x ⊆ᴮ T :=
      (le_inf (h₄₃.trans (hU.trans inf_le_right)) hUT).trans subset_trans
    have hpred : Δ₄ ≤ predecessorValue k (check δ.toPSet) x := by
      apply le_iSup_of_le (check γ.toPSet)
      apply le_inf (check_mem (PSet.mk_mem_mk_of_lt hγδ))
      exact le_iSup_of_le T (le_inf (hT.trans inf_le_left) hxT)
    refine ⟨Δ₄, hΔ₄, h₄₃.trans (h₃₂.trans (h₂₁.trans h₁Δ)), ?_⟩
    exact (le_inf ((hierarchy_recursion (h₄Γ.trans hk) (h₄Γ.trans hW) x).trans inf_le_right)
      hpred).trans bv_imp_elim

theorem hierarchy_unique (α δ : Ordinal) (hδα : δ ≤ α) (h k V W : bSet β) {Γ : β}
    (hh : Γ ≤ hierarchyValue (check α.toPSet) h) (hk : Γ ≤ hierarchyValue (check α.toPSet) k)
    (hV : Γ ≤ pair (check δ.toPSet) V ∈ᴮ h) (hW : Γ ≤ pair (check δ.toPSet) W ∈ᴮ k) :
    Γ ≤ V =ᴮ W := by
  rw [eq_iff_subset_subset]
  exact le_inf (hierarchy_subset α h k δ hδα V W Γ hh hk hV hW)
    (hierarchy_subset α k h δ hδα W V Γ hk hh hW hV)

/-- Two asserted rank levels at a check ordinal have Boolean equality. -/
theorem rankLevel_unique (α : Ordinal) (V W : bSet β) :
    rankLevelValue (check α.toPSet) V ⊓ rankLevelValue (check α.toPSet) W ≤ V =ᴮ W := by
  rw [rankLevelValue, rankLevelValue, iSup_inf_eq]
  apply iSup_le; intro h
  rw [inf_iSup_eq]
  apply iSup_le; intro k
  exact hierarchy_unique α α le_rfl h k V W
    (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_left)
    (inf_le_left.trans inf_le_right) (inf_le_right.trans inf_le_right)

section Formula

open Fol Erdos501.FOL Scotts.FOL.RankLevels

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rankHierarchyFormula_realize (θ h : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons h (.cons θ .nil))
      (tr rankHierarchyFormula) .nil = hierarchyValue θ h := by
  simp only [rankHierarchyFormula, rankHierarchyF, inSuccessorF, appF, subsetF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, memF, eqF, varT, pairT,
    tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  simp only [hierarchyValue, hierarchyTotalValue, hierarchyShapeValue,
    hierarchyRecursionValue, predecessorValue, inSuccessorValue, subset_unfold']
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem rankLevelFormula_realize (θ X : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons X (.cons θ .nil))
      (tr rankLevelFormula) .nil = rankLevelValue θ X := by
  simp only [rankLevelFormula, rankLevelF, rankHierarchyF, inSuccessorF, appF, subsetF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, memF, eqF, varT, pairT,
    tr_inf, tr_sup, tr_equal, tr_iff, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair',
    boolean_realize_bounded_term, DVec.nth, V_forall, V_eq,
    imp_bot, compl_iInf, compl_compl]
  simp only [← material_biimp]
  simp only [rankLevelValue, hierarchyValue, hierarchyTotalValue, hierarchyShapeValue,
    hierarchyRecursionValue, predecessorValue, inSuccessorValue, subset_unfold']
  rfl

/-- Covariance concerns the literal rank-level formula in the actual Boolean model. -/
theorem rankLevel_covariance (σ : β ≃o β) (θ X : bSet β) :
    rankLevelValue (mapName σ θ) (mapName σ X) = σ (rankLevelValue θ X) := by
  calc
    _ = boolean_realize_bounded_formula (S := V β)
        (.cons (mapName σ X) (.cons (mapName σ θ) .nil)) (tr rankLevelFormula) .nil :=
      (rankLevelFormula_realize _ _).symm
    _ = σ (boolean_realize_bounded_formula (S := V β) (.cons X (.cons θ .nil))
        (tr rankLevelFormula) .nil) :=
      Expanded.boundedFormula_covariance σ (.cons X (.cons θ .nil)) (tr rankLevelFormula) .nil
    _ = _ := congrArg σ (rankLevelFormula_realize θ X)

/-- An asserted rank level at a check height is fixed below each invariant condition. -/
theorem rankLevel_fixed (σ : β ≃o β) (α : Ordinal) (X : bSet β) {Γ : β}
    (hΓ : σ Γ = Γ) (hX : Γ ≤ rankLevelValue (check α.toPSet) X) :
    Γ ≤ mapName σ X =ᴮ X := by
  have hm : Γ ≤ rankLevelValue (check α.toPSet) (mapName σ X) := by
    have h := σ.monotone hX
    rw [hΓ, ← rankLevel_covariance, mapName_check] at h
    exact h
  exact (le_inf hm hX).trans (rankLevel_unique α (mapName σ X) X)

theorem rankLevelFormula_fixed (σ : β ≃o β) (α : Ordinal) (X : bSet β) {Γ : β}
    (hΓ : σ Γ = Γ)
    (hX : Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons X (.cons (check α.toPSet) .nil)) (tr rankLevelFormula) .nil) :
    Γ ≤ mapName σ X =ᴮ X :=
  rankLevel_fixed σ α X hΓ (hX.trans_eq (rankLevelFormula_realize _ _))

end Formula

end Scotts.Forcing.RankLevelUniqueness
end Mod_Scotts_Forcing_RankLevelUniqueness

section Mod_Scotts_Forcing_TreeCertificateTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Structural truth from genuine Boolean satisfaction certificates

The recursive truth value below uses actual Boolean equality, membership and
quantification restricted to the named domain.  This first induction theorem
covers all well-scoped quantifier-free trees.  It does not assume existence of a
certificate, or transfer the standard-set satisfaction theorem to Boolean models.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.TreeCertificateTruth

open SyntaxGrounding AssignmentLocalization SatisfactionClauses
open Scotts.SetTheory.FormulaTrees Scotts.SetTheory.AssignmentGraphs

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- The Boolean constructor name of a genuine finite tree. -/
noncomputable def treeName : Tree → bSet β
  | .falsum => botB
  | .equal i j => binaryB 1 (check (PSet.ofNat i)) (check (PSet.ofNat j))
  | .mem i j => binaryB 2 (check (PSet.ofNat i)) (check (PSet.ofNat j))
  | .imp p q => binaryB 3 (treeName p) (treeName q)
  | .all p => allB (treeName p)

theorem treeName_check (p : Tree) : (⊤ : β) ≤ treeName p =ᴮ check (codeP p) := by
  induction p with
  | falsum =>
    exact bv_trans (pair_congr (tagB_check 0)
      (show (⊤ : β) ≤ (∅ : bSet β) =ᴮ check (∅ : PSet) by
        rw [check_empty_eq_empty]; exact bv_refl)) (bv_symm check_pset_pair)
  | equal i j =>
    exact bv_trans (pair_congr (tagB_check 1) (bv_symm check_pset_pair)) (bv_symm check_pset_pair)
  | mem i j =>
    exact bv_trans (pair_congr (tagB_check 2) (bv_symm check_pset_pair)) (bv_symm check_pset_pair)
  | imp p q hp hq =>
    exact bv_trans (pair_congr (tagB_check 3)
      (bv_trans (pair_congr hp hq) (bv_symm check_pset_pair))) (bv_symm check_pset_pair)
  | all p hp => exact bv_trans (pair_congr (tagB_check 4) hp) (bv_symm check_pset_pair)

theorem treeName_code (p : Tree) : (⊤ : β) ≤ treeName p =ᴮ check p.code.out :=
  bv_trans (treeName_check p) (check_codeP p)

/-- Explicit recursive Boolean truth on finite assignments into a named set domain. -/
noncomputable def treeTruth (A : bSet β) : Tree → {n : ℕ} → (Fin n → bSet β) → β
  | .falsum, _, _ => ⊥
  | .equal i j, n, v => if hi : i < n then if hj : j < n then v ⟨i, hi⟩ =ᴮ v ⟨j, hj⟩ else ⊥ else ⊥
  | .mem i j, n, v => if hi : i < n then if hj : j < n then v ⟨i, hi⟩ ∈ᴮ v ⟨j, hj⟩ else ⊥ else ⊥
  | .imp p q, _, v => imp (treeTruth A p v) (treeTruth A q v)
  | .all p, _, v => ⨅ x : bSet β, imp (x ∈ᴮ A) (treeTruth A p (Fin.snoc v x))

/-- Precisely the trees covered by the first structural certificate proof. -/
def QuantifierFreeIn (n : ℕ) : Tree → Prop
  | .falsum => True
  | .equal i j => i < n ∧ j < n
  | .mem i j => i < n ∧ j < n
  | .imp p q => QuantifierFreeIn n p ∧ QuantifierFreeIn n q
  | .all _ => False

private theorem restricted_imp_le {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b ≤ Γ ⊓ imp a' b' := by
  apply le_inf inf_le_left
  rw [← deduction]
  have hΓ : Γ ⊓ imp a b ⊓ a' ≤ Γ := inf_le_left.trans inf_le_left
  have ha' : Γ ⊓ imp a b ⊓ a' ≤ a :=
    ((le_inf hΓ inf_le_right).trans_eq ha.symm).trans inf_le_right
  have hb₀ : Γ ⊓ imp a b ⊓ a' ≤ b :=
    (le_inf (inf_le_left.trans inf_le_right) ha').trans bv_imp_elim
  exact ((le_inf hΓ hb₀).trans_eq hb).trans inf_le_right

private theorem restricted_imp_congr {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b = Γ ⊓ imp a' b' :=
  le_antisymm (restricted_imp_le ha hb) (restricted_imp_le ha.symm hb.symm)

theorem domainP_mem_omega (n : ℕ) : (⊤ : β) ≤ check (domainP n) ∈ᴮ omega := by
  apply check_mem
  apply PSet.mem_iff.mpr
  change ZFSet.mk (domainP n) ∈ ZFSet.omega
  rw [domainP_mk]
  exact natSet_mem_omega n

/-- Every actual recursion certificate gives the recursive Boolean truth of a
well-scoped quantifier-free tree on its normalized finite assignment. -/
theorem recursion_quantifierFree (n : ℕ) (A F S g : bSet β) {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hg : Γ ≤ assignmentValue (check (domainP n)) A g)
    (p : Tree) (hp : QuantifierFreeIn n p) (hF : Γ ≤ treeName p ∈ᴮ F) :
    Γ ⊓ holdsValue S (check (domainP n)) (treeName p) g =
      Γ ⊓ treeTruth A p (tupleValues n A g
        (hg.trans (assignmentValue_le_is_function _ _ _))) := by
  have hn : Γ ≤ check (domainP n) ∈ᴮ omega := le_top.trans (domainP_mem_omega n)
  let hf := hg.trans (assignmentValue_le_is_function _ _ _)
  induction p with
  | falsum =>
    change _ = Γ ⊓ ⊥
    rw [inf_bot_eq]
    exact recursion_falsum hr hn hg hF
  | equal i j =>
    obtain ⟨hi, hj⟩ := hp
    simp only [treeTruth, dif_pos hi, dif_pos hj]
    exact (recursion_equal hr hn hg (mem_check_of_mem (x := PSet.omega) (i := ULift.up i))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up j)) hF).trans
      (atomicEqual_normalized n A g hf ⟨i, hi⟩ ⟨j, hj⟩)
  | mem i j =>
    obtain ⟨hi, hj⟩ := hp
    simp only [treeTruth, dif_pos hi, dif_pos hj]
    exact (recursion_mem hr hn hg (mem_check_of_mem (x := PSet.omega) (i := ULift.up i))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up j)) hF).trans
      (atomicMem_normalized n A g hf ⟨i, hi⟩ ⟨j, hj⟩)
  | imp p q ihp ihq =>
    obtain ⟨hp, hq⟩ := hp
    have hs := recursion_subformulas_imp hr hF
    exact (recursion_imp hr hn hg hF).trans
      (restricted_imp_congr (ihp hp (hs.trans inf_le_left)) (ihq hq (hs.trans inf_le_right)))
  | all p _ => exact hp.elim

private theorem holds_restricted_congr {Γ : β} (S n g : bSet β) {p q : bSet β}
    (he : Γ ≤ p =ᴮ q) : Γ ⊓ holdsValue S n p g = Γ ⊓ holdsValue S n q g := by
  apply le_antisymm
  · exact le_inf inf_le_left (subst_congr_mem_left'
      (pair_congr (inf_le_left.trans he) bv_refl) inf_le_right)
  · exact le_inf inf_le_left (subst_congr_mem_left'
      (pair_congr (bv_symm (inf_le_left.trans he)) bv_refl) inf_le_right)

/-- The structural theorem with the original genuine ground `Tree.code` parameter. -/
theorem recursion_quantifierFree_check (n : ℕ) (A F S g : bSet β) {Γ : β}
    (hr : Γ ≤ recursionValue A F S) (hg : Γ ≤ assignmentValue (check (domainP n)) A g)
    (p : Tree) (hp : QuantifierFreeIn n p) (hF : Γ ≤ check p.code.out ∈ᴮ F) :
    Γ ⊓ holdsValue S (check (domainP n)) (check p.code.out) g =
      Γ ⊓ treeTruth A p (tupleValues n A g
        (hg.trans (assignmentValue_le_is_function _ _ _))) := by
  have he : Γ ≤ treeName p =ᴮ check p.code.out := le_top.trans (treeName_code p)
  exact (holds_restricted_congr S _ g he).symm.trans
    (recursion_quantifierFree n A F S g hr hg p hp (subst_congr_mem_left' (bv_symm he) hF))

end Scotts.Forcing.TreeCertificateTruth
end Mod_Scotts_Forcing_TreeCertificateTruth

section Mod_Scotts_Cohen_FactorAmalgamation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Relative amalgamation for presented Cohen factors

Independent placement reduces a pair of strongly presented extensions to coordinate
factors with precisely the prescribed overlap. Their actions then amalgamate on one
countable factor, with the placement independent of the number of actions.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u}

/-- Restriction to a specified image, keeping the ambient values definitionally unchanged. -/
noncomputable def imageOntoOrderIso {α : Type*} [PartialOrder α]
    (g : α ≃o α) (C D : Set α) (h : g '' C = D) : C ≃o D where
  toFun a := ⟨g a.val, h ▸ Set.mem_image_of_mem g a.property⟩
  invFun b := ⟨g.symm b.val, by
    have hb : b.val ∈ g '' C := by rw [h]; exact b.property
    obtain ⟨a, ha, hab⟩ := hb
    rw [← hab, OrderIso.symm_apply_apply]
    exact ha⟩
  left_inv a := Subtype.ext (g.symm_apply_apply a.val)
  right_inv b := Subtype.ext (g.apply_symm_apply b.val)
  map_rel_iff' := by
    intro a b
    change g a.val ≤ g b.val ↔ a.val ≤ b.val
    exact g.le_iff_le

/-- Conjugation transporting an action along an ambient isomorphism. -/
def transportAuto {α : Type*} [PartialOrder α] (v g : α ≃o α) : α ≃o α :=
  v.symm.trans (g.trans v)

@[simp] theorem transportAuto_apply {α : Type*} [PartialOrder α]
    (v g : α ≃o α) (x : α) : transportAuto v g x = v (g (v.symm x)) := rfl

theorem transportAuto_image {α : Type*} [PartialOrder α]
    (v g : α ≃o α) (C : Set α) :
    transportAuto v g '' (v '' C) = v '' (g '' C) := by
  ext x
  simp only [Set.mem_image, transportAuto_apply]
  constructor
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨g y, ⟨y, hy, rfl⟩, by rw [OrderIso.symm_apply_apply]⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨v y, ⟨y, hy, rfl⟩, by rw [OrderIso.symm_apply_apply]⟩

theorem symm_image_image {α : Type*} [PartialOrder α]
    (v : α ≃o α) (C : Set α) : v.symm '' (v '' C) = C := by
  ext x
  simp

theorem image_eq_self_iff_mem {α : Type*} [PartialOrder α]
    (g : α ≃o α) (C : Set α) :
    g '' C = C ↔ ∀ x, g x ∈ C ↔ x ∈ C := by
  constructor
  · intro h x
    have hx : g x ∈ g '' C ↔ x ∈ C := g.injective.mem_set_image
    rwa [h] at hx
  · intro h
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact (h y).mpr hy
    · intro hx
      refine ⟨g.symm x, ?_, g.apply_symm_apply x⟩
      exact (h (g.symm x)).mp (by rwa [OrderIso.apply_symm_apply])

/-- Relative amalgamation with a literal coordinate presentation on the first side.
The output tracks the common countable union factor and the entire placed second factor. -/
theorem simultaneous_independent_amalgamation [Uncountable I] {K : Type*}
    (s t r q : Set I) (hr : r.Countable) (ht : t.Countable) (hq : q.Countable)
    (hst : s ⊆ t) (hrq : r ⊆ q) (w : Algebra I ≃o Algebra I)
    (hbase : w '' coordinateFactor r = coordinateFactor s)
    (σ τ : K → Algebra I ≃o Algebra I)
    (hσbase : ∀ k, σ k '' coordinateFactor s = coordinateFactor s)
    (hσ : ∀ k, σ k '' coordinateFactor t = coordinateFactor t)
    (hτ : ∀ k, τ k '' (w '' coordinateFactor q) = w '' coordinateFactor q)
    (hagree : ∀ k (b : coordinateFactor s), σ k b.val = τ k b.val) :
    ∃ U : Set I, ∃ a : Algebra I ≃o Algebra I, ∃ g : K → Algebra I ≃o Algebra I,
      U.Countable ∧ Disjoint U t ∧
      (∀ b : coordinateFactor s, a b.val = b.val) ∧
      a '' (w '' coordinateFactor q) = coordinateFactor (s ∪ U) ∧
      ∀ k,
        g k '' coordinateFactor (t ∪ U) = coordinateFactor (t ∪ U) ∧
        (∀ b : coordinateFactor t, g k b.val = σ k b.val) ∧
        ∀ b ∈ w '' coordinateFactor q, g k (a b) = a (τ k b) := by
  classical
  obtain ⟨U, a, hU, hUt, hafix, haimage⟩ :=
    exists_independent_coordinate_placement r s t q hr ht hq hrq hst w hbase
  have hinter : t ∩ (s ∪ U) = s := by
    ext i
    constructor
    · rintro ⟨hit, his | hiU⟩
      · exact his
      · exact False.elim (Set.disjoint_left.mp hUt hiU hit)
    · intro his
      exact ⟨hst his, Or.inl his⟩
  have hunion : t ∪ (s ∪ U) = t ∪ U := by
    ext i
    simp only [Set.mem_union]
    constructor
    · rintro (hit | his | hiU)
      · exact Or.inl hit
      · exact Or.inl (hst his)
      · exact Or.inr hiU
    · rintro (hit | hiU)
      · exact Or.inl hit
      · exact Or.inr (Or.inr hiU)
  let τ' := fun k => transportAuto a (τ k)
  have hτ' : ∀ k, τ' k '' coordinateFactor (s ∪ U) = coordinateFactor (s ∪ U) := by
    intro k
    rw [← haimage, transportAuto_image, hτ k]
  have hagree' : ∀ k (b : coordinateFactor s), τ' k b.val = σ k b.val := by
    intro k b
    have hb : a.symm b.val = b.val := by
      apply a.injective
      rw [OrderIso.apply_symm_apply, hafix]
    have hσb : σ k b.val ∈ coordinateFactor s := by
      exact ((image_eq_self_iff_mem _ _).mp (hσbase k) b.val).mpr b.property
    change a (τ k (a.symm b.val)) = σ k b.val
    rw [hb, ← hagree k b]
    exact hafix ⟨σ k b.val, hσb⟩
  have hσinter : ∀ k, σ k '' coordinateFactor (t ∩ (s ∪ U)) =
      coordinateFactor (t ∩ (s ∪ U)) := by
    simpa only [hinter] using hσbase
  let ρ := fun k => imageOntoOrderIso (σ k) _ _ (hσinter k)
  let σ₀ := fun k => imageOntoOrderIso (σ k) _ _ (hσ k)
  let τ₀ := fun k => imageOntoOrderIso (τ' k) _ _ (hτ' k)
  have hσ₀ : ∀ k (b : coordinateFactor (t ∩ (s ∪ U))),
      (σ₀ k (includeCoordinateFactor Set.inter_subset_left b)).val = (ρ k b).val := by
    intro k b
    rfl
  have hτ₀ : ∀ k (b : coordinateFactor (t ∩ (s ∪ U))),
      (τ₀ k (includeCoordinateFactor Set.inter_subset_right b)).val = (ρ k b).val := by
    intro k b
    change τ' k b.val = σ k b.val
    exact hagree' k ⟨b.val, b.property.mono (by rw [hinter])⟩
  choose g hgs hgt hginv using fun k =>
    exists_coordinate_amalgamation t (s ∪ U) (ρ k) (σ₀ k) (τ₀ k) (hσ₀ k) (hτ₀ k)
  refine ⟨U, a, g, hU, hUt, hafix, haimage, ?_⟩
  intro k
  refine ⟨?_, hgs k, ?_⟩
  · apply (image_eq_self_iff_mem _ _).mpr
    intro b
    have h := hginv k b
    rw [hunion] at h
    exact h
  · intro b hb
    have hab : a b ∈ coordinateFactor (s ∪ U) :=
      haimage ▸ Set.mem_image_of_mem a hb
    have h := hgt k ⟨a b, hab⟩
    change g k (a b) = a (τ k (a.symm (a b))) at h
    rwa [OrderIso.symm_apply_apply] at h

theorem trans_image {α : Type*} [PartialOrder α] (v w : α ≃o α) (C : Set α) :
    v.trans w '' C = w '' (v '' C) := by
  exact (Set.image_image w v C).symm

/-- Simultaneous relative amalgamation for arbitrary strong presentations. The coordinates
`s ⊆ t` present the common base and the first factor through `v`; `r ⊆ q` present the
same base and the second factor through `w`. The resulting union factor is presented by
`v` on `t ∪ U`, so both strong inclusions, not merely set inclusions, are retained. -/
theorem simultaneous_presented_factor_amalgamation [Uncountable I] {K : Type*}
    (s t r q : Set I) (hr : r.Countable) (ht : t.Countable) (hq : q.Countable)
    (hst : s ⊆ t) (hrq : r ⊆ q) (v w : Algebra I ≃o Algebra I)
    (hbase : w '' coordinateFactor r = v '' coordinateFactor s)
    (σ τ : K → Algebra I ≃o Algebra I)
    (hσbase : ∀ k, σ k '' (v '' coordinateFactor s) = v '' coordinateFactor s)
    (hσ : ∀ k, σ k '' (v '' coordinateFactor t) = v '' coordinateFactor t)
    (hτ : ∀ k, τ k '' (w '' coordinateFactor q) = w '' coordinateFactor q)
    (hagree : ∀ k, ∀ b ∈ v '' coordinateFactor s, σ k b = τ k b) :
    ∃ U : Set I, ∃ a : Algebra I ≃o Algebra I, ∃ g : K → Algebra I ≃o Algebra I,
      U.Countable ∧ Disjoint U t ∧
      (∀ b ∈ v '' coordinateFactor s, a b = b) ∧
      a '' (w '' coordinateFactor q) = v '' coordinateFactor (s ∪ U) ∧
      ∀ k,
        g k '' (v '' coordinateFactor (t ∪ U)) = v '' coordinateFactor (t ∪ U) ∧
        (∀ b ∈ v '' coordinateFactor t, g k b = σ k b) ∧
        ∀ b ∈ w '' coordinateFactor q, g k (a b) = a (τ k b) := by
  let w₀ := w.trans v.symm
  let σ₀ := fun k => transportAuto v.symm (σ k)
  let τ₀ := fun k => transportAuto v.symm (τ k)
  have hbase₀ : w₀ '' coordinateFactor r = coordinateFactor s := by
    rw [trans_image, hbase, symm_image_image]
  have hpull : ∀ (f : Algebra I ≃o Algebra I) (C : Set (Algebra I)),
      f '' (v '' C) = v '' C → transportAuto v.symm f '' C = C := by
    intro f C hf
    have h := transportAuto_image v.symm f (v '' C)
    rw [symm_image_image, hf, symm_image_image] at h
    exact h
  have hσ₀base : ∀ k, σ₀ k '' coordinateFactor s = coordinateFactor s :=
    fun k => hpull (σ k) _ (hσbase k)
  have hσ₀ : ∀ k, σ₀ k '' coordinateFactor t = coordinateFactor t :=
    fun k => hpull (σ k) _ (hσ k)
  have hτ₀ : ∀ k, τ₀ k '' (w₀ '' coordinateFactor q) = w₀ '' coordinateFactor q := by
    intro k
    change transportAuto v.symm (τ k) '' (w.trans v.symm '' coordinateFactor q) = _
    rw [trans_image, transportAuto_image, hτ k]
  have hagree₀ : ∀ k (b : coordinateFactor s), σ₀ k b.val = τ₀ k b.val := by
    intro k b
    exact congrArg v.symm (hagree k (v b.val) (Set.mem_image_of_mem v b.property))
  obtain ⟨U, a₀, g₀, hU, hUt, hafix, haimage, hg⟩ :=
    simultaneous_independent_amalgamation s t r q hr ht hq hst hrq w₀ hbase₀
      σ₀ τ₀ hσ₀base hσ₀ hτ₀ hagree₀
  let a := transportAuto v a₀
  let g := fun k => transportAuto v (g₀ k)
  have hw₀ : v '' (w₀ '' coordinateFactor q) = w '' coordinateFactor q := by
    rw [trans_image]
    exact symm_image_image v.symm _
  refine ⟨U, a, g, hU, hUt, ?_, ?_, ?_⟩
  · rintro b ⟨c, hc, rfl⟩
    change v (a₀ (v.symm (v c))) = v c
    rw [OrderIso.symm_apply_apply, hafix ⟨c, hc⟩]
  · change transportAuto v a₀ '' (w '' coordinateFactor q) = _
    rw [← hw₀, transportAuto_image, haimage]
  · intro k
    refine ⟨?_, ?_, ?_⟩
    · change transportAuto v (g₀ k) '' (v '' coordinateFactor (t ∪ U)) = _
      rw [transportAuto_image, (hg k).1]
    · rintro b ⟨c, hc, rfl⟩
      change v (g₀ k (v.symm (v c))) = σ k (v c)
      rw [OrderIso.symm_apply_apply, (hg k).2.1 ⟨c, hc⟩]
      change v (v.symm (σ k (v c))) = σ k (v c)
      exact v.apply_symm_apply _
    · intro b hb
      have hb₀ : v.symm b ∈ w₀ '' coordinateFactor q := by
        rw [trans_image]
        exact Set.mem_image_of_mem v.symm hb
      have h := (hg k).2.2 (v.symm b) hb₀
      change g₀ k (a₀ (v.symm b)) = a₀ (v.symm (τ k (v (v.symm b)))) at h
      rw [OrderIso.apply_symm_apply] at h
      change v (g₀ k (v.symm (v (a₀ (v.symm b))))) = v (a₀ (v.symm (τ k b)))
      rw [OrderIso.symm_apply_apply, h]

/-- An ambient extension of an onto local isomorphism has exactly its specified image. -/
theorem extension_image {α : Type*} [PartialOrder α] {C D : Set α}
    (f : C ≃o D) (g : α ≃o α) (hg : ∀ b : C, g b.val = (f b).val) :
    g '' C = D := by
  ext x
  constructor
  · rintro ⟨b, hb, rfl⟩
    rw [hg ⟨b, hb⟩]
    exact (f ⟨b, hb⟩).property
  · intro hx
    let b := f.symm ⟨x, hx⟩
    refine ⟨b.val, b.property, ?_⟩
    rw [hg b]
    exact congrArg Subtype.val (f.apply_symm_apply ⟨x, hx⟩)

/-- The local-action version of relative amalgamation. No ambient extension of any input
map is assumed: all extensions are supplied by the proved factor-extension theorem.
Restricting each output `g k` to the displayed invariant union factor gives its local
amalgamating automorphism. -/
theorem simultaneous_local_factor_amalgamation [Uncountable I] {K : Type*}
    (s t r q : Set I) (hr : r.Countable) (ht : t.Countable) (hq : q.Countable)
    (hst : s ⊆ t) (hrq : r ⊆ q) (v w : Algebra I ≃o Algebra I)
    (hbase : w '' coordinateFactor r = v '' coordinateFactor s)
    (ρ : K → (v '' coordinateFactor s) ≃o (v '' coordinateFactor s))
    (σ : K → (v '' coordinateFactor t) ≃o (v '' coordinateFactor t))
    (τ : K → (w '' coordinateFactor q) ≃o (w '' coordinateFactor q))
    (hσ : ∀ k (b : v '' coordinateFactor s) (hb : b.val ∈ v '' coordinateFactor t),
      (σ k ⟨b.val, hb⟩).val = (ρ k b).val)
    (hτ : ∀ k (b : v '' coordinateFactor s) (hb : b.val ∈ w '' coordinateFactor q),
      (τ k ⟨b.val, hb⟩).val = (ρ k b).val) :
    ∃ U : Set I, ∃ a : Algebra I ≃o Algebra I, ∃ g : K → Algebra I ≃o Algebra I,
      U.Countable ∧ Disjoint U t ∧
      (∀ b ∈ v '' coordinateFactor s, a b = b) ∧
      a '' (w '' coordinateFactor q) = v '' coordinateFactor (s ∪ U) ∧
      ∀ k,
        g k '' (v '' coordinateFactor (t ∪ U)) = v '' coordinateFactor (t ∪ U) ∧
        (∀ b : v '' coordinateFactor t, g k b.val = (σ k b).val) ∧
        ∀ b : w '' coordinateFactor q, g k (a b.val) = a (τ k b).val := by
  classical
  let D₀ : PresentedFactor I := ⟨t, ht, v⟩
  let D₁ : PresentedFactor I := ⟨q, hq, w⟩
  choose σ' hσ' using fun k => PresentedFactor.exists_extension D₀ D₀ (σ k)
  choose τ' hτ' using fun k => PresentedFactor.exists_extension D₁ D₁ (τ k)
  have hC₀ : v '' coordinateFactor s ⊆ v '' coordinateFactor t :=
    Set.image_mono (fun _ hb => hb.mono hst)
  have hC₁ : v '' coordinateFactor s ⊆ w '' coordinateFactor q := by
    rw [← hbase]
    exact Set.image_mono (fun _ hb => hb.mono hrq)
  have hσ'base : ∀ k, σ' k '' (v '' coordinateFactor s) = v '' coordinateFactor s := by
    intro k
    apply extension_image (ρ k) (σ' k)
    intro b
    exact (hσ' k ⟨b.val, hC₀ b.property⟩).trans (hσ k b _)
  have hagree : ∀ k, ∀ b ∈ v '' coordinateFactor s, σ' k b = τ' k b := by
    intro k b hb
    rw [hσ' k ⟨b, hC₀ hb⟩, hτ' k ⟨b, hC₁ hb⟩]
    exact (hσ k ⟨b, hb⟩ _).trans (hτ k ⟨b, hb⟩ _).symm
  obtain ⟨U, a, g, hU, hUt, hafix, haimage, hg⟩ :=
    simultaneous_presented_factor_amalgamation s t r q hr ht hq hst hrq v w hbase
      σ' τ' hσ'base (fun k => extension_image (σ k) (σ' k) (hσ' k))
      (fun k => extension_image (τ k) (τ' k) (hτ' k)) hagree
  refine ⟨U, a, g, hU, hUt, hafix, haimage, ?_⟩
  intro k
  refine ⟨(hg k).1, ?_, ?_⟩
  · intro b
    exact ((hg k).2.1 b.val b.property).trans (hσ' k b)
  · intro b
    exact ((hg k).2.2 b.val b.property).trans (congrArg a (hτ' k b))

end Scotts.Cohen
end Mod_Scotts_Cohen_FactorAmalgamation

section Mod_Scotts_Cohen_GenericRealFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A literal first-order formula for the ground-cover condition on a real.
The ground parameter is a set of families of finite-pattern open codes. The
formula says that each family is met. Its interpretation is exactly the
condition from which `genericRealHom` was constructed; no genericity predicate
or homomorphism is added to the first-order language. -/

namespace Scotts.Cohen.OpenReading

open bSet Lattice Fol Erdos501.FOL FirstOrder FirstOrder.Language
open scoped Flypitch

noncomputable def openCoverCode (D : Set (Algebra ℕ)) : PSet :=
  .mk D (fun a => openCode a.val)

noncomputable def cohenCoverTable : PSet :=
  .mk {D : Set (Algebra ℕ) // sSup D = ⊤} (fun D => openCoverCode D.val)

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem openValue_ext_code (r : bSet β) : B_ext (fun O => openValue O r) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_mem_right B_ext_const))

noncomputable def hitValue (D r : bSet β) : β :=
  ⨆ O : bSet β, (O ∈ᴮ D) ⊓ openValue O r

theorem hitValue_ext_cover (r : bSet β) : B_ext (fun D => hitValue D r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_mem_right B_ext_const)

noncomputable def coverValue (C r : bSet β) : β :=
  ⨅ D : bSet β, imp (D ∈ᴮ C) (hitValue D r)

theorem hitValue_check (D : Set (Algebra ℕ)) (r : bSet β) :
    hitValue (check (openCoverCode D)) r =
      ⨆ a : D, openValue (check (openCode a.val)) r := by
  rw [hitValue, ← bounded_exists (h_congr := openValue_ext_code r)]
  change (⨆ a : D, (⊤ : β) ⊓ openValue (check (openCode a.val)) r) = _
  simp only [top_inf_eq]

theorem coverValue_check (r : bSet β) :
    coverValue (check cohenCoverTable) r =
      ⨅ D : {D : Set (Algebra ℕ) // sSup D = ⊤},
        ⨆ a : D.val, openValue (check (openCode a.val)) r := by
  rw [coverValue, ← bounded_forall (h_congr := hitValue_ext_cover r)]
  change (⨅ D : {D : Set (Algebra ℕ) // sSup D = ⊤},
    imp (⊤ : β) (hitValue (check (openCoverCode D.val)) r)) = _
  simp only [imp, compl_top, bot_sup_eq, hitValue_check]

theorem coverValue_top_iff (r : bSet β) :
    (⊤ : β) ≤ coverValue (check cohenCoverTable) r ↔ MeetsGroundCohenCovers r := by
  rw [coverValue_check]
  constructor
  · intro h D hD
    exact top_unique (h.trans (iInf_le _ (⟨D, hD⟩ : {D : Set (Algebra ℕ) // sSup D = ⊤})))
  · intro hr
    apply le_iInf
    intro D
    rw [hr D.val D.property]

def coverF (C r : Tm) : Fm :=
  allIn C fun D => exIn (varT D) fun O => openF (varT O) r

def coverFormula : L.BoundedFormula Empty 2 := coverF (varT 0) (varT 1) 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem coverFormula_realize (C r : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons r (.cons C .nil))
      (tr coverFormula) .nil = coverValue C r := by
  simp only [coverFormula, coverF, openF, patternF, subsetF, allIn, exIn, allF, exF,
    andF, impF, notF, memF, varT, pairT, tr_inf, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair', boolean_realize_bounded_term,
    DVec.nth, V_forall, imp_bot, compl_iInf, compl_compl]
  simp only [coverValue, hitValue, openValue, patternValue, subset_unfold']

/-- The actual translated first-order formula has exactly the proved semantic
ground-cover meaning. It does not itself assert that `r` has no non-natural members. -/
theorem coverFormula_top_iff (r : bSet β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons r (.cons (check cohenCoverTable) .nil)) (tr coverFormula) .nil ↔
        MeetsGroundCohenCovers r := by
  rw [coverFormula_realize, coverValue_top_iff]

/-- The homomorphism interface follows from truth of a concrete formula with
one ground parameter, rather than from an assumed algebraic presentation. -/
theorem exists_hom_of_coverFormula (r : bSet β)
    (hr : (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons r (.cons (check cohenCoverTable) .nil)) (tr coverFormula) .nil) :
    ∃ j : CompleteLatticeHom (Algebra ℕ) β, ∀ n, nameBits r n = j (coordinateBit n) :=
  (meetsGroundCohenCovers_iff r).mp ((coverFormula_top_iff r).mp hr)

theorem coverFormula_realName_hom (j : CompleteLatticeHom (Algebra ℕ) β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (realName (fun n => j (coordinateBit n)))
        (.cons (check cohenCoverTable) .nil)) (tr coverFormula) .nil :=
  (coverFormula_top_iff _).mpr ((meetsGroundCohenCovers_iff _).mpr
    ⟨j, fun n => nameBits_realName _ n⟩)

end Scotts.Cohen.OpenReading
end Mod_Scotts_Cohen_GenericRealFormula

section Mod_Scotts_Cohen_GenericRealSupport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Capturing the entire Boolean presentation of a generic real in a countable
coordinate factor. Countable support of its bits suffices for all regular-open
values, since those values are joins of finite patterns. This does not assert
that the range is an automorphic image of a coordinate factor. -/

namespace Scotts.Cohen

open Set Flypitch.RegularOpens

universe u
variable {I J : Type u}

/-- For a complete homomorphism, support of the images of the coordinate
generators controls the images of all Boolean values. -/
theorem completeHom_range_supported (j : CompleteLatticeHom (Algebra J) (Algebra I))
    (s : Set I) (hs : ∀ n : J, Supports s (j (coordinateBit n)).val)
    (b : Algebra J) : Supports s (j b).val := by
  rw [eq_iSup_conditions b, map_iSup]
  apply Supports.boolean_iSup
  intro p
  rw [p.val.value_eq_bits, map_inf, map_iInf, map_iInf]
  apply Supports.inter
  · exact Supports.boolean_iInf fun n => hs n.val
  · apply Supports.boolean_iInf
    intro n
    rw [map_compl', compl_val]
    exact (hs n.val).perp

/-- A countably generated Cohen presentation has a single countable support
for its whole range, even though the complete range need not be countable. -/
theorem exists_countable_completeHom_range_support [Countable J]
    (j : CompleteLatticeHom (Algebra J) (Algebra I)) :
    ∃ s : Set I, s.Countable ∧ ∀ b : Algebra J, Supports s (j b).val := by
  classical
  choose s hsc hs using fun n : J => exists_countable_support (j (coordinateBit n))
  refine ⟨⋃ n, s n, Set.countable_iUnion hsc, ?_⟩
  apply completeHom_range_supported
  intro n
  exact (hs n).mono (Set.subset_iUnion _ n)

section GenericReal

open bSet OpenReading
open scoped Flypitch

variable {K : Type}

/-- The whole actual open-reading map of a ground-cover-generic real lies in
one countable coordinate factor. Each reading has a regular-open representative
on that same factor. -/
theorem genericReal_countable_factor (r : bSet (Algebra K))
    (hr : MeetsGroundCohenCovers r) :
    ∃ s : Set K, s.Countable ∧ ∀ b : Algebra ℕ,
      ∃ c : Algebra s, coordinateEmbed s c = openValue (check (openCode b)) r := by
  obtain ⟨s, hsc, hs⟩ := exists_countable_completeHom_range_support (genericRealHom r hr)
  refine ⟨s, hsc, fun b => ?_⟩
  refine ⟨(coordinateFactorIso s).symm ⟨genericRealHom r hr b, hs b⟩, ?_⟩
  exact (coordinateEmbed_factorIso_symm s _).trans (genericRealHom_apply r hr b)

end GenericReal

end Scotts.Cohen
end Mod_Scotts_Cohen_GenericRealSupport

section Mod_Scotts_Forcing_GenericPresentationTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The literal ground-table formula holds of the canonical generic filter.
More generally, its top truth is equivalent to the semantic genericity laws,
so the syntactic and algebraic notions are connected in both directions. -/

namespace Scotts.Forcing.GenericPresentationFormula

open bSet Lattice
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem meetValue_of_isGenericPresentation (H : bSet β) (hH : IsGenericPresentation H) :
    (⊤ : β) ≤ meetValue H (check (meetTable β)) := by
  apply le_iInf
  intro a
  apply le_iInf
  intro b
  apply le_iInf
  intro c
  rw [← deduction, top_inf_eq, check_unfold, mem_unfold]
  apply iSup_le
  intro ab
  change (⊤ : β) ⊓ (pair (pair a b) c =ᴮ check ((meetTable β).Func ab)) ≤ _
  rw [top_inf_eq]
  have he : (pair (pair a b) c =ᴮ check ((meetTable β).Func ab)) ≤
      pair (pair a b) c =ᴮ
        pair (pair (check (coefficientCode ab.1)) (check (coefficientCode ab.2)))
          (check (coefficientCode (ab.1 ⊓ ab.2))) :=
    bv_trans le_rfl (bv_trans check_pset_pair (pair_congr check_pset_pair bv_refl))
  obtain ⟨hab, hc⟩ := pair_eq_pair_iff.mp he
  obtain ⟨ha, hb⟩ := pair_eq_pair_iff.mp hab
  apply bv_biimp_iff.mpr
  intro Γ hΓ
  constructor
  · intro hmem
    have hh := mem_congr (hΓ.trans hc) bv_refl hmem
    rw [hH.2.1] at hh
    exact le_inf (mem_congr (bv_symm (hΓ.trans ha)) bv_refl (hh.trans inf_le_left))
      (mem_congr (bv_symm (hΓ.trans hb)) bv_refl (hh.trans inf_le_right))
  · intro hmem
    have hh := le_inf (mem_congr (hΓ.trans ha) bv_refl (hmem.trans inf_le_left))
      (mem_congr (hΓ.trans hb) bv_refl (hmem.trans inf_le_right))
    rw [← hH.2.1] at hh
    exact mem_congr (bv_symm (hΓ.trans hc)) bv_refl hh

private theorem compl_mem_congr (x y H : bSet β) {Γ : β}
    (hxy : Γ ≤ x =ᴮ y) (hx : Γ ≤ (x ∈ᴮ H)ᶜ) : Γ ≤ (y ∈ᴮ H)ᶜ :=
  (le_inf hxy hx).trans ((B_ext_neg (h := B_ext_mem_left)) x y)

theorem complValue_of_isGenericPresentation (H : bSet β) (hH : IsGenericPresentation H) :
    (⊤ : β) ≤ complValue H (check (complTable β)) := by
  apply le_iInf
  intro a
  apply le_iInf
  intro b
  rw [← deduction, top_inf_eq, check_unfold, mem_unfold]
  apply iSup_le
  intro i
  change β at i
  change (⊤ : β) ⊓ (pair a b =ᴮ check ((complTable β).Func i)) ≤ _
  rw [top_inf_eq]
  have he : (pair a b =ᴮ check ((complTable β).Func i)) ≤
      pair a b =ᴮ pair (check (coefficientCode i)) (check (coefficientCode iᶜ)) :=
    bv_trans le_rfl check_pset_pair
  obtain ⟨ha, hb⟩ := pair_eq_pair_iff.mp he
  apply bv_biimp_iff.mpr
  intro Γ hΓ
  constructor
  · intro hmem
    have hh := mem_congr (hΓ.trans hb) bv_refl hmem
    rw [hH.2.2.1] at hh
    exact compl_mem_congr _ _ H (bv_symm (hΓ.trans ha)) hh
  · intro hmem
    have hh := compl_mem_congr _ _ H (hΓ.trans ha) hmem
    rw [← hH.2.2.1] at hh
    exact mem_congr (bv_symm (hΓ.trans hb)) bv_refl hh

theorem coverValue_of_isGenericPresentation (H : bSet β) (hH : IsGenericPresentation H) :
    (⊤ : β) ≤ coverValue H (check (coverTable β)) := by
  apply le_iInf
  intro d
  rw [← deduction, top_inf_eq, check_unfold, mem_unfold]
  apply iSup_le
  intro D
  change (⊤ : β) ⊓ (d =ᴮ check (coverCode D.val)) ≤ _
  rw [top_inf_eq]
  calc
    (d =ᴮ check (coverCode D.val)) =
        (d =ᴮ check (coverCode D.val)) ⊓
          ⨆ b : D.val, check (coefficientCode b.val) ∈ᴮ H := by
      rw [hH.2.2.2 D.val D.property, inf_top_eq]
    _ ≤ _ := by
      rw [inf_iSup_eq]
      apply iSup_le
      intro b
      apply le_iSup_of_le (check (coefficientCode b.val))
      apply le_inf _ inf_le_right
      exact mem_congr bv_refl (bv_symm inf_le_left)
        (check_mem (PSet.func_mem (coverCode D.val) b))

theorem value_of_isGenericPresentation (H : bSet β) (hH : IsGenericPresentation H) :
    (⊤ : β) ≤ value H (check (coefficientCarrier β))
      (check (meetTable β)) (check (complTable β)) (check (coverTable β)) :=
  le_inf hH.1 (le_inf (meetValue_of_isGenericPresentation H hH)
    (le_inf (complValue_of_isGenericPresentation H hH) (coverValue_of_isGenericPresentation H hH)))

theorem value_iff_isGenericPresentation (H : bSet β) :
    ((⊤ : β) ≤ value H (check (coefficientCarrier β))
      (check (meetTable β)) (check (complTable β)) (check (coverTable β))) ↔
      IsGenericPresentation H :=
  ⟨isGenericPresentation_of_value H, value_of_isGenericPresentation H⟩

theorem genericFilterName_value :
    (⊤ : β) ≤ value genericFilterName (check (coefficientCarrier β))
      (check (meetTable β)) (check (complTable β)) (check (coverTable β)) :=
  value_of_isGenericPresentation genericFilterName genericFilterName_isGenericPresentation

theorem value_ext (B M C D : bSet β) : B_ext (fun H => value H B M C D) := by
  have hb : ∀ φ ψ : bSet β → β, B_ext φ → B_ext ψ →
      B_ext (fun H => _root_.biimp (φ H) (ψ H)) := fun _ _ hφ hψ =>
    B_ext_inf (B_ext_imp (h₁ := hφ) (h₂ := hψ)) (B_ext_imp (h₁ := hψ) (h₂ := hφ))
  have hm : B_ext (fun H => meetValue H M) :=
    B_ext_iInf (h := fun _ => B_ext_iInf (h := fun _ => B_ext_iInf (h := fun _ =>
      B_ext_imp (h₁ := B_ext_const)
        (h₂ := hb _ _ B_ext_mem_right (B_ext_inf B_ext_mem_right B_ext_mem_right)))))
  have hc : B_ext (fun H => complValue H C) :=
    B_ext_iInf (h := fun _ => B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const)
      (h₂ := hb _ _ B_ext_mem_right (B_ext_neg (h := B_ext_mem_right)))))
  have hd : B_ext (fun H => coverValue H D) :=
    B_ext_iInf (h := fun _ => B_ext_imp (h₁ := B_ext_const)
      (h₂ := B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_mem_right)))
  exact B_ext_inf B_ext_subset_left (B_ext_inf hm (B_ext_inf hc hd))

open Fol Erdos501.FOL Scotts.FOL.GenericPresentation

/-- The canonical generic filter satisfies the actual translated first-order
formula with the displayed fixed ground parameters. -/
theorem genericFilterName_formula :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (check (coverTable β)) (.cons (check (complTable β))
        (.cons (check (meetTable β)) (.cons (check (coefficientCarrier β))
          (.cons genericFilterName .nil)))))
      (tr genericPresentationFormula) .nil := by
  rw [formula_realize]
  exact genericFilterName_value

end Scotts.Forcing.GenericPresentationFormula
end Mod_Scotts_Forcing_GenericPresentationTruth

section Mod_Scotts_Forcing_SameExtensionCertificates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The same-extension argument accepts actual internal evaluation certificates
and the actual ground predicate. No representative of a raw-name equivalence
class, or asserted correctness of a chosen evaluation certificate, is assumed. -/

namespace Scotts.Forcing.EvaluationCertificates

open bSet
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem evaluates_ext_code (H x : bSet β) : B_ext (fun c => evaluatesValue H c x) :=
  B_ext_iSup (h := fun _ => B_ext_iSup (h := fun _ =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)))

/-- Existential ground code quantification in the Boolean universe is exactly
the join over actual ground set codes of the corresponding reconstruction. -/
theorem ground_evaluation_eq_reconstruction (H : bSet β)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) :
    (⨆ c : bSet β, GroundPredicate.value c ⊓ evaluatesValue H c genericFilterName) =
      ⨆ c : PSet, evalCode H c =ᴮ genericFilterName := by
  rw [GroundPredicate.exists_value _ (evaluates_ext_code H genericFilterName)]
  apply iSup_congr
  intro c
  rw [evaluates_check_value H genericFilterName c hH, bv_eq_symm]

/-- Actual internal certificates for reconstructing the original generic suffice
for descent of every arbitrary-rank automorphism-invariant name. -/
theorem invariant_evaluation_eq_of_internal_reconstruction
    (x : bSet β) (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (hH : IsGenericPresentation H) (p : β)
    (hc : p ≤ ⨆ c : bSet β,
      GroundPredicate.value c ⊓ evaluatesValue H c genericFilterName) :
    p ≤ evalCode H (nameCode x) =ᴮ x := by
  rw [ground_evaluation_eq_reconstruction H hH.1] at hc
  exact invariant_evaluation_eq_of_generic_generation x hx H hH p hc

/-- If `H` generates the entire Boolean universe from ground evaluation codes,
the value of an invariant name is independent of this generic presentation. -/
theorem invariant_evaluation_eq_of_internal_generation
    (x : bSet β) (hx : ∀ σ : β ≃o β, (⊤ : β) ≤ mapName σ x =ᴮ x)
    (H : bSet β) (hH : IsGenericPresentation H) (p : β)
    (hc : p ≤ ⨅ z : bSet β, ⨆ c : bSet β,
      GroundPredicate.value c ⊓ evaluatesValue H c z) :
    p ≤ evalCode H (nameCode x) =ᴮ x :=
  invariant_evaluation_eq_of_internal_reconstruction x hx H hH p
    (hc.trans (iInf_le _ genericFilterName))

end Scotts.Forcing.EvaluationCertificates
end Mod_Scotts_Forcing_SameExtensionCertificates

section Mod_Scotts_Forcing_GroundReflection
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual reflection for set theory with the original ground predicate

For every initial rank there is a larger constructed rank preserving all actual
expanded-language formulas, under the Boolean condition that their parameters
belong to the rank. The conclusion uses the literal syntactic relativization.
This is an external theorem in Lean's metatheory, not an internal truth predicate.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem reflectionOrdinal_forall (α : Ordinal) {n}
    (φ : bounded_formula language (n + 1)) (v : DVec (bSet β) n) {Γ : β}
    (hm : ∀ i : Fin n, Γ ≤ v.nth i.val i.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α)) :
    Γ ⊓ (⨅ x : bSet β, imp
      (x ∈ᴮ RankHierarchy.stage (reflectionOrdinal (β := β) α))
      (realize φ (.cons x v))) ≤ ⨅ x : bSet β, realize φ (.cons x v) := by
  have hn : Γ ⊓ (⨅ x : bSet β, realize φ (.cons x v))ᶜ ≤
      (⨅ x : bSet β, imp
        (x ∈ᴮ RankHierarchy.stage (reflectionOrdinal (β := β) α))
        (realize φ (.cons x v)))ᶜ := by
    have hc := (inf_le_inf_right _ (le_iInf hm)).trans
      (reflectionOrdinal_exists α (bd_not φ) v)
    simpa only [bd_not, realize, boolean_realize_bounded_formula, imp_bot,
      compl_iInf, imp, compl_sup, compl_compl, sup_bot_eq] using hc
  rw [_root_.deduction] at hn ⊢
  simpa only [imp, compl_compl, sup_comm] using hn

theorem reflectionOrdinal_formula (α : Ordinal) :
    ∀ {n l} (φ : bounded_preformula language n l) (v : DVec (bSet β) n)
      (xs : DVec (bSet β) l) {Γ : β},
      (∀ i : Fin n, Γ ≤ v.nth i.val i.isLt ∈ᴮ
        RankHierarchy.stage (reflectionOrdinal (β := β) α)) →
      Γ ≤ (boolean_realize_bounded_formula (S := model β) v φ xs ⇔
        relativeValue (RankHierarchy.stage (reflectionOrdinal (β := β) α)) v φ xs)
  | _, _, .bd_falsum, _, _, Γ, _ => by simp [relativeValue, boolean_realize_bounded_formula]
  | _, _, .bd_equal t s, _, _, Γ, _ => by
      simp only [relativeValue, boolean_realize_bounded_formula, model, _root_.biimp,
        ba_imp_self, inf_top_eq]
      exact le_top
  | _, _, .bd_rel r, _, _, Γ, _ => by
      simp only [relativeValue, boolean_realize_bounded_formula, model, _root_.biimp,
        ba_imp_self, inf_top_eq]
      exact le_top
  | _, _, .bd_apprel φ t, v, xs, Γ, hm =>
      reflectionOrdinal_formula α φ v
        (.cons (boolean_realize_bounded_term (S := model β) v t .nil) xs) hm
  | _, _, .bd_imp φ ψ, v, xs, Γ, hm => by
      have hφ := reflectionOrdinal_formula α φ v xs hm
      have hψ := reflectionOrdinal_formula α ψ v xs hm
      apply bv_biimp_iff.mpr
      intro Δ hΔ
      constructor
      · intro h
        apply bv_imp_iff.mpr
        intro Θ hΘ ha
        exact (bv_biimp_iff.mp hψ (hΘ.trans hΔ)).mp
          (bv_imp_iff.mp h hΘ ((bv_biimp_iff.mp hφ (hΘ.trans hΔ)).mpr ha))
      · intro h
        apply bv_imp_iff.mpr
        intro Θ hΘ ha
        exact (bv_biimp_iff.mp hψ (hΘ.trans hΔ)).mpr
          (bv_imp_iff.mp h hΘ ((bv_biimp_iff.mp hφ (hΘ.trans hΔ)).mp ha))
  | _, _, .bd_all φ, v, xs, Γ, hm => by
      cases xs
      apply bv_biimp_iff.mpr
      intro Δ hΔ
      constructor
      · intro h
        apply le_iInf
        intro x
        apply bv_imp_iff.mpr
        intro Θ hΘ hx
        have hi := reflectionOrdinal_formula α φ (.cons x v) .nil
          (Γ := Θ) (fun i => Fin.cases hx (fun j => (hΘ.trans hΔ).trans (hm j)) i)
        exact (bv_biimp_iff.mp hi le_rfl).mp
          (hΘ.trans (h.trans (iInf_le _ x)))
      · intro h
        have hb : Δ ≤ ⨅ x : bSet β, imp
            (x ∈ᴮ RankHierarchy.stage (reflectionOrdinal (β := β) α))
            (realize φ (.cons x v)) := by
          apply le_iInf
          intro x
          apply bv_imp_iff.mpr
          intro Θ hΘ hx
          have hi := reflectionOrdinal_formula α φ (.cons x v) .nil
            (Γ := Θ) (fun i => Fin.cases hx (fun j => (hΘ.trans hΔ).trans (hm j)) i)
          exact (bv_biimp_iff.mp hi le_rfl).mpr
            (bv_imp_iff.mp (h.trans (iInf_le _ x)) hΘ hx)
        exact (le_inf le_rfl hb).trans
          (reflectionOrdinal_forall α φ v (fun i => hΔ.trans (hm i)))

/-- The reflected statement uses the genuine relativized first-order formula. -/
theorem reflectionOrdinal_relativize (α : Ordinal) {n}
    (φ : bounded_formula language n) (v : DVec (bSet β) n) :
    (⨅ i : Fin n, v.nth i.val i.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α)) ≤
      (realize φ v ⇔ realize (relativize φ)
        (DVec.concat v (RankHierarchy.stage (reflectionOrdinal (β := β) α)))) := by
  simp only [realize]
  erw [relativize_realize]
  exact reflectionOrdinal_formula α φ v .nil (fun i => iInf_le _ i)

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundReflection


