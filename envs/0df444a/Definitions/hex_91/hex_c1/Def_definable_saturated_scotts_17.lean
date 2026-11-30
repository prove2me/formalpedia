-- Prove2me | Definitions.hex_91.hex_c1.Def_definable_saturated_scotts_17
-- name    : definable_saturated_scotts_17
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:29:24.611889+00:00
-- url     : https://prove2.me/theorems/91c167fd-69fc-5dfe-8231-e04bf689c866
-- title:
--   Definable saturated arithmetic: forcing and category library (part 17)
-- statement:
--   Part 17 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Arithmetic.TypeRows, Scotts.FOL.SetCardinality, Scotts.Forcing.NativeFunctionElimination, Scotts.Forcing.SatisfactionConstruction, Scotts.Forcing.UniformOrdinalDefinitions, Scotts.Cohen.RelativeCoordinateLimits, Scotts.Cohen.GenericRequirements, Scotts.Cohen.PartialAutoCompletion, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_a5.hex_26.Def_definable_saturated_scotts_16
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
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

section Mod_Scotts_Arithmetic_TypeRows
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Finite set-coded rows for partial one-types, with explicit equivalence to
actual Mathlib formulas whose parameters are named elements of the model. -/

open FirstOrder FirstOrder.Language Scotts.ModelTheory

namespace Scotts.Arithmetic.TypeRows

open SetCodes SyntaxTrees Scotts.SetTheory.SatisfactionCodes

universe u

noncomputable section

/-- A formula tree, a finite parameter context, and the values of those
parameters. The new element occupies the final context coordinate. -/
structure Row (c : Code.{u}) where
  tree : FormulaTree
  arity : ℕ
  parameters : Fin arity → c.domain

def Row.Realize {c : Code.{u}} (r : Row c) (x : c.domain) : Prop :=
  r.tree.Realize c (Fin.snoc r.parameters x)

def Row.code {c : Code.{u}} (r : Row c) : ZFSet.{u} :=
  ZFSet.pair r.tree.code (ZFSet.pair (natSet r.arity)
    (assignmentGraph fun i => (r.parameters i).val))

theorem Row.code_injective {c : Code.{u}} : Function.Injective (Row.code : Row c → ZFSet.{u}) := by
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

attribute [local instance] Code.decodedStructure

/-- The genuine one-variable Mathlib formula described by a row. -/
def Row.toFormula {c : Code.{u}} (r : Row c) : language.Formula (c.domain ⊕ Unit) :=
  (Scotts.FOL.Composition.freeFormula (r.tree.toFormula (r.arity + 1))).relabel
    (Fin.snoc (fun i => Sum.inl (r.parameters i)) (Sum.inr ()))

theorem Row.toFormula_realize_iff {c : Code.{u}} (r : Row c) (x : c.domain) :
    RealizesWithParameters x r.toFormula ↔ r.Realize x := by
  rw [RealizesWithParameters, Row.toFormula, Formula.realize_relabel]
  have hv : (Sum.elim id (fun _ : Unit => x)) ∘
      Fin.snoc (fun i => Sum.inl (r.parameters i)) (Sum.inr ()) = Fin.snoc r.parameters x := by
    rw [Fin.comp_snoc]
    rfl
  rw [hv, Scotts.FOL.Composition.freeFormula_realize]
  exact r.tree.toFormula_realize_iff _

/-- Every actual parameter formula has a row with precisely the same
realization relation. Only its finitely many occurring parameters are used. -/
theorem exists_row_of_formula {c : Code.{u}} (φ : language.Formula (c.domain ⊕ Unit)) :
    ∃ r : Row c, ∀ x : c.domain, r.Realize x ↔ RealizesWithParameters x φ := by
  classical
  let A := φ.freeVarFinset.toLeft
  let k := Fintype.card A
  let e : A ≃ Fin k := Fintype.equivFin A
  let v : Fin k → c.domain := fun i => (e.symm i).val
  let label : φ.freeVarFinset → Fin (k + 1) := fun a => match ha : a.val with
    | .inl m => (e ⟨m, Finset.mem_toLeft.mpr (ha ▸ a.property)⟩).castSucc
    | .inr _ => Fin.last k
  let ψ : language.Formula (Fin (k + 1)) := φ.restrictFreeVar label
  let r : Row c := ⟨SyntaxTrees.ofFormula (BoundedFormula.relabel Sum.inr ψ), k, v⟩
  refine ⟨r, fun x => ?_⟩
  have hψ : ψ.Realize (Fin.snoc v x) ↔ RealizesWithParameters x φ := by
    apply BoundedFormula.realize_restrictFreeVar _
    intro a
    rcases a with ⟨a, ha⟩
    cases a with
    | inl m =>
      simp [label, v, Fin.snoc_castSucc]
    | inr a =>
      simp [label]
  exact (formula_tree_realize_iff ψ (Fin.snoc v x)).trans hψ

/-- Countable saturation expressed with concrete sequences of finitely coded
parameter rows. The next theorem proves this agrees with the actual model-
theoretic definition, rather than using it as a replacement assumption. -/
def RowsSaturated (c : Code.{u}) : Prop :=
  ∀ r : ℕ → Row c,
    (∀ s : Finset ℕ, ∃ x : c.domain, ∀ i ∈ s, (r i).Realize x) →
    ∃ x : c.domain, ∀ i, (r i).Realize x

theorem rowsSaturated_iff (c : Code.{u}) :
    RowsSaturated c ↔ CountablySaturated language c.domain := by
  classical
  constructor
  · intro hr p hp hfin
    by_cases hne : p.Nonempty
    · obtain ⟨φ, rfl⟩ := hp.exists_eq_range hne
      choose r hrow using fun i => exists_row_of_formula (φ i)
      have hf : ∀ s : Finset ℕ, ∃ x : c.domain, ∀ i ∈ s, (r i).Realize x := by
        intro s
        obtain ⟨x, hx⟩ := hfin (s.image φ) (by
          intro χ hχ
          obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hχ
          exact ⟨i, rfl⟩)
        exact ⟨x, fun i hi => (hrow i x).mpr
          (hx (φ i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩))⟩
      obtain ⟨x, hx⟩ := hr r hf
      refine ⟨x, ?_⟩
      rintro ψ ⟨i, rfl⟩
      exact (hrow i x).mp (hx i)
    · exact ⟨c.zeroElement, fun φ hφ => (hne ⟨φ, hφ⟩).elim⟩
  · intro hc r hf
    have hfin : ∀ s : Finset ℕ, ∃ x : c.domain,
        ∀ i ∈ s, RealizesWithParameters x (r i).toFormula := by
      intro s
      obtain ⟨x, hx⟩ := hf s
      exact ⟨x, fun i hi => ((r i).toFormula_realize_iff x).mpr (hx i hi)⟩
    obtain ⟨x, hx⟩ := hc.realize_sequence (fun i => (r i).toFormula) hfin
    exact ⟨x, fun i => ((r i).toFormula_realize_iff x).mp (hx i)⟩

/-- Finite satisfiability can be tested on the initial segments of a sequence. -/
def PrefixRowsSaturated (c : Code.{u}) : Prop :=
  ∀ r : ℕ → Row c,
    (∀ k : ℕ, ∃ x : c.domain, ∀ i < k, (r i).Realize x) →
    ∃ x : c.domain, ∀ i, (r i).Realize x

theorem prefixRowsSaturated_iff (c : Code.{u}) :
    PrefixRowsSaturated c ↔ CountablySaturated language c.domain := by
  rw [← rowsSaturated_iff]
  constructor
  · intro h r hf
    apply h r
    intro k
    obtain ⟨x, hx⟩ := hf (Finset.range k)
    exact ⟨x, fun i hi => hx i (Finset.mem_range.mpr hi)⟩
  · intro h r hf
    apply h r
    intro s
    obtain ⟨x, hx⟩ := hf (s.sup id + 1)
    exact ⟨x, fun i hi => hx i (Nat.lt_succ_of_le (Finset.le_sup (f := id) hi))⟩

end

end Scotts.Arithmetic.TypeRows
end Mod_Scotts_Arithmetic_TypeRows

section Mod_Scotts_FOL_SetCardinality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual set-graph predicates for injections, bijections, and countability. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.FOL.SetCardinality

open Scotts.Arithmetic.ElementaryMaps Scotts.SetTheory.AssignmentGraphs
open Scotts.Arithmetic.NaturalNumbers

def GraphInjective (A g : ZFSet.{0}) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ∀ z, ZFSet.pair x z ∈ g → ZFSet.pair y z ∈ g → x = y

def GraphOnto (A B g : ZFSet.{0}) : Prop :=
  ∀ y ∈ B, ∃ x ∈ A, ZFSet.pair x y ∈ g

def InjectionGraph (A B g : ZFSet.{0}) : Prop :=
  TotalFunctionGraph A B g ∧ GraphInjective A g

def BijectionGraph (A B g : ZFSet.{0}) : Prop :=
  InjectionGraph A B g ∧ GraphOnto A B g

theorem graphInjective_iff {A B : ZFSet.{0}} (f : A → B) :
    GraphInjective A (functionGraph f) ↔ Function.Injective f := by
  constructor
  · intro h x y hxy
    apply Subtype.ext
    exact h x.val x.property y.val y.property (f x).val
      ((pair_mem_functionGraph_iff f x _).mpr rfl)
      ((pair_mem_functionGraph_iff f y _).mpr (congrArg Subtype.val hxy))
  · intro h x hx y hy z hxz hyz
    have hx' := (pair_mem_functionGraph_iff f ⟨x, hx⟩ z).mp hxz
    have hy' := (pair_mem_functionGraph_iff f ⟨y, hy⟩ z).mp hyz
    exact congrArg Subtype.val (h (Subtype.ext (hx'.symm.trans hy')))

theorem graphOnto_iff {A B : ZFSet.{0}} (f : A → B) :
    GraphOnto A B (functionGraph f) ↔ Function.Surjective f := by
  constructor
  · intro h y
    obtain ⟨x, hx, hxy⟩ := h y.val y.property
    exact ⟨⟨x, hx⟩, Subtype.ext ((pair_mem_functionGraph_iff f ⟨x, hx⟩ y.val).mp hxy).symm⟩
  · intro h y hy
    obtain ⟨x, hx⟩ := h ⟨y, hy⟩
    exact ⟨x.val, x.property, (pair_mem_functionGraph_iff f x y).mpr
      (congrArg Subtype.val hx).symm⟩

theorem injectionGraph_iff (A B g : ZFSet.{0}) :
    InjectionGraph A B g ↔ ∃ f : A ↪ B, functionGraph f = g := by
  constructor
  · rintro ⟨ht, hi⟩
    let f := graphFunction ht
    have hg : functionGraph f = g := functionGraph_graphFunction ht
    have hinj : Function.Injective f := (graphInjective_iff f).mp (hg ▸ hi)
    exact ⟨⟨f, hinj⟩, hg⟩
  · rintro ⟨f, rfl⟩
    exact ⟨functionGraph_total f, (graphInjective_iff f).mpr f.injective⟩

theorem bijectionGraph_iff (A B g : ZFSet.{0}) :
    BijectionGraph A B g ↔ ∃ f : A ≃ B, functionGraph f = g := by
  constructor
  · rintro ⟨hinj, honto⟩
    obtain ⟨f, rfl⟩ := (injectionGraph_iff A B g).mp hinj
    exact ⟨Equiv.ofBijective f ⟨f.injective, (graphOnto_iff f).mp honto⟩, rfl⟩
  · rintro ⟨f, rfl⟩
    exact ⟨⟨functionGraph_total f, (graphInjective_iff f).mpr f.injective⟩,
      (graphOnto_iff f).mpr f.surjective⟩

theorem exists_injection_omega_iff (A : ZFSet.{0}) :
    (∃ g, InjectionGraph A ZFSet.omega g) ↔ Countable A := by
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨f, _⟩ := (injectionGraph_iff A ZFSet.omega g).mp hg
    exact (countable_iff_nonempty_embedding).mpr
      ⟨f.trans equiv.symm.toEmbedding⟩
  · intro h
    obtain ⟨f⟩ := countable_iff_nonempty_embedding.mp h
    let e := f.trans equiv.toEmbedding
    exact ⟨functionGraph e, (injectionGraph_iff A ZFSet.omega _).mpr ⟨e, rfl⟩⟩

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl
@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl

theorem countableFormula_realize_iff (A : ZFSet.{0}) :
    countableFormula.Realize default ![A] ↔ Countable A := by
  rw [← exists_injection_omega_iff]
  simp [countableFormula, injectionF, injectiveF, Satisfaction.assignmentF,
    isFunF, appF, andF, allIn, exIn, allF, exF, impF, memF, eqF,
    varT, omT, pairT, BoundedFormula.Realize, BoundedFormula.realize_inf,
    Relations.boundedFormula₂, Relations.boundedFormula, Term.bdEqual, Term.realize,
    InjectionGraph, GraphInjective, TotalFunctionGraph]

theorem sameCardinalityFormula_realize_iff (A B : ZFSet.{0}) :
    sameCardinalityFormula.Realize default ![A, B] ↔ Nonempty (A ≃ B) := by
  have hgraph : (∃ g, BijectionGraph A B g) ↔ Nonempty (A ≃ B) := by
    simp only [bijectionGraph_iff]
    constructor
    · rintro ⟨g, f, _⟩; exact ⟨f⟩
    · rintro ⟨f⟩; exact ⟨functionGraph f, f, rfl⟩
  rw [← hgraph]
  simp [sameCardinalityFormula, bijectionF, injectionF, injectiveF, ontoF,
    Satisfaction.assignmentF, isFunF, appF, andF, allIn, exIn, allF, exF, impF, memF, eqF,
    varT, pairT, BoundedFormula.Realize, BoundedFormula.realize_inf,
    Relations.boundedFormula₂, Relations.boundedFormula, Term.bdEqual, Term.realize,
    InjectionGraph, BijectionGraph, GraphInjective, GraphOnto, TotalFunctionGraph]

theorem countable_toZFSet_iff (α : Ordinal.{0}) :
    Countable α.toZFSet ↔ α < Ordinal.omega 1 := by
  rw [← Cardinal.mk_le_aleph0_iff, ZFSet.cardinalMk_coe_sort,
    Ordinal.card_toZFSet, Cardinal.lift_le_aleph0,
    ← Cardinal.lt_aleph_one_iff, ← Cardinal.lt_omega_iff_card_lt]

theorem firstUncountable_iff (A : ZFSet.{0}) :
    (A.IsOrdinal ∧ ¬ Countable A ∧ ∀ x ∈ A, Countable x) ↔
      A = (Ordinal.omega 1).toZFSet := by
  constructor
  · rintro ⟨hord, hunc, hpred⟩
    obtain ⟨α, rfl⟩ := ZFSet.isOrdinal_iff_mem_range_toZFSet.mp hord
    have hlo : Ordinal.omega 1 ≤ α :=
      le_of_not_gt ((countable_toZFSet_iff α).not.mp hunc)
    have hhi : α ≤ Ordinal.omega 1 := by
      apply le_of_not_gt
      intro h
      have hc := hpred _ (Ordinal.toZFSet_mem_toZFSet_iff.mpr h)
      exact (lt_irrefl (Ordinal.omega 1)) ((countable_toZFSet_iff _).mp hc)
    exact congrArg Ordinal.toZFSet (le_antisymm hhi hlo)
  · rintro rfl
    refine ⟨ZFSet.isOrdinal_toZFSet _, ?_, ?_⟩
    · rw [countable_toZFSet_iff]
      exact lt_irrefl _
    · intro x hx
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hx
      exact (countable_toZFSet_iff α).mpr hα

private theorem countableF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (t : Tm) (v : Fin n → ZFSet.{0}) :
    (countableF t n).Realize e v ↔ Countable ↥((t n).realize (Sum.elim e v) : ZFSet.{0}) := by
  rw [countableF, Composition.predicateF_realize_env]
  have ht : (fun i : Fin 1 => (![t] i n).realize (Sum.elim e v)) =
      ![(t n).realize (Sum.elim e v)] := by funext i; fin_cases i; rfl
  rw [ht, show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  exact countableFormula_realize_iff _

private theorem ordinalF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (t : Tm) (v : Fin n → ZFSet.{0}) :
    (ordinalF t n).Realize e v ↔ ((t n).realize (Sum.elim e v)).IsOrdinal := by
  rw [ordinalF, Composition.predicateF_realize_env]
  have ht : (fun i : Fin 1 => (![t] i n).realize (Sum.elim e v)) =
      ![(t n).realize (Sum.elim e v)] := by funext i; fin_cases i; rfl
  rw [ht, show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  exact OrdinalDefinitions.ordinalFormula_realize_iff _

private theorem sameCardinalityF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (s t : Tm) (v : Fin n → ZFSet.{0}) :
    (sameCardinalityF s t n).Realize e v ↔
      Nonempty (↥((s n).realize (Sum.elim e v) : ZFSet.{0}) ≃
        ↥((t n).realize (Sum.elim e v) : ZFSet.{0})) := by
  rw [sameCardinalityF, Composition.predicateF_realize_env]
  have ht : (fun i : Fin 2 => (![s, t] i n).realize (Sum.elim e v)) =
      ![(s n).realize (Sum.elim e v), (t n).realize (Sum.elim e v)] := by
    funext i; fin_cases i <;> rfl
  rw [ht, show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  exact sameCardinalityFormula_realize_iff _ _

theorem omegaOneFormula_realize_iff (A : ZFSet.{0}) :
    omegaOneFormula.Realize default ![A] ↔ A = (Ordinal.omega 1).toZFSet := by
  rw [← firstUncountable_iff]
  simp only [omegaOneFormula, andF, notF, allIn, allF, impF,
    BoundedFormula.realize_inf, BoundedFormula.realize_not, BoundedFormula.realize_all,
    BoundedFormula.realize_imp, countableF_realize, ordinalF_realize]
  simp [memF, varT, Relations.boundedFormula₂, Relations.boundedFormula,
    BoundedFormula.Realize]

private theorem omegaOneF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (t : Tm) (v : Fin n → ZFSet.{0}) :
    (omegaOneF t n).Realize e v ↔
      ((t n).realize (Sum.elim e v)) = (Ordinal.omega 1).toZFSet := by
  rw [omegaOneF, Composition.predicateF_realize_env]
  have ht : (fun i : Fin 1 => (![t] i n).realize (Sum.elim e v)) =
      ![(t n).realize (Sum.elim e v)] := by funext i; fin_cases i; rfl
  rw [ht, show e = (default : Empty → ZFSet.{0}) from Subsingleton.elim _ _]
  exact omegaOneFormula_realize_iff _

theorem cardinal_omegaOne : Cardinal.mk (Ordinal.omega 1).toZFSet = Cardinal.aleph 1 := by
  simp [ZFSet.cardinalMk_coe_sort, Ordinal.card_toZFSet, Ordinal.card_omega]

theorem sizeAlephOneFormula_realize_iff (A : ZFSet.{0}) :
    sizeAlephOneFormula.Realize default ![A] ↔ Cardinal.mk A = Cardinal.aleph 1 := by
  simp only [sizeAlephOneFormula, exF, andF, BoundedFormula.realize_ex,
    BoundedFormula.realize_inf, omegaOneF_realize, sameCardinalityF_realize]
  simp [varT]
  rw [← Cardinal.eq, cardinal_omegaOne]

end Scotts.FOL.SetCardinality
end Mod_Scotts_FOL_SetCardinality

section Mod_Scotts_Forcing_NativeFunctionElimination
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Eliminate native set-function symbols by genuine existential graph formulas.
All semantic equivalences here are proved for Boolean-valued truth. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.NativeFunctionElimination

open PureBooleanSyntax PureFunctionGraphs

def functionGraph {m : ℕ} : {l : ℕ} → L_ZFC.functions l →
    DVec (Fin m) l → Fin m → Formula m
  | _, .emptyset, .nil, y => emptyF y
  | _, .ω, .nil, y => omegaF y
  | _, .pr, .cons x (.cons z .nil), y => pairF x z y
  | _, .P, .cons x .nil, y => powersetF x y
  | _, .Union, .cons x .nil, y => unionF x y

def termGraph : ∀ {n l}, bounded_preterm L_ZFC n l → ∀ {m},
    (Fin n → Fin m) → DVec (Fin m) l → Fin m → Formula m
  | _, _, .bd_var i, _, ρ, _, y => .equal y (ρ i)
  | _, _, .bd_func f, _, _, xs, y => functionGraph f xs y
  | _, _, .bd_app t s, _, ρ, xs, y =>
      ((termGraph s (Fin.succ ∘ ρ) .nil 0).conj
        (termGraph t (Fin.succ ∘ ρ) (.cons 0 (xs.map Fin.succ)) y.succ)).ex

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem functionGraph_value {n l} (f : L_ZFC.functions l) (xs : DVec (Fin n) l)
    (y : Fin n) (v : Fin n → bSet β) :
    (functionGraph f xs y).value v = v y =ᴮ bSet_model_fun_map f (xs.map v) := by
  cases f <;> cases xs
  case pr.cons x xs => cases xs with | cons z xs => cases xs; simp [functionGraph, bSet_model_fun_map]
  case P.cons x xs => cases xs; simp [functionGraph, bSet_model_fun_map]
  case Union.cons x xs => cases xs; simp [functionGraph, bSet_model_fun_map]
  all_goals simp [functionGraph, bSet_model_fun_map] <;> rfl

theorem term_args_congr {n l} (w : DVec (bSet β) n) (t : bounded_preterm L_ZFC n l)
    (xs ys : DVec (bSet β) l) :
    (DVec.map2 (fun x y => x =ᴮ y) xs ys).fInf ≤
      boolean_realize_bounded_term (S := V β) w t xs =ᴮ
        boolean_realize_bounded_term (S := V β) w t ys := by
  erw [boolean_realize_bounded_term_eq' (S := V β) (∅ : bSet β),
    boolean_realize_bounded_term_eq' (S := V β) (∅ : bSet β)]
  let e : ℕ → bSet β := fun k => if h : k < n then w.nth k h else ∅
  have h := boolean_realize_term_congr_gen (S := V β) e e t.fst xs ys
  simpa only [V, bv_eq_refl, iInf_const, top_inf_eq] using h

theorem formula_args_congr {n l} (w : DVec (bSet β) n)
    (p : bounded_preformula L_ZFC n l) (xs ys : DVec (bSet β) l) :
    (DVec.map2 (fun x y => x =ᴮ y) xs ys).fInf ⊓
      boolean_realize_bounded_formula (S := V β) w p xs ≤
        boolean_realize_bounded_formula (S := V β) w p ys := by
  erw [boolean_realize_bounded_formula_eq' (S := V β) (∅ : bSet β),
    boolean_realize_bounded_formula_eq' (S := V β) (∅ : bSet β)]
  let e : ℕ → bSet β := fun k => if h : k < n then w.nth k h else ∅
  have h := boolean_realize_formula_congr_gen (S := V β) e e p.fst xs ys
  simpa only [V, bv_eq_refl, iInf_const, top_inf_eq] using h

theorem term_head_congr {n l} (w : DVec (bSet β) n)
    (t : bounded_preterm L_ZFC n (l + 1)) (xs : DVec (bSet β) l)
    (a b : bSet β) : a =ᴮ b ≤
      boolean_realize_bounded_term (S := V β) w t (.cons a xs) =ᴮ
        boolean_realize_bounded_term (S := V β) w t (.cons b xs) := by
  have h := term_args_congr w t (.cons a xs) (.cons b xs)
  have hd : (xs.map2 (fun x y => x =ᴮ y) xs).fInf = ⊤ := eq_drefl (S := V β) xs
  simp only [DVec.map2, DVec.fInf_cons, hd, inf_top_eq] at h
  exact h

theorem formula_head_ext {n l} (w : DVec (bSet β) n)
    (p : bounded_preformula L_ZFC n (l + 1)) (xs : DVec (bSet β) l) :
    B_ext (fun a => boolean_realize_bounded_formula (S := V β) w p (.cons a xs)) := by
  intro a b
  have h := formula_args_congr w p (.cons a xs) (.cons b xs)
  have hd : (xs.map2 (fun x y => x =ᴮ y) xs).fInf = ⊤ := eq_drefl (S := V β) xs
  simp only [DVec.map2, DVec.fInf_cons, hd, inf_top_eq] at h
  exact h

theorem termGraph_value : ∀ {n l} (t : bounded_preterm L_ZFC n l) {m}
    (ρ : Fin n → Fin m) (xs : DVec (Fin m) l) (y : Fin m)
    (v : Fin m → bSet β) (w : DVec (bSet β) n),
    (∀ i, v (ρ i) = w.nth i.val i.isLt) →
    (termGraph t ρ xs y).value v = v y =ᴮ
      boolean_realize_bounded_term (S := V β) w t (xs.map v)
  | _, _, .bd_var i, _, ρ, _, y, v, w, h => by
      simp only [termGraph, Formula.value, boolean_realize_bounded_term]
      erw [h i]
      rfl
  | _, _, .bd_func f, _, ρ, xs, y, v, w, _ => by
      simp only [termGraph, boolean_realize_bounded_term]
      erw [functionGraph_value]
      rfl
  | n, _, .bd_app t s, m, ρ, xs, y, v, w, h => by
      simp only [termGraph, value_ex, value_conj]
      have hh (z : bSet β) (i : Fin n) :
          (Fin.cons (α := fun _ : Fin (m + 1) => bSet β) z v) ((Fin.succ ∘ ρ) i) =
          w.nth i.val i.isLt := by simpa only [Function.comp_def, Fin.cons_succ] using h i
      calc
        _ = ⨆ z, (z =ᴮ boolean_realize_bounded_term (S := V β) w s .nil) ⊓
            (v y =ᴮ boolean_realize_bounded_term (S := V β) w t (.cons z (xs.map v))) := by
          apply iSup_congr
          intro z
          erw [termGraph_value s _ _ _ _ w (hh z), termGraph_value t _ _ _ _ w (hh z)]
          simp only [DVec.map, DVec.map_map, Fin.cons_succ, Fin.cons_zero]
          rfl
        _ = _ := by
          apply exists_equal
          intro a b
          exact bv_trans inf_le_right (inf_le_left.trans (term_head_congr w t _ a b))

def formula : ∀ {n l}, bounded_preformula L_ZFC n l → ∀ {m},
    (Fin n → Fin m) → DVec (Fin m) l → Formula m
  | _, _, .bd_falsum, _, _, _ => .falsum
  | _, _, .bd_equal t s, _, ρ, _ =>
      ((termGraph t (Fin.succ ∘ ρ) .nil 0).conj
        (termGraph s (Fin.succ ∘ ρ) .nil 0)).ex
  | _, _, .bd_rel .ε, _, _, .cons x (.cons y .nil) => .mem x y
  | _, _, .bd_apprel p t, _, ρ, xs =>
      ((termGraph t (Fin.succ ∘ ρ) .nil 0).conj
        (formula p (Fin.succ ∘ ρ) (.cons 0 (xs.map Fin.succ)))).ex
  | _, _, .bd_imp p q, _, ρ, _ => .imp (formula p ρ .nil) (formula q ρ .nil)
  | _, _, .bd_all p, _, ρ, _ => .all (formula p (NativeRenaming.lift ρ) .nil)

theorem formula_value : ∀ {n l} (p : bounded_preformula L_ZFC n l) {m}
    (ρ : Fin n → Fin m) (xs : DVec (Fin m) l)
    (v : Fin m → bSet β) (w : DVec (bSet β) n),
    (∀ i, v (ρ i) = w.nth i.val i.isLt) →
    (formula p ρ xs).value v =
      boolean_realize_bounded_formula (S := V β) w p (xs.map v)
  | _, _, .bd_falsum, _, _, _, _, _, _ => rfl
  | n, _, .bd_equal t s, m, ρ, xs, v, w, h => by
      cases xs
      simp only [formula, value_ex, value_conj]
      have hh (z : bSet β) (i : Fin n) :
          (Fin.cons (α := fun _ : Fin (m + 1) => bSet β) z v) ((Fin.succ ∘ ρ) i) =
          w.nth i.val i.isLt := by simpa only [Function.comp_def, Fin.cons_succ] using h i
      calc
        _ = ⨆ z, (z =ᴮ boolean_realize_bounded_term (S := V β) w t .nil) ⊓
            (z =ᴮ boolean_realize_bounded_term (S := V β) w s .nil) := by
          apply iSup_congr
          intro z
          erw [termGraph_value t _ _ _ _ w (hh z), termGraph_value s _ _ _ _ w (hh z)]
          rfl
        _ = _ := exists_equal _ _ B_ext_bv_eq_left
  | _, _, .bd_rel .ε, _, _, .cons x (.cons y .nil), _, _, _ => rfl
  | n, _, .bd_apprel p t, m, ρ, xs, v, w, h => by
      simp only [formula, value_ex, value_conj]
      have hh (z : bSet β) (i : Fin n) :
          (Fin.cons (α := fun _ : Fin (m + 1) => bSet β) z v) ((Fin.succ ∘ ρ) i) =
          w.nth i.val i.isLt := by simpa only [Function.comp_def, Fin.cons_succ] using h i
      calc
        _ = ⨆ z, (z =ᴮ boolean_realize_bounded_term (S := V β) w t .nil) ⊓
            boolean_realize_bounded_formula (S := V β) w p (.cons z (xs.map v)) := by
          apply iSup_congr
          intro z
          erw [termGraph_value t _ _ _ _ w (hh z), formula_value p _ _ _ w (hh z)]
          simp only [DVec.map, DVec.map_map, Fin.cons_succ, Fin.cons_zero]
          rfl
        _ = _ := exists_equal _ _ (formula_head_ext w p _)
  | _, _, .bd_imp p q, _, ρ, xs, v, w, h => by
      cases xs
      simp only [formula, Formula.value, boolean_realize_bounded_formula]
      erw [formula_value p _ _ _ w h, formula_value q _ _ _ w h]
  | _, _, .bd_all p, _, ρ, xs, v, w, h => by
      cases xs
      simp only [formula, Formula.value, boolean_realize_bounded_formula]
      apply iInf_congr
      intro z
      apply formula_value p _ _ _ (.cons z w)
      intro i
      refine Fin.cases rfl (fun j => ?_) i
      exact h j

/-- Every native set-theory formula has an exactly equivalent membership-only
formula in the actual Boolean-valued universe. -/
theorem eliminate {n} (p : bounded_formula L_ZFC n) (w : DVec (bSet β) n) :
    (formula p id .nil).value (fun i => w.nth i.val i.isLt) =
      boolean_realize_bounded_formula (S := V β) w p .nil :=
  formula_value p id .nil _ w (fun _ => rfl)

end Scotts.Forcing.NativeFunctionElimination
end Mod_Scotts_Forcing_NativeFunctionElimination

section Mod_Scotts_Forcing_SatisfactionConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A set-sized candidate for Boolean satisfaction

The candidate is indexed by genuine finite trees and finite tuples of members
of the name tree of the domain. Its weights are the actual recursive Boolean
truth values. Finite member localization prevents any illicit indexing by the
proper class of all Boolean names.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.SatisfactionConstruction

open AssignmentLocalization SyntaxGrounding SatisfactionClauses TreeCertificateTruth
open TupleAssignments FullTreeCertificateTruth FiniteCheck
open Scotts.SetTheory.FormulaTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- A finite tuple of members can be localized to the actual small indexing type of a name. -/
theorem exists_local_member_tuple (A : bSet β) :
    ∀ {n : ℕ} (v : Fin n → bSet β) {Γ : β}, ⊥ < Γ →
      (∀ i, Γ ≤ v i ∈ᴮ A) →
      ∃ (w : Fin n → A.type) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
        ∀ i, (Δ ≤ A.bval (w i)) ∧ (Δ ≤ v i =ᴮ A.func (w i))
  | 0, _, Γ, hΓ, _ => ⟨Fin.elim0, Γ, hΓ, le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, v, Γ, hΓ, hv => by
      have hm := (hv 0).trans_eq (mem_unfold (u := v 0) (v := A))
      obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ hm
      let Θ := Γ ⊓ (A.bval i ⊓ (v 0 =ᴮ A.func i))
      obtain ⟨w, Δ, hΔ, hΔΘ, hw⟩ := exists_local_member_tuple A (v ∘ Fin.succ) hi
        (fun j => inf_le_left.trans (hv j.succ))
      refine ⟨Fin.cons i w, Δ, hΔ, hΔΘ.trans inf_le_left, ?_⟩
      intro j
      refine Fin.cases ?_ (fun k => hw k) j
      exact ⟨hΔΘ.trans (inf_le_right.trans inf_le_left),
        hΔΘ.trans (inf_le_right.trans inf_le_right)⟩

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

private theorem relation_congr (R : bSet β → bSet β → β)
    (hR : ∀ {Γ x x' y y'}, Γ ≤ x =ᴮ x' → Γ ≤ y =ᴮ y' → Γ ≤ R x y → Γ ≤ R x' y')
    {Γ : β} {x x' y y' : bSet β} (hx : Γ ≤ x =ᴮ x') (hy : Γ ≤ y =ᴮ y') :
    Γ ⊓ R x y = Γ ⊓ R x' y' := by
  apply le_antisymm
  · exact le_inf inf_le_left (hR (inf_le_left.trans hx) (inf_le_left.trans hy) inf_le_right)
  · exact le_inf inf_le_left (hR (bv_symm (inf_le_left.trans hx))
      (bv_symm (inf_le_left.trans hy)) inf_le_right)

/-- Recursive Boolean truth respects Boolean equality of finite assignments. -/
theorem treeTruth_congr (A : bSet β) (p : Tree) :
    ∀ {n : ℕ} (v w : Fin n → bSet β) {Γ : β}, (∀ i, Γ ≤ v i =ᴮ w i) →
      Γ ⊓ treeTruth A p v = Γ ⊓ treeTruth A p w := by
  induction p with
  | falsum => intros; rfl
  | equal i j =>
    intro n v w Γ he
    simp only [treeTruth]
    split <;> try rfl
    split <;> try rfl
    exact relation_congr _ (fun hx hy hh => bv_trans (bv_symm hx) (bv_trans hh hy))
      (he _) (he _)
  | mem i j =>
    intro n v w Γ he
    simp only [treeTruth]
    split <;> try rfl
    split <;> try rfl
    exact relation_congr _ (fun hx hy hh => mem_congr hx hy hh) (he _) (he _)
  | imp p q ihp ihq =>
    intro n v w Γ he
    exact restricted_imp_congr (ihp v w he) (ihq v w he)
  | all p ih =>
    intro n v w Γ he
    have hh (x : bSet β) : Γ ⊓ imp (x ∈ᴮ A) (treeTruth A p (Fin.snoc v x)) =
        Γ ⊓ imp (x ∈ᴮ A) (treeTruth A p (Fin.snoc w x)) := by
      apply restricted_imp_congr rfl
      apply ih
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using (bv_refl : Γ ≤ x =ᴮ x)
      · simpa only [Fin.snoc_castSucc] using he j
    simp only [treeTruth, inf_iInf]
    exact iInf_congr hh

/-- The indexing type is a small type, even though truth quantifies over all names. -/
noncomputable def certificate (A : bSet β) : bSet β :=
  .mk (Σ n : ℕ, Tree × (Fin n → A.type))
    (fun t => pair (treeName t.2.1)
      (pair (check (domainP t.1)) (tupleGraph (fun i => A.func (t.2.2 i)))))
    (fun t => (⨅ i : Fin t.1, A.bval (t.2.2 i)) ⊓
      treeTruth A t.2.1 (fun i => A.func (t.2.2 i)))

theorem treeName_reflect {p q : Tree} {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ treeName p =ᴮ treeName q) : p = q := by
  have he : Γ ≤ check (codeP p) =ᴮ check (codeP q) :=
    bv_trans (le_top.trans (bv_symm (treeName_check p)))
      (bv_trans h (le_top.trans (treeName_check q)))
  exact Tree.code_injective ((codeP_mk p).symm.trans
    ((ZFSet.sound (check_eq_reflect hΓ he)).trans (codeP_mk q)))

theorem domainP_reflect {n m : ℕ} {Γ : β} (hΓ : ⊥ < Γ)
    (h : Γ ≤ (check (domainP n) : bSet β) =ᴮ check (domainP m)) : n = m := by
  apply Scotts.SetTheory.SatisfactionCodes.natSet_injective
  exact (domainP_mk n).symm.trans ((ZFSet.sound (check_eq_reflect hΓ h)).trans (domainP_mk m))

theorem tupleGraph_eq_values {n : ℕ} (v w : Fin n → bSet β) {Γ : β}
    (h : Γ ≤ tupleGraph v =ᴮ tupleGraph w) (i : Fin n) : Γ ≤ v i =ᴮ w i := by
  have hm : Γ ≤ pair (check (PSet.ofNat i.val)) (v i) ∈ᴮ tupleGraph v := by
    rw [tupleGraph_pair_value]
    exact bv_refl
  exact (subst_congr_mem_right' h hm).trans_eq (tupleGraph_pair_value w i (v i))

private theorem certificate_entry (A : bSet β) (n : ℕ) (p : Tree) (w : Fin n → A.type) :
    (⨅ i : Fin n, A.bval (w i)) ⊓ treeTruth A p (fun i => A.func (w i)) ≤
      holdsValue (certificate A) (check (domainP n)) (treeName p)
        (tupleGraph (fun i => A.func (w i))) :=
  mem_mk' (certificate A) ⟨n, p, w⟩

/-- The constructed set has precisely the correct entries on every actual finite
assignment into the domain, including arbitrary quantifier depth. -/
theorem certificate_holds (A : bSet β) (p : Tree) {n : ℕ}
    (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ A) :
    Γ ⊓ holdsValue (certificate A) (check (domainP n)) (treeName p) (tupleGraph v) =
      Γ ⊓ treeTruth A p v := by
  apply le_antisymm
  · apply le_inf inf_le_left
    change Γ ⊓ (⨆ t : (Σ m : ℕ, Tree × (Fin m → A.type)),
      ((⨅ i : Fin t.1, A.bval (t.2.2 i)) ⊓ treeTruth A t.2.1 (fun i => A.func (t.2.2 i))) ⊓
      (pair (treeName p) (pair (check (domainP n)) (tupleGraph v)) =ᴮ
        pair (treeName t.2.1) (pair (check (domainP t.1))
          (tupleGraph (fun i => A.func (t.2.2 i)))))) ≤ _
    rw [inf_iSup_eq]
    apply iSup_le
    rintro ⟨m, q, w⟩
    apply le_of_locally_le
    intro Δ hΔ hle
    have hpq : Δ ≤ treeName p =ᴮ treeName q :=
      (hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_left
    have hnm : Δ ≤ check (domainP n) =ᴮ check (domainP m) :=
      ((hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_right).trans
        eq_of_eq_pair_left
    have epq := treeName_reflect hΔ hpq
    have enm := domainP_reflect hΔ hnm
    subst q
    subst m
    have he : Δ ≤ tupleGraph v =ᴮ tupleGraph (fun i => A.func (w i)) :=
      ((hle.trans (inf_le_right.trans inf_le_right)).trans eq_of_eq_pair_right).trans
        eq_of_eq_pair_right
    have ht : Δ ≤ treeTruth A p (fun i => A.func (w i)) :=
      hle.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))
    have hc := treeTruth_congr A p v (fun i => A.func (w i)) (tupleGraph_eq_values _ _ he)
    exact ⟨Δ, hΔ, le_rfl, ((le_inf le_rfl ht).trans_eq hc.symm).trans inf_le_right⟩
  · apply le_inf inf_le_left
    apply le_of_locally_le
    intro Δ hΔ hle
    obtain ⟨w, Θ, hΘ, hΘΔ, hw⟩ := exists_local_member_tuple A v hΔ
      (fun i => hle.trans (inf_le_left.trans (hv i)))
    have he (i : Fin n) : Θ ≤ v i =ᴮ A.func (w i) := (hw i).2
    have ht : Θ ≤ treeTruth A p (fun i => A.func (w i)) :=
      ((le_inf le_rfl (hΘΔ.trans (hle.trans inf_le_right))).trans_eq
        (treeTruth_congr A p v _ he)).trans inf_le_right
    have hm := (le_inf (le_iInf fun i => (hw i).1) ht).trans (certificate_entry A n p w)
    refine ⟨Θ, hΘ, hΘΔ, ?_⟩
    exact subst_congr_mem_left' (bv_symm (pair_congr bv_refl
      (pair_congr bv_refl (tupleGraph_congr he)))) hm

end Scotts.Forcing.SatisfactionConstruction
end Mod_Scotts_Forcing_SatisfactionConstruction

section Mod_Scotts_Forcing_UniformOrdinalDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local invariance from the literal uniform OD formula

This file identifies the original translated first-order formula with its actual
Boolean clauses, then applies simultaneous parameter localization and rank-level
uniqueness. No standard-set semantic equivalence is transferred into `V β`.
-/

open bSet Lattice Fol Erdos501.FOL
open scoped Flypitch

set_option backward.isDefEq.respectTransparency false

namespace Scotts.Forcing.UniformOrdinalDefinitions

open Scotts.FOL.OrdinalDefinitions Scotts.FOL.Satisfaction
open OrdinalDefinitionInvariance BoundedDefinitions SatisfactionClauses

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def lastRealizationFormula : L.BoundedFormula Empty 5 :=
  lastRealizationF (varT 0) (varT 1) (varT 2) (varT 3) (varT 4) 5

noncomputable def lastValue (A c N g x : bSet β) : β :=
  ⨆ m : bSet β, ⨆ w : bSet β,
    successorValue N m ⊓ (appendValue N g x w ⊓ satisfactionValue A c m w)

private theorem material_biimp (a b : β) : _root_.biimp a b = bihimp a b := by
  simp only [_root_.biimp, bihimp, himp_eq, imp, sup_comm, inf_comm]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem lastRealizationFormula_realize (A c N g x : bSet β) :
    Expanded.definitionValue (tr lastRealizationFormula) (definitionParameters A c N g) x =
      lastValue A c N g x := by
  simp only [Expanded.definitionValue, definitionParameters, lastRealizationFormula,
    lastRealizationF, exF, tr_ex, boolean_realize_bounded_formula_ex, lastValue]
  apply iSup_congr; intro m
  apply iSup_congr; intro w
  change boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![A, c, N, g, x, m, w])
    (tr (andsF [succF (varT 2) (varT 5),
      Scotts.FOL.Satisfaction.appendF (varT 2) (varT 3) (varT 4) (varT 6),
      Scotts.FOL.Composition.predicateF satisfactionFormula ![varT 0, varT 1, varT 5, varT 6] ] 7)) .nil = _
  simp only [andsF, andF, tr_inf, boolean_realize_bounded_formula_and,
    BooleanComposition.predicateF_four_realize]
  change _ ⊓ (_ ⊓ boolean_realize_bounded_formula (S := V β)
    (.cons w (.cons m (.cons c (.cons A .nil)))) (tr satisfactionFormula) .nil) = _
  rw [satisfactionFormula_realize]
  simp only [succF, Scotts.FOL.Satisfaction.appendF, allF, iffF, orF, memF, eqF,
    pairT, varT, tr_all, tr_iff, tr_sup, tr_mem, tr_equal, trT,
    Nat.reduceAdd, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term,
    dvecOfCtx, DVec.nth, V_forall, V_eq]
  simp only [← material_biimp]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem lastRealization_body_realize (x θ A c N g y : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons y (.cons g (.cons N (.cons c (.cons A (.cons θ (.cons x .nil)))))))
      (tr (lastRealizationF (varT 2) (varT 3) (varT 4) (varT 5) (varT 6) 7)) .nil =
      lastValue A c N g y := by
  simp only [lastRealizationF, exF, tr_ex, boolean_realize_bounded_formula_ex, lastValue]
  apply iSup_congr; intro m
  apply iSup_congr; intro w
  change boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![x, θ, A, c, N, g, y, m, w])
    (tr (andsF [succF (varT 4) (varT 7),
      Scotts.FOL.Satisfaction.appendF (varT 4) (varT 5) (varT 6) (varT 8),
      Scotts.FOL.Composition.predicateF satisfactionFormula ![varT 2, varT 3, varT 7, varT 8] ] 9)) .nil = _
  simp only [andsF, andF, tr_inf, boolean_realize_bounded_formula_and,
    BooleanComposition.predicateF_four_realize]
  change _ ⊓ (_ ⊓ boolean_realize_bounded_formula (S := V β)
    (.cons w (.cons m (.cons c (.cons A .nil)))) (tr satisfactionFormula) .nil) = _
  rw [satisfactionFormula_realize]
  simp only [succF, Scotts.FOL.Satisfaction.appendF, allF, iffF, orF, memF, eqF,
    pairT, varT, tr_all, tr_iff, tr_sup, tr_mem, tr_equal, trT,
    Nat.reduceAdd, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_or,
    boolean_realize_bounded_formula_mem', boolean_realize_bounded_formula,
    boolean_realize_bounded_term_pair', boolean_realize_bounded_term,
    dvecOfCtx, DVec.nth, V_forall, V_eq]
  simp only [← material_biimp]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
private theorem assignment_body_realize (x θ A c N g : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons g (.cons N (.cons c (.cons A (.cons θ (.cons x .nil))))))
      (tr (assignmentF (varT 4) (varT 1) (varT 5) 6)) .nil =
      AssignmentLocalization.assignmentValue N θ g := by
  simp only [assignmentF, isFunF, appF, allIn, exIn, allF, exF,
    andF, impF, memF, eqF, varT, pairT, tr_inf, tr_equal, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall,
    imp_bot, compl_iInf, compl_compl]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Exact Boolean semantics of the original uniform OD formula. -/
theorem definitionFormula_realize (x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x .nil)
      (tr definitionFormula) .nil = uniformDefinitionValue (tr lastRealizationFormula) x := by
  simp only [definitionFormula, definitionF, exF, tr_ex,
    boolean_realize_bounded_formula_ex, uniformDefinitionValue]
  refine iSup_congr (fun (θ : bSet β) => ?_)
  refine iSup_congr (fun (A : bSet β) => ?_)
  refine iSup_congr (fun (c : bSet β) => ?_)
  refine iSup_congr (fun (N : bSet β) => ?_)
  refine iSup_congr (fun (g : bSet β) => ?_)
  change boolean_realize_bounded_formula (S := V β) (dvecOfCtx ![x, θ, A, c, N, g])
    (tr (andsF [
      Scotts.FOL.Composition.predicateF ordinalFormula ![varT 1],
      Scotts.FOL.Composition.predicateF Scotts.FOL.RankLevels.rankLevelFormula ![varT 1, varT 2],
      Scotts.FOL.Composition.predicateF treeCodeFormula ![varT 3],
      memF (varT 4) omT, assignmentF (varT 4) (varT 1) (varT 5),
      memF (varT 0) (varT 2),
      allIn (varT 2) fun y => iffF
        (lastRealizationF (varT 2) (varT 3) (varT 4) (varT 5) (varT y))
        (eqF (varT y) (varT 0))] 6)) .nil = _
  simp only [andsF, andF, tr_inf, boolean_realize_bounded_formula_and,
    BooleanComposition.predicateF_one_realize, BooleanComposition.predicateF_two_realize]
  change boolean_realize_bounded_formula (S := V β) (.cons θ .nil) (tr ordinalFormula) .nil ⊓
    (boolean_realize_bounded_formula (S := V β) (.cons A (.cons θ .nil))
      (tr Scotts.FOL.RankLevels.rankLevelFormula) .nil ⊓
    (boolean_realize_bounded_formula (S := V β) (.cons c .nil) (tr treeCodeFormula) .nil ⊓
    (_ ⊓ (_ ⊓ (_ ⊓ _))))) = _
  rw [OrdinalPredicate.ordinalFormula_realize, RankLevelUniqueness.rankLevelFormula_realize,
    SyntaxGrounding.treeCodeFormula_realize]
  erw [assignment_body_realize]
  simp only [allIn, allF, impF, iffF, memF, eqF, varT, omT,
    tr_all, tr_imp, tr_iff, tr_mem, tr_equal, trT,
    Nat.reduceAdd, Nat.reduceLT, dif_pos,
    boolean_realize_bounded_formula_biimp, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term,
    dvecOfCtx, DVec.nth, V_forall, V_eq, lastRealization_body_realize]
  simp only [← material_biimp, boundedCharacterizationValue, lastRealizationFormula_realize]
  rfl

/-- Every internally asserted OD definition is locally fixed by every automorphism
that fixes the resulting condition. All syntax and parameters are internally quantified. -/
theorem exists_local_definitionFormula_fixed (x : bSet β) {Γ : β}
    (hΓ : ⊥ < Γ)
    (hx : Γ ≤ boolean_realize_bounded_formula (S := V β) (.cons x .nil)
      (tr definitionFormula) .nil) :
    ∃ Δ : β, ⊥ < Δ ∧ Δ ≤ Γ ∧
      ∀ σ : β ≃o β, σ Δ = Δ → Δ ≤ mapName σ x =ᴮ x :=
  exists_local_uniformDefinition_fixed (tr lastRealizationFormula) x hΓ
    (hx.trans_eq (definitionFormula_realize x))

end Scotts.Forcing.UniformOrdinalDefinitions
end Mod_Scotts_Forcing_UniformOrdinalDefinitions

section Mod_Scotts_Cohen_RelativeCoordinateLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local readings on completed coordinate unions

Agreement below a Boolean condition extends from coordinate bits to the
complete coordinate factor. Thus compatible local readings on a directed
chain of coordinate factors give a genuine ground action on its completion.
The common positive condition is retained explicitly throughout.
-/

namespace Scotts.Cohen.RelativeCoordinateLimits

open Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms

universe v
variable {I : Type} {β : Type v} [CompleteBooleanAlgebra β]

/-- Equality on generators, localized at one Boolean value, determines the
entire completed factor. No positivity assumption is needed for this law. -/
theorem cut_eq_on_coordinateFactor_of_bits
    (f g : CompleteLatticeHom (Scotts.Cohen.Algebra I) β) (a : β) (S : Set I)
    (h : ∀ i ∈ S, a ⊓ f (coordinateBit i) = a ⊓ g (coordinateBit i))
    (b : coordinateFactor S) : a ⊓ f b.val = a ⊓ g b.val := by
  rw [eq_iSup_supported_conditions b.val b.property, map_iSup, map_iSup,
    inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro p
  apply RelativeStableDensity.condition_cut_eq
  intro i hi
  apply h i
  exact p.property.1 (by simpa only [Finset.mem_union, Set.mem_union, Finset.mem_coe] using hi)

variable {X : Type} [TopologicalSpace X] [Nonempty X]
variable {K : Type v} [SemilatticeSup K] [Nonempty K]

omit [Nonempty K] in
/-- Local readings by factor automorphisms are coherent whenever their
conditions coincide and are positive. -/
theorem readings_coherent (Q : leftFixer X (Set I))
    (a : RegularOpens X) (ha : ⊥ < a) (S : K → Set I) (hS : Monotone S)
    (σ : ∀ k, coordinateFactor (S k) ≃o coordinateFactor (S k))
    (hread : ∀ k (b : coordinateFactor (S k)),
      leftHom a ⊓ Q.val (rightHom b.val) = leftHom a ⊓ rightHom (σ k b).val)
    (i j : K) (hij : i ≤ j) (b : coordinateFactor (S i)) :
    (σ j (includeCoordinateFactor (hS hij) b)).val = (σ i b).val := by
  apply cut_right_injective a ha
  exact (hread j (includeCoordinateFactor (hS hij) b)).symm.trans (hread i b)

/-- A directed coordinate union carries a genuine ground factor
automorphism reading the relative map on that whole completed union. -/
theorem exists_union_reading (Q : leftFixer X (Set I))
    (a : RegularOpens X) (ha : ⊥ < a) (S : K → Set I) (hS : Monotone S)
    (σ : ∀ k, coordinateFactor (S k) ≃o coordinateFactor (S k))
    (hread : ∀ k (b : coordinateFactor (S k)),
      leftHom a ⊓ Q.val (rightHom b.val) = leftHom a ⊓ rightHom (σ k b).val) :
    ∃ Φ : coordinateFactor (⋃ k, S k) ≃o coordinateFactor (⋃ k, S k),
      (∀ k (b : coordinateFactor (S k)),
        (Φ (includeCoordinateFactor (Set.subset_iUnion S k) b)).val = (σ k b).val) ∧
      ∀ b : coordinateFactor (⋃ k, S k),
        leftHom a ⊓ Q.val (rightHom b.val) = leftHom a ⊓ rightHom (Φ b).val := by
  obtain ⟨Φ, hΦ⟩ := exists_coordinate_union_auto S hS σ
    (readings_coherent Q a ha S hS σ hread)
  refine ⟨Φ, hΦ, ?_⟩
  let w := factorAutoExtension (⋃ k, S k) Φ
  have hbits : ∀ i ∈ ⋃ k, S k,
      leftHom a ⊓ Q.val (rightHom (coordinateBit i)) =
        leftHom a ⊓ rightHom (w (coordinateBit i)) := by
    intro i hi
    obtain ⟨k, hik⟩ := Set.mem_iUnion.mp hi
    let b : coordinateFactor (S k) := ⟨coordinateBit i, coordinateBit_supported hik⟩
    have hw : w b.val = (σ k b).val :=
      (factorAutoExtension_apply _ Φ
        (includeCoordinateFactor (Set.subset_iUnion S k) b)).trans (hΦ k b)
    exact (hread k b).trans (congrArg (fun z => leftHom a ⊓ rightHom z) hw.symm)
  intro b
  have hb := cut_eq_on_coordinateFactor_of_bits
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom Q.val).comp rightHom)
    (rightHom.comp (CompleteLatticeHom.OrderIso.toCompleteLatticeHom w))
    (leftHom a) (⋃ k, S k) hbits b
  change leftHom a ⊓ Q.val (rightHom b.val) = leftHom a ⊓ rightHom (w b.val) at hb
  exact hb.trans (congrArg (fun z => leftHom a ⊓ rightHom z)
    (factorAutoExtension_apply _ Φ b))

end Scotts.Cohen.RelativeCoordinateLimits
end Mod_Scotts_Cohen_RelativeCoordinateLimits

section Mod_Scotts_Cohen_GenericRequirements
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Actual genericity requirements for a fixed matrix of automorphisms

A requirement stores its actual complete factor carriers and local maps. An ambient strong
presentation is only a proposition witnessing membership in the factor family; redundant
presentations therefore do not inflate the number of requirements to be scheduled.
-/

namespace Scotts.Cohen

universe u v w
variable {I : Type u} {R : Type v} {L : Type w}

structure GenericRequirement (I : Type u) (R : Type v) (L : Type w) where
  rows : Set R
  countable_rows : rows.Countable
  selection : rows → L
  base : Set (Algebra I)
  target : Set (Algebra I)
  strong : ∃ s t : Set I, t.Countable ∧ s ⊆ t ∧
    ∃ g : Algebra I ≃o Algebra I,
      g '' coordinateFactor s = base ∧ g '' coordinateFactor t = target
  baseAction : rows → base ≃o base
  targetAction : rows → target ≃o target
  agrees : ∀ k (b : base) (hb : b.val ∈ target),
    (targetAction k ⟨b.val, hb⟩).val = (baseAction k b).val

namespace GenericRequirement

variable (d : GenericRequirement I R L) (q : R → L → Algebra I ≃o Algebra I)

def BaseCompatible (g : R → Algebra I ≃o Algebra I) : Prop :=
  ∀ k (b : d.base), g k.val (q k.val (d.selection k) b.val) = (d.baseAction k b).val

def Witness (g : R → Algebra I ≃o Algebra I) : Prop :=
  ∃ a : Algebra I ≃o Algebra I,
    (∀ b : d.base, a b.val = b.val) ∧
    ∀ k (b : d.target),
      g k.val (q k.val (d.selection k) (a b.val)) = a (d.targetAction k b).val

/-- The requirement expressed directly on the eventual ambient automorphisms. -/
def Satisfied (g : R → Algebra I ≃o Algebra I) : Prop :=
  d.BaseCompatible q g → d.Witness q g

/-- A partial family resolves a requirement if its current domains already record a
contradictory base value or all values required by one witnessing placement. -/
def Resolved (p : R → CoordinatePartialAuto I) : Prop :=
  (∃ k, ∃ b : d.base,
    ∃ hb : q k.val (d.selection k) b.val ∈ coordinateFactor (p k.val).coordinates,
      ((p k.val).iso ⟨q k.val (d.selection k) b.val, hb⟩).val ≠ (d.baseAction k b).val) ∨
  ∃ a : Algebra I ≃o Algebra I,
    (∀ b : d.base, a b.val = b.val) ∧
    ∀ k (b : d.target),
      ∃ hb : q k.val (d.selection k) (a b.val) ∈ coordinateFactor (p k.val).coordinates,
        ((p k.val).iso ⟨q k.val (d.selection k) (a b.val), hb⟩).val =
          a (d.targetAction k b).val

theorem Resolved.mono {p p' : R → CoordinatePartialAuto I} (h : d.Resolved q p)
    (hext : ∀ r, (p' r).Extends (p r)) : d.Resolved q p' := by
  rcases h with ⟨k, b, hb, hne⟩ | ⟨a, hafix, ha⟩
  · have hb' := hb.mono (hext k.val).coordinates
    refine Or.inl ⟨k, b, hb', ?_⟩
    rwa [(hext k.val).apply ⟨_, hb⟩ hb']
  · refine Or.inr ⟨a, hafix, ?_⟩
    intro k b
    obtain ⟨hb, heq⟩ := ha k b
    have hb' := hb.mono (hext k.val).coordinates
    exact ⟨hb', ((hext k.val).apply ⟨_, hb⟩ hb').trans heq⟩

theorem Resolved.satisfied {p : R → CoordinatePartialAuto I} (h : d.Resolved q p)
    (g : R → Algebra I ≃o Algebra I)
    (hg : ∀ r (b : coordinateFactor (p r).coordinates), g r b.val = ((p r).iso b).val) :
    d.Satisfied q g := by
  intro hbase
  rcases h with ⟨k, b, hb, hne⟩ | ⟨a, hafix, ha⟩
  · exact False.elim (hne ((hg k.val ⟨_, hb⟩).symm.trans (hbase k b)))
  · refine ⟨a, hafix, ?_⟩
    intro k b
    obtain ⟨hb, heq⟩ := ha k b
    exact (hg k.val ⟨_, hb⟩).trans heq

/-- Every actual requirement can be resolved by extending just its participating rows. -/
theorem exists_resolving_extension [Uncountable I] (p : R → CoordinatePartialAuto I) :
    ∃ p' : R → CoordinatePartialAuto I,
      (∀ r, (p' r).Extends (p r)) ∧ d.Resolved q p' := by
  classical
  rcases d with ⟨rows, hrows, selection, C, D, hstrong, ρ, τ, hagree⟩
  obtain ⟨s, t, ht, hst, w, hC, hD⟩ := hstrong
  subst C D
  let : Countable rows := hrows.to_subtype
  obtain ⟨E, hE, hpE, u, hu, hresolved⟩ := exists_permanent_requirement_step
    (fun k : rows => (p k.val).coordinates) (fun k => (p k.val).countable_coordinates)
    (fun k => (p k.val).iso) (fun k => q k.val (selection k))
    s t ht hst w ρ τ hagree
  let p' : R → CoordinatePartialAuto I := fun r =>
    if hr : r ∈ rows then ⟨E, hE, u ⟨r, hr⟩⟩ else p r
  have hp' : ∀ k : rows, p' k.val = ⟨E, hE, u k⟩ := by
    intro k
    simp only [p', dif_pos k.property]
  refine ⟨p', ?_, ?_⟩
  · intro r
    by_cases hr : r ∈ rows
    · rw [show p' r = ⟨E, hE, u ⟨r, hr⟩⟩ from hp' ⟨r, hr⟩]
      exact ⟨hpE ⟨r, hr⟩, hu ⟨r, hr⟩⟩
    · simp only [p', dif_neg hr]
      exact (p r).extends_refl
  · change (∃ k, ∃ b : w '' coordinateFactor s,
        ∃ hb : q k.val (selection k) b.val ∈ coordinateFactor (p' k.val).coordinates,
          ((p' k.val).iso ⟨q k.val (selection k) b.val, hb⟩).val ≠ (ρ k b).val) ∨
      ∃ a : Algebra I ≃o Algebra I,
        (∀ b : w '' coordinateFactor s, a b.val = b.val) ∧
        ∀ k (b : w '' coordinateFactor t),
          ∃ hb : q k.val (selection k) (a b.val) ∈ coordinateFactor (p' k.val).coordinates,
            ((p' k.val).iso ⟨q k.val (selection k) (a b.val), hb⟩).val = a (τ k b).val
    rcases hresolved with ⟨k, b, hb, hne⟩ | ⟨a, hafix, ha⟩
    · refine Or.inl ⟨k, b, ?_⟩
      rw [hp' k]
      exact ⟨hb, hne⟩
    · refine Or.inr ⟨a, hafix, ?_⟩
      intro k b
      rw [hp' k]
      exact ha k b

end GenericRequirement
end Scotts.Cohen
end Mod_Scotts_Cohen_GenericRequirements

section Mod_Scotts_Cohen_PartialAutoCompletion
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Canonical completion of a coordinate partial automorphism

Use the proved product extension, acting as the prescribed map on the complete
coordinate factor and as the identity on the complementary factor. This is a
completion of one partial state, with no cardinal assumption on the coordinates.
When one partial state extends another, their completions agree on the earlier
factor; no global agreement of the two completions is asserted.
-/

namespace Scotts.Cohen.CoordinatePartialAuto

universe u
variable {I : Type u}

/-- Extend the partial factor map by the identity on its complementary factor. -/
noncomputable def complete (p : CoordinatePartialAuto I) : Algebra I ≃o Algebra I :=
  factorAutoExtension p.coordinates p.iso

theorem complete_apply (p : CoordinatePartialAuto I)
    (b : coordinateFactor p.coordinates) : p.complete b.val = (p.iso b).val :=
  factorAutoExtension_apply p.coordinates p.iso b

theorem complete_outside (p : CoordinatePartialAuto I)
    (b : coordinateFactor p.coordinatesᶜ) : p.complete b.val = b.val :=
  factorAutoExtension_complement p.coordinates p.iso b

theorem complete_symm_apply (p : CoordinatePartialAuto I)
    (b : coordinateFactor p.coordinates) : p.complete.symm b.val = (p.iso.symm b).val :=
  factorAutoExtension_symm_apply p.coordinates p.iso b

theorem complete_symm_outside (p : CoordinatePartialAuto I)
    (b : coordinateFactor p.coordinatesᶜ) : p.complete.symm b.val = b.val :=
  factorAutoExtension_symm_complement p.coordinates p.iso b

/-- Coherence of partial maps gives coherence of their canonical completions
on the earlier complete factor. -/
theorem complete_extends (p q : CoordinatePartialAuto I) (hpq : q.Extends p)
    (b : coordinateFactor p.coordinates) : q.complete b.val = p.complete b.val := by
  have hb : b.val ∈ coordinateFactor q.coordinates := b.property.mono hpq.coordinates
  exact (complete_apply q ⟨b.val, hb⟩).trans
    ((hpq.apply b hb).trans (complete_apply p b).symm)

theorem complete_eq_refl (p : CoordinatePartialAuto I) (h : p.iso = OrderIso.refl _) :
    p.complete = OrderIso.refl _ := by
  apply OrderIso.ext
  funext b
  obtain ⟨s, _, hs⟩ := exists_countable_support b
  exact factorAutoExtension_fixes_other p.coordinates s p.iso
    (fun i hi _ => by rw [h]; rfl) ⟨b, hs⟩

theorem complete_refl (s : Set I) (hs : s.Countable) :
    complete ⟨s, hs, OrderIso.refl _⟩ = OrderIso.refl _ :=
  complete_eq_refl _ rfl

end Scotts.Cohen.CoordinatePartialAuto
end Mod_Scotts_Cohen_PartialAutoCompletion

section Mod_Scotts_Cohen_BalancedProjectionSplit
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! A concrete relative splitting step in Cohen space. One fresh coordinate
splits a supported parent into two children with exactly the parent projection
onto an arbitrary supported complete subalgebra. The split also expresses a
specified supported value using those children and base coefficients. All new
support is explicitly contained in the old support plus that one coordinate. -/

namespace Scotts.Cohen

open Set Scotts.Forcing Flypitch.RegularOpens

variable {I β : Type} [CompleteBooleanAlgebra β]

theorem Supports.boolean_sup {s : Set I} {a b : Algebra I}
    (ha : Supports s a.val) (hb : Supports s b.val) : Supports s (a ⊔ b).val := by
  apply supports_of_toggle_fixed
  intro t ht
  rw [map_sup, toggleAuto_eq_of_support ha ht, toggleAuto_eq_of_support hb ht]

theorem Supports.boolean_compl {s : Set I} {a : Algebra I}
    (ha : Supports s a.val) : Supports s (aᶜ : Algebra I).val := by
  rw [compl_val]
  exact ha.perp

theorem unsharedPiece_supported (j : CompleteLatticeHom β (Algebra I))
    (s : Set I) (hj : ∀ b : β, Supports s (j b).val)
    {a b : Algebra I} (ha : Supports s a.val) (hb : Supports s b.val) :
    Supports s (unsharedPiece j a b).val :=
  (ha.inter (hj _).boolean_compl).boolean_sup (hb.inter (hj _).boolean_compl)

/-- The finite construction needed by relative absorption, with every
projection, representation, positivity, and support obligation discharged. -/
theorem exists_supported_projection_split (j : CompleteLatticeHom β (Algebra I))
    (s : Set I) (hj : ∀ b : β, Supports s (j b).val)
    (c d : Algebra I) (hc : Supports s c.val) (hd : Supports s d.val)
    (i : I) (hi : i ∉ s) :
    ∃ (x y : Algebra I) (u v : β),
      x ⊔ y = c ∧ Disjoint x y ∧
      completeProjection j x = completeProjection j c ∧
      completeProjection j y = completeProjection j c ∧
      c ⊓ d = (x ⊓ j u) ⊔ (y ⊓ j v) ∧
      Supports (insert i s) x.val ∧ Supports (insert i s) y.val ∧
      (⊥ < c → ⊥ < x ∧ ⊥ < y) := by
  let a := c ⊓ d
  let b := c ⊓ dᶜ
  have ha : Supports s a.val := hc.inter hd
  have hb : Supports s b.val := hc.inter hd.boolean_compl
  have hab : Disjoint a b :=
    (disjoint_compl_right : Disjoint d dᶜ).mono inf_le_right inf_le_right
  have hU := unsharedPiece_supported j s hj ha hb
  obtain ⟨hz, hzc⟩ := fresh_coordinate_projection_split j s hj (unsharedPiece j a b) hU i hi
  obtain ⟨x, y, hxy, hjoin, hxp, hyp, hrep, hxform, hyform⟩ :=
    exists_balanced_projection_split j a b (coordinateBit i) hab hz hzc
  have hparent : a ⊔ b = c := sup_inf_inf_compl
  have hxp' : completeProjection j x = completeProjection j c := hxp.trans (congrArg _ hparent)
  have hyp' : completeProjection j y = completeProjection j c := hyp.trans (congrArg _ hparent)
  have hzsupport : Supports (insert i s) (coordinateBit i).val :=
    coordinateBit_supported (Set.mem_insert i s)
  refine ⟨x, y, completeProjection j a, (completeProjection j b)ᶜ,
    hjoin.trans hparent, hxy, hxp', hyp', ?_, ?_, ?_, ?_⟩
  · rw [map_compl']
    exact hrep
  · rw [hxform]
    exact ((ha.inter (hj _)).mono (Set.subset_insert i s)).boolean_sup
      ((hU.mono (Set.subset_insert i s)).inter hzsupport)
  · rw [hyform]
    exact ((hb.inter (hj _)).mono (Set.subset_insert i s)).boolean_sup
      ((hU.mono (Set.subset_insert i s)).inter hzsupport.boolean_compl)
  · intro hcp
    have hp := (projection_pos_iff j c).mpr hcp
    constructor
    · exact (projection_pos_iff j x).mp (hxp'.symm ▸ hp)
    · exact (projection_pos_iff j y).mp (hyp'.symm ▸ hp)

end Scotts.Cohen
end Mod_Scotts_Cohen_BalancedProjectionSplit

section Mod_Scotts_Cohen_RelativeGenericityFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Literal first-order density and relative genericity over a coordinate
Boolean universe. A ground parameter lists, for each finite condition, the set
of its refinements. The density formula says that the named family meets each
such set. Fresh coordinate reals meet every dense family genuinely lifted from
the complementary coordinate universe. -/

namespace Scotts.Cohen.OpenReading

open bSet Fol Lattice Erdos501.FOL FirstOrder FirstOrder.Language Scotts.Forcing
open scoped Flypitch

noncomputable def refinementCode (p : Condition ℕ) : PSet :=
  .mk {q : Condition ℕ // q.value ≤ p.value} (fun q => conditionCode q.val)

noncomputable def refinementTable : PSet :=
  .mk (Condition ℕ) refinementCode

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def meetFamilyValue (D N : bSet β) : β :=
  ⨆ q : bSet β, (q ∈ᴮ N) ⊓ (q ∈ᴮ D)

theorem meetFamilyValue_ext_neighbourhood (D : bSet β) :
    B_ext (fun N => meetFamilyValue D N) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_mem_right B_ext_const)

noncomputable def densityValue (C D : bSet β) : β :=
  ⨅ N : bSet β, imp (N ∈ᴮ C) (meetFamilyValue D N)

theorem meetFamilyValue_check (p : Condition ℕ) (D : bSet β) :
    meetFamilyValue D (check (refinementCode p)) =
      ⨆ q : {q : Condition ℕ // q.value ≤ p.value}, check (conditionCode q.val) ∈ᴮ D := by
  rw [meetFamilyValue, ← bounded_exists (h_congr := B_ext_mem_left)]
  change (⨆ q : {q : Condition ℕ // q.value ≤ p.value},
    (⊤ : β) ⊓ (check (conditionCode q.val) ∈ᴮ D)) = _
  simp only [top_inf_eq]

theorem densityValue_check (D : bSet β) :
    densityValue (check refinementTable) D =
      ⨅ p : Condition ℕ, ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
        check (conditionCode q.val) ∈ᴮ D := by
  rw [densityValue, ← bounded_forall (h_congr := meetFamilyValue_ext_neighbourhood D)]
  change (⨅ p : Condition ℕ, imp (⊤ : β) (meetFamilyValue D (check (refinementCode p)))) = _
  simp only [imp, compl_top, bot_sup_eq, meetFamilyValue_check]

def densityF (C D : Tm) : Fm :=
  allIn C fun N => exIn (varT N) fun q => memF (varT q) D

def densityFormula : L.BoundedFormula Empty 2 := densityF (varT 0) (varT 1) 2

theorem densityFormula_realize (C D : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons D (.cons C .nil))
      (tr densityFormula) .nil = densityValue C D := by
  simp only [densityFormula, densityF, allIn, exIn, allF, exF, andF, impF, memF, varT,
    tr_inf, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term,
    DVec.nth, V_forall, imp_bot, compl_iInf, compl_compl, densityValue, meetFamilyValue]

theorem densityFormula_top_iff (D : bSet β) :
    (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons D (.cons (check refinementTable) .nil)) (tr densityFormula) .nil ↔
      ∀ p : Condition ℕ,
        (⨆ q : {q : Condition ℕ // q.value ≤ p.value}, check (conditionCode q.val) ∈ᴮ D) = ⊤ := by
  rw [densityFormula_realize, densityValue_check]
  constructor
  · intro h p
    exact top_unique (h.trans (iInf_le _ p))
  · intro h
    apply le_iInf
    intro p
    rw [h p]

variable {I : Type}

/-- Both hypotheses and conclusion now concern literal first-order formulas
of the actual Boolean set structure. Coordinate support is used only for the
membership coefficients of the named finite-condition family. -/
theorem coordinateReal_meets_dense_formula (e : ℕ ↪ I) (D : bSet (Algebra I))
    (hs : ∀ q : Condition ℕ,
      Supports (Set.range e)ᶜ (check (conditionCode q) ∈ᴮ D).val)
    (hD : (⊤ : Algebra I) ≤ boolean_realize_bounded_formula (S := V (Algebra I))
      (.cons D (.cons (check refinementTable) .nil)) (tr densityFormula) .nil) :
    (⊤ : Algebra I) ≤ boolean_realize_bounded_formula (S := V (Algebra I))
      (.cons (coordinateReal e) (.cons D .nil)) (tr openFormula) .nil := by
  rw [openFormula_realize]
  exact coordinateReal_meets_dense_name e D hs ((densityFormula_top_iff D).mp hD)

/-- A fresh coordinate real meets every dense name from the actual smaller
coordinate Boolean universe. The density assertion is evaluated there, while
the meeting assertion is evaluated in the full Boolean universe. -/
theorem coordinateReal_meets_dense_lift (s : Set I) (e : ℕ ↪ I)
    (he : ∀ n, e n ∉ s) (D : bSet (Algebra s))
    (hD : (⊤ : Algebra s) ≤ boolean_realize_bounded_formula (S := V (Algebra s))
      (.cons D (.cons (check refinementTable) .nil)) (tr densityFormula) .nil) :
    (⊤ : Algebra I) ≤ boolean_realize_bounded_formula (S := V (Algebra I))
      (.cons (coordinateReal e) (.cons (homName (coordinateHom s) D) .nil))
      (tr openFormula) .nil := by
  have hmem : ∀ q : Condition ℕ,
      check (conditionCode q) ∈ᴮ homName (coordinateHom s) D =
        coordinateHom s (check (conditionCode q) ∈ᴮ D) := by
    intro q
    rw [← homName_check (coordinateHom s) (conditionCode q), homName_mem]
  have hsub : s ⊆ (Set.range e)ᶜ := by
    rintro i hi ⟨n, rfl⟩
    exact he n hi
  apply coordinateReal_meets_dense_formula
  · intro q
    rw [hmem q]
    exact (coordinateProjection_preimage_supported s _).mono hsub
  · apply (densityFormula_top_iff _).mpr
    intro p
    simp only [hmem, ← map_iSup]
    rw [(densityFormula_top_iff D).mp hD p, map_top]

end Scotts.Cohen.OpenReading
end Mod_Scotts_Cohen_RelativeGenericityFormula

section Mod_Scotts_Forcing_GroundElimination
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Pure set-theoretic formulas replacing the expanded ground predicate

The translation adds two final parameters: the reflected rank and one ground set
representing its ground-model trace. It produces actual `L_ZFC` formulas. Its
semantics is proved directly in the Boolean-valued universe, without transporting
an equivalence known only in the standard set universe.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.GroundStructure

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def pureTerm : ∀ {n l}, bounded_preterm language n l → bounded_preterm L_ZFC n l
  | _, _, .bd_var i => .bd_var i
  | _, _, .bd_func f => .bd_func f
  | _, _, .bd_app t s => .bd_app (pureTerm t) (pureTerm s)

theorem pureTerm_realize : ∀ {n l} (t : bounded_preterm language n l)
    (v : DVec (bSet β) n) (xs : DVec (bSet β) l),
    boolean_realize_bounded_term (S := V β) v (pureTerm t) xs =
      boolean_realize_bounded_term (S := model β) v t xs
  | _, _, .bd_var _, _, _ => by
      simp only [pureTerm, boolean_realize_bounded_term]
      rfl
  | _, _, .bd_func _, _, _ => by
      simp only [pureTerm, boolean_realize_bounded_term, V, model]
  | _, _, .bd_app t s, v, xs => by
      simp only [pureTerm, boolean_realize_bounded_term]
      erw [pureTerm_realize s v .nil]
      exact pureTerm_realize t v _

def pureMem {n} (x y : bounded_term L_ZFC n) : bounded_formula L_ZFC n :=
  .bd_apprel (.bd_apprel (.bd_rel ZFC_rel.ε) x) y

def pureTrace : ∀ {n l}, bounded_preformula language n l →
    DVec (bounded_term L_ZFC (n + 2)) l → bounded_formula L_ZFC (n + 2)
  | _, _, .bd_falsum, _ => .bd_falsum
  | _, _, .bd_equal t s, _ =>
      .bd_equal ((pureTerm t).cast (by omega)) ((pureTerm s).cast (by omega))
  | _, _, .bd_rel .mem, .cons x (.cons y .nil) => pureMem x y
  | n, _, .bd_rel .ground, .cons x .nil => pureMem x (.bd_var ⟨n + 1, by omega⟩)
  | _, _, .bd_apprel φ t, xs => pureTrace φ (.cons ((pureTerm t).cast (by omega)) xs)
  | _, _, .bd_imp φ ψ, xs => .bd_imp (pureTrace φ xs) (pureTrace ψ xs)
  | n, _, .bd_all φ, _ => .bd_all (.bd_imp
      (pureMem (.bd_var ⟨0, by omega⟩) (.bd_var ⟨n + 1, by omega⟩))
      (pureTrace φ .nil))

private theorem trunc_concat_two {n} (v : DVec (bSet β) n) (A G : bSet β) :
    ((v.concat A).concat G).trunc n (by omega) = v := by
  induction v with
  | nil => rfl
  | cons x v ih => simpa only [DVec.concat, DVec.trunc] using congrArg (DVec.cons x) ih

private theorem pureTerm_cast_realize {n} (v : DVec (bSet β) n) (A G : bSet β)
    (t : bounded_term language n) :
    boolean_realize_bounded_term (S := V β) ((v.concat A).concat G)
      ((pureTerm t).cast (by omega)) .nil =
    boolean_realize_bounded_term (S := model β) v t .nil := by
  erw [boolean_realize_cast_bounded_term, trunc_concat_two]
  exact pureTerm_realize t v .nil

private theorem concat_two_nth_rank {n} (v : DVec (bSet β) n) (A G : bSet β) :
    ((v.concat A).concat G).nth n (by omega) = A := by
  rw [DVec.concat_nth _ _ _ _ (Nat.lt_succ_self n), DVec.concat_nth_last]

theorem pureTrace_realize (A G : bSet β) :
    ∀ {n l} (φ : bounded_preformula language n l) (v : DVec (bSet β) n)
      (xs : DVec (bounded_term L_ZFC (n + 2)) l),
      boolean_realize_bounded_formula (S := V β) ((v.concat A).concat G)
        (pureTrace φ xs) .nil =
      traceValue A G v φ (xs.map (fun t =>
        boolean_realize_bounded_term (S := V β) ((v.concat A).concat G) t .nil))
  | _, _, .bd_falsum, _, _ => rfl
  | _, _, .bd_equal t s, v, _ => by
      simp only [pureTrace, boolean_realize_bounded_formula, pureTerm_cast_realize, traceValue]
      rfl
  | _, _, .bd_rel .mem, _, .cons x (.cons y .nil) => rfl
  | _, _, .bd_rel .ground, v, .cons x .nil => by
      simp only [pureTrace, pureMem, boolean_realize_bounded_formula,
        boolean_realize_bounded_term, DVec.concat_nth_last, V, bSet_model_rel_map,
        traceValue, traceRelation, DVec.map]
  | _, _, .bd_apprel φ t, v, xs => by
      rw [pureTrace, pureTrace_realize A G φ v]
      simp only [DVec.map, pureTerm_cast_realize, traceValue]
      rfl
  | _, _, .bd_imp φ ψ, v, xs => by
      cases xs
      simp only [pureTrace, boolean_realize_bounded_formula,
        pureTrace_realize A G φ v, pureTrace_realize A G ψ v, traceValue, DVec.map]
  | _, _, .bd_all φ, v, xs => by
      cases xs
      change (⨅ x : bSet β, imp
        (x ∈ᴮ (((v.concat A).concat G).nth _ _))
        (boolean_realize_bounded_formula (S := V β)
          (.cons x ((v.concat A).concat G)) (pureTrace φ .nil) .nil)) = _
      rw [concat_two_nth_rank]
      apply iInf_congr
      intro x
      exact congrArg (imp (x ∈ᴮ A)) (pureTrace_realize A G φ (.cons x v) .nil)

/-- Exact pure-language elimination of the ground predicate at a reflected rank. -/
theorem reflectionOrdinal_pureTrace (α : Ordinal) {n}
    (φ : bounded_formula language n) (v : DVec (bSet β) n) :
    (⨅ i : Fin n, v.nth i.val i.isLt ∈ᴮ
      RankHierarchy.stage (reflectionOrdinal (β := β) α)) ≤
      (realize φ v ⇔ boolean_realize_bounded_formula (S := V β)
        ((v.concat (RankHierarchy.stage (reflectionOrdinal (β := β) α))).concat
          (check (RankHierarchy.groundRank (reflectionOrdinal (β := β) α))))
        (pureTrace φ .nil) .nil) := by
  erw [pureTrace_realize]
  exact reflectionOrdinal_full_trace α φ v (fun i => iInf_le _ i)

end Scotts.Forcing.GroundStructure
end Mod_Scotts_Forcing_GroundElimination

section Mod_Scotts_Arithmetic_RowPredicates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! First-order set predicates for finite parameter rows of arithmetic types.
Their semantics is proved against the actual arithmetic formula interpretation. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.Arithmetic.RowPredicates

open SetCodes SyntaxTrees TypeRows ElementaryMaps
open Scotts.SetTheory.SatisfactionCodes Scotts.SetTheory.AssignmentGraphs

noncomputable section

def ValidRow (D r : ZFSet.{0}) : Prop :=
  ∃ φ k v, r = ZFSet.pair φ (ZFSet.pair k v) ∧
    (∃ p : FormulaTree, p.code = φ) ∧ k ∈ ZFSet.omega ∧ TotalFunctionGraph k D v

theorem validRow_iff (c : Code.{0}) (r : ZFSet.{0}) :
    ValidRow c.domain r ↔ ∃ p : Row c, p.code = r := by
  constructor
  · rintro ⟨φ, k, v, rfl, ⟨p, rfl⟩, hk, hv⟩
    obtain ⟨n, rfl⟩ := mem_omega_iff_natSet.mp hk
    obtain ⟨w, rfl⟩ := totalFunctionGraph_iff_exists_assignment.mp hv
    exact ⟨⟨p, n, w⟩, rfl⟩
  · rintro ⟨p, rfl⟩
    exact ⟨p.tree.code, natSet p.arity, assignmentGraph (fun i => (p.parameters i).val),
      rfl, ⟨p.tree, rfl⟩, natSet_mem_omega _, assignmentGraph_total _⟩

def RowTruth (D z₀ z₁ plus times r x : ZFSet.{0}) : Prop :=
  ∃ φ k v, r = ZFSet.pair φ (ZFSet.pair k v) ∧
    SatCode D z₀ z₁ plus times φ (insert k k) (insert (ZFSet.pair k x) v)

theorem rowTruth_iff (c : Code.{0}) (r : Row c) (x : c.domain) :
    RowTruth c.domain c.zero c.one c.add c.mul r.code x.val ↔ r.Realize x := by
  have h : RowTruth c.domain c.zero c.one c.add c.mul r.code x.val ↔
      SatCode c.domain c.zero c.one c.add c.mul r.tree.code
        (insert (natSet r.arity) (natSet r.arity))
        (insert (ZFSet.pair (natSet r.arity) x.val)
          (assignmentGraph fun i => (r.parameters i).val)) := by
    constructor
    · rintro ⟨φ, k, v, he, ht⟩
      obtain ⟨rfl, rfl, rfl⟩ := (ZFSet.pair_inj.mp he).imp_right ZFSet.pair_inj.mp
      exact ht
    · intro ht
      exact ⟨_, _, _, rfl, ht⟩
  rw [h, ← natSet_succ, ← Scotts.FOL.Satisfaction.assignmentGraph_snoc_subtype]
  exact satCode_tree_iff c r.tree (Fin.snoc r.parameters x)

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl
@[simp] private theorem std_omega (v : Fin 0 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.omega v = ZFSet.omega := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem validRowFormula_realize (D r : ZFSet.{0}) :
    validRowFormula.Realize default ![D, r] ↔ ValidRow D r := by
  simp only [validRowFormula, validRowF, exF, andF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    syntax_realize]
  simp [Scotts.FOL.Satisfaction.assignmentF, isFunF, appF, andF, allIn, exIn, allF, exF,
    impF, BoundedFormula.realize_inf, BoundedFormula.realize_all, BoundedFormula.realize_ex,
    BoundedFormula.realize_imp, memF_realize, eqF_realize, varT, pairT, omT,
    ValidRow, TotalFunctionGraph]

private theorem succ_raw_iff (n m : ZFSet.{0}) :
    (∀ z, z ∈ m ↔ z ∈ n ∨ z = n) ↔ m = insert n n :=
  Scotts.FOL.Satisfaction.succ_iff n m

private theorem append_raw_iff (n v x w : ZFSet.{0}) :
    (∀ z, z ∈ w ↔ z ∈ v ∨ z = ZFSet.pair n x) ↔ w = insert (ZFSet.pair n x) v :=
  Scotts.FOL.Satisfaction.append_iff n v x w

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
theorem rowTruthFormula_realize (D z₀ z₁ plus times r x : ZFSet.{0}) :
    rowTruthFormula.Realize default ![D, z₀, z₁, plus, times, r, x] ↔
      RowTruth D z₀ z₁ plus times r x := by
  simp only [rowTruthFormula, rowTruthF, exF, andF, BoundedFormula.realize_ex, BoundedFormula.realize_inf,
    sat_realize]
  simp [succF, Scotts.FOL.Satisfaction.appendF, allF, iffF, orF,
    BoundedFormula.realize_all, BoundedFormula.realize_iff, BoundedFormula.realize_sup,
    memF_realize, eqF_realize, varT, pairT, RowTruth, succ_raw_iff, append_raw_iff]

theorem validRowFormula_iff (c : Code.{0}) (r : ZFSet.{0}) :
    validRowFormula.Realize default ![c.domain, r] ↔ ∃ p : Row c, p.code = r := by
  exact (validRowFormula_realize _ _).trans (validRow_iff c r)

theorem rowTruthFormula_iff (c : Code.{0}) (r : Row c) (x : c.domain) :
    rowTruthFormula.Realize default ![c.domain, c.zero, c.one, c.add, c.mul, r.code, x.val] ↔
      r.Realize x := by
  exact (rowTruthFormula_realize _ _ _ _ _ _ _).trans (rowTruth_iff c r x)

theorem validRowPredF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (D r : Tm) (v : Fin n → ZFSet.{0}) :
    (validRowPredF D r n).Realize e v ↔
      ValidRow ((D n).realize (Sum.elim e v)) ((r n).realize (Sum.elim e v)) := by
  rw [validRowPredF, Scotts.FOL.Composition.predicateF_realize_env]
  have ht : (fun i : Fin 2 => (![D, r] i n).realize (Sum.elim e v)) =
      ![(D n).realize (Sum.elim e v), (r n).realize (Sum.elim e v)] := by
    funext i; fin_cases i <;> rfl
  rw [ht]
  have he : e = (default : Empty → ZFSet.{0}) := Subsingleton.elim _ _
  rw [he]
  exact validRowFormula_realize _ _

theorem rowTruthPredF_realize {n : ℕ} {e : Empty → ZFSet.{0}}
    (D z₀ z₁ plus times r x : Tm) (v : Fin n → ZFSet.{0}) :
    (rowTruthPredF D z₀ z₁ plus times r x n).Realize e v ↔
      RowTruth ((D n).realize (Sum.elim e v)) ((z₀ n).realize (Sum.elim e v))
        ((z₁ n).realize (Sum.elim e v)) ((plus n).realize (Sum.elim e v))
        ((times n).realize (Sum.elim e v)) ((r n).realize (Sum.elim e v))
        ((x n).realize (Sum.elim e v)) := by
  rw [rowTruthPredF, Scotts.FOL.Composition.predicateF_realize_env]
  have ht : (fun i : Fin 7 => (![D, z₀, z₁, plus, times, r, x] i n).realize (Sum.elim e v)) =
      ![(D n).realize (Sum.elim e v), (z₀ n).realize (Sum.elim e v),
        (z₁ n).realize (Sum.elim e v), (plus n).realize (Sum.elim e v),
        (times n).realize (Sum.elim e v), (r n).realize (Sum.elim e v),
        (x n).realize (Sum.elim e v)] := by funext i; fin_cases i <;> rfl
  rw [ht]
  have he : e = (default : Empty → ZFSet.{0}) := Subsingleton.elim _ _
  rw [he]
  exact rowTruthFormula_realize _ _ _ _ _ _ _

end

end Scotts.Arithmetic.RowPredicates
end Mod_Scotts_Arithmetic_RowPredicates


