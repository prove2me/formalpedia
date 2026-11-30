-- Prove2me | Definitions.hex_24.hex_fe.Def_definable_saturated_scotts_10
-- name    : definable_saturated_scotts_10
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:13:03.363758+00:00
-- url     : https://prove2.me/theorems/24fe7027-9906-5fbd-9764-cb61c279aec4
-- title:
--   Definable saturated arithmetic: forcing and category library (part 10)
-- statement:
--   Part 10 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Arithmetic.SetCodes, Scotts.FOL.RankLevels, Scotts.Forcing.SyntaxGrounding, Scotts.Cohen.OpenReading, Scotts.Cohen.SupportedHomomorphisms, Scotts.Cohen.FactorImages, Scotts.Forcing.DefinableSmallFamilies, Scotts.Forcing.EvaluationGraphs, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_63.hex_9d.Def_definable_saturated_scotts_09
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Logic.Equiv.Set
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

section Mod_Scotts_Arithmetic_SetCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Set codes for arithmetic structures

An arithmetic structure is recorded by five actual sets: its domain, its
two constants, and the graphs of its two binary operations. A concrete
first-order set-theoretic formula recognizes these codes. Decoding gives
Mathlib's actual arithmetic-language structure, and each decoded operation
is proved faithful to its set graph.

These semantic bridges are proved for standard `ZFSet`. They do not by
themselves establish saturation in an arbitrary or Boolean-valued model
of ZFC, nor assert that an external ultrapower remains saturated there.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.Arithmetic.SetCodes

universe u

noncomputable section

/-- A graph entry for a binary operation is `((x,y),z)`. -/
def triple (x y z : ZFSet.{u}) : ZFSet.{u} := ZFSet.pair (ZFSet.pair x y) z

theorem triple_inj {x y z x' y' z' : ZFSet.{u}} :
    triple x y z = triple x' y' z' ↔ x = x' ∧ y = y' ∧ z = z' := by
  simp only [triple, ZFSet.pair_inj, and_assoc]

/-- Exactly the graph of a total binary operation on `D`, with no extraneous
elements and uniqueness among all possible set values. -/
def BinaryOperation (D f : ZFSet.{u}) : Prop :=
  (∀ x ∈ D, ∀ y ∈ D, ∃ z ∈ D, triple x y z ∈ f ∧
    ∀ z', triple x y z' ∈ f → z' = z) ∧
  (∀ t ∈ f, ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D, t = triple x y z)

/-- The validity conditions on the five sets coding an arithmetic structure. -/
def Valid (D zero one add mul : ZFSet.{u}) : Prop :=
  zero ∈ D ∧ one ∈ D ∧ BinaryOperation D add ∧ BinaryOperation D mul

section FirstOrderCode

open Erdos501.FOL

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl

@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl

/-- Exact semantics of the concrete set-theoretic validity formula. -/
theorem validFormula_realize_iff (D zero one add mul : ZFSet.{0}) :
    validFormula.Realize default ![D, zero, one, add, mul] ↔ Valid D zero one add mul := by
  simp [validFormula, binaryOperationF, andsF, allIn, exIn, allF, exF,
    andF, impF, memF, eqF, varT, pairT, BoundedFormula.Realize,
    BoundedFormula.realize_inf, Relations.boundedFormula₂, Relations.boundedFormula,
    Term.bdEqual, Term.realize, Valid, BinaryOperation, triple]

end FirstOrderCode

/-- A validated tuple of actual sets coding an arithmetic structure. -/
structure Code where
  domain : ZFSet.{u}
  zero : ZFSet.{u}
  one : ZFSet.{u}
  add : ZFSet.{u}
  mul : ZFSet.{u}
  valid : Valid domain zero one add mul

namespace BinaryOperation

variable {D f : ZFSet.{u}} (h : BinaryOperation D f)

/-- Decode the unique output specified by the operation graph. -/
def eval (x y : D) : D :=
  ⟨Classical.choose (h.1 x.val x.property y.val y.property),
    (Classical.choose_spec (h.1 x.val x.property y.val y.property)).1⟩

theorem eval_mem (x y : D) : triple x.val y.val (h.eval x y).val ∈ f :=
  (Classical.choose_spec (h.1 x.val x.property y.val y.property)).2.1

theorem graph_iff (x y : D) (z : ZFSet.{u}) :
    triple x.val y.val z ∈ f ↔ z = (h.eval x y).val := by
  constructor
  · exact (Classical.choose_spec (h.1 x.val x.property y.val y.property)).2.2 z
  · rintro rfl
    exact h.eval_mem x y

end BinaryOperation

namespace Code

def zeroElement (c : Code.{u}) : c.domain := ⟨c.zero, c.valid.1⟩
def oneElement (c : Code.{u}) : c.domain := ⟨c.one, c.valid.2.1⟩
def addition (c : Code.{u}) : c.domain → c.domain → c.domain := c.valid.2.2.1.eval
def multiplication (c : Code.{u}) : c.domain → c.domain → c.domain := c.valid.2.2.2.eval

/-- Decoding interprets the actual arithmetic symbols by the two named
constants and the uniquely determined graph values. -/
@[instance_reducible]
def decodedStructure (c : Code.{u}) : language.Structure c.domain where
  funMap := fun f xs => match f with
    | .inl .zero => c.zeroElement
    | .inl .one => c.oneElement
    | .inl .add => c.addition (xs 0) (xs 1)
    | .inr .mul => c.multiplication (xs 0) (xs 1)
  RelMap := fun r _ => match r with
    | .inl r => nomatch r
    | .inr r => nomatch r

theorem addition_graph_iff (c : Code.{u}) (x y : c.domain) (z : ZFSet.{u}) :
    triple x.val y.val z ∈ c.add ↔ z = (c.addition x y).val :=
  c.valid.2.2.1.graph_iff x y z

theorem multiplication_graph_iff (c : Code.{u}) (x y : c.domain) (z : ZFSet.{u}) :
    triple x.val y.val z ∈ c.mul ↔ z = (c.multiplication x y).val :=
  c.valid.2.2.2.graph_iff x y z

end Code

/-- Every operation on the members of a set has an actual set graph. -/
def operationGraph {D : ZFSet.{u}} (f : D → D → D) : ZFSet.{u} :=
  ZFSet.range fun xy : D × D => triple xy.1.val xy.2.val (f xy.1 xy.2).val

theorem mem_operationGraph_iff {D : ZFSet.{u}} (f : D → D → D)
    (x y : D) (z : ZFSet.{u}) :
    triple x.val y.val z ∈ operationGraph f ↔ z = (f x y).val := by
  constructor
  · intro hz
    obtain ⟨⟨x', y'⟩, h⟩ := ZFSet.mem_range.mp hz
    obtain ⟨hx, hy, hz⟩ := triple_inj.mp h
    have hx' : x' = x := Subtype.ext hx
    have hy' : y' = y := Subtype.ext hy
    subst x'
    subst y'
    exact hz.symm
  · rintro rfl
    exact ZFSet.mem_range_self (f := fun xy : D × D =>
      triple xy.1.val xy.2.val (f xy.1 xy.2).val) (x, y)

theorem operationGraph_valid {D : ZFSet.{u}} (f : D → D → D) :
    BinaryOperation D (operationGraph f) := by
  constructor
  · intro x hx y hy
    let a : D := ⟨x, hx⟩
    let b : D := ⟨y, hy⟩
    refine ⟨(f a b).val, (f a b).property,
      (mem_operationGraph_iff f a b _).mpr rfl, ?_⟩
    exact fun z hz => (mem_operationGraph_iff f a b z).mp hz
  · intro t ht
    obtain ⟨⟨x, y⟩, rfl⟩ := ZFSet.mem_range.mp ht
    exact ⟨x.val, x.property, y.val, y.property, (f x y).val, (f x y).property, rfl⟩

@[simp] theorem eval_operationGraph {D : ZFSet.{u}} (f : D → D → D) (x y : D) :
    (operationGraph_valid f).eval x y = f x y := by
  apply Subtype.ext
  exact (mem_operationGraph_iff f x y _).mp ((operationGraph_valid f).eval_mem x y)

/-- Encode any actual arithmetic-language structure whose domain is the
members of a set. No arithmetic axioms are required for this coding step. -/
def encode (D : ZFSet.{u}) [language.Structure D] : Code.{u} where
  domain := D
  zero := (Structure.funMap (L := language) (M := D) (.inl .zero) Fin.elim0).val
  one := (Structure.funMap (L := language) (M := D) (.inl .one) Fin.elim0).val
  add := operationGraph fun x y => Structure.funMap (L := language) (.inl .add) ![x, y]
  mul := operationGraph fun x y => Structure.funMap (L := language) (.inr .mul) ![x, y]
  valid := ⟨Subtype.property _, Subtype.property _, operationGraph_valid _, operationGraph_valid _⟩

/-- Encoding and decoding recover the original interpretations of every
arithmetic symbol, hence the actual structure, exactly. -/
theorem decodedStructure_encode (D : ZFSet.{u}) [s : language.Structure D] :
    (encode D).decodedStructure = s := by
  apply Structure.ext
  · funext n f xs
    cases f with
    | inl f =>
      cases f with
      | zero =>
        have hv : (Fin.elim0 : Fin 0 → D) = xs := Subsingleton.elim _ _
        change @Structure.funMap language D s 0 (.inl .zero) Fin.elim0 =
          @Structure.funMap language D s 0 (.inl .zero) xs
        exact congrArg (@Structure.funMap language D s 0 (.inl .zero)) hv
      | one =>
        have hv : (Fin.elim0 : Fin 0 → D) = xs := Subsingleton.elim _ _
        change @Structure.funMap language D s 0 (.inl .one) Fin.elim0 =
          @Structure.funMap language D s 0 (.inl .one) xs
        exact congrArg (@Structure.funMap language D s 0 (.inl .one)) hv
      | add =>
        have hv : ![xs 0, xs 1] = xs := by ext i; fin_cases i <;> rfl
        change (operationGraph_valid (fun x y : D =>
          @Structure.funMap language D s 2 (.inl .add) ![x, y])).eval (xs 0) (xs 1) =
          @Structure.funMap language D s 2 (.inl .add) xs
        exact (eval_operationGraph (fun x y : D =>
          @Structure.funMap language D s 2 (.inl .add) ![x, y]) (xs 0) (xs 1)).trans
          (congrArg (@Structure.funMap language D s 2 (.inl .add)) hv)
    | inr f =>
      cases f with
      | mul =>
        have hv : ![xs 0, xs 1] = xs := by ext i; fin_cases i <;> rfl
        change (operationGraph_valid (fun x y : D =>
          @Structure.funMap language D s 2 (.inr .mul) ![x, y])).eval (xs 0) (xs 1) =
          @Structure.funMap language D s 2 (.inr .mul) xs
        exact (eval_operationGraph (fun x y : D =>
          @Structure.funMap language D s 2 (.inr .mul) ![x, y]) (xs 0) (xs 1)).trans
          (congrArg (@Structure.funMap language D s 2 (.inr .mul)) hv)
  · funext n r xs
    cases r with
    | inl r => exact Empty.elim r
    | inr r => exact Empty.elim r

/-- Full first-order satisfaction agrees after encoding and decoding;
this is not limited to atomic formulas. -/
theorem formula_realize_encode {D : ZFSet.{u}} [s : language.Structure D]
    {α : Type*} (φ : language.Formula α) (v : α → D) :
    @Formula.Realize language D (encode D).decodedStructure α φ v ↔ φ.Realize v := by
  rw [decodedStructure_encode D]

/-- Use a well-order to label an arbitrary small type by distinct actual
ordinals. This supplies a set carrier rather than assuming one. -/
def elementLabel {M : Type u} (m : M) : ZFSet.{u} :=
  (Ordinal.typein WellOrderingRel m).toZFSet

theorem elementLabel_injective {M : Type u} :
    Function.Injective (elementLabel : M → ZFSet.{u}) :=
  Ordinal.toZFSet_injective.comp (Ordinal.typein_injective WellOrderingRel)

def setCarrier (M : Type u) : ZFSet.{u} := ZFSet.range (elementLabel : M → ZFSet.{u})

/-- A genuine equivalence between the original type and members of its
set carrier. -/
def setCarrierEquiv (M : Type u) : M ≃ setCarrier M :=
  Equiv.ofBijective (fun m => ⟨elementLabel m, ZFSet.mem_range_self m⟩) (by
    constructor
    · intro a b h
      exact elementLabel_injective (congrArg Subtype.val h)
    · intro x
      obtain ⟨m, hm⟩ := ZFSet.mem_range.mp x.property
      exact ⟨m, Subtype.ext hm⟩)

/-- Every small arithmetic structure has an actual set code whose decoded
structure is isomorphic to the original one. This supplies, rather than
assumes, a set presentation. -/
theorem exists_setCode_equiv (M : Type u) [s : language.Structure M] :
    ∃ c : Code.{u},
      Nonempty (@Language.Equiv language M c.domain s c.decodedStructure) := by
  let e := setCarrierEquiv M
  let := e.inducedStructure (L := language)
  refine ⟨encode (setCarrier M), ?_⟩
  rw [decodedStructure_encode]
  exact ⟨e.inducedStructureEquiv⟩

/-- The external saturated extension can be given an actual set presentation,
with set cardinality aleph one. This is a semantic set-code theorem, not yet
a claim about satisfaction of a saturation sentence inside arbitrary ZFC models. -/
theorem exists_saturated_setCode_aleph_one
    (hCH : Cardinal.continuum.{0} = Cardinal.aleph 1) :
    ∃ c : Code.{0},
      letI := c.decodedStructure
      Nonempty (ℕ ↪ₑ[language] c.domain) ∧
      Scotts.ModelTheory.CountablySaturated language c.domain ∧
      c.domain.card = Cardinal.aleph 1 ∧
      standardSystem c.domain arithmeticDigitFormula = Set.univ := by
  let M := Scotts.ModelTheory.CountableUltrapower ℕ
  let e : ℕ ↪ₑ[language] M := Scotts.ModelTheory.CountableUltrapower.diagonal
  have hM : Scotts.ModelTheory.CountablySaturated language M :=
    Scotts.ModelTheory.CountableUltrapower.countablySaturated
  have hcard : Cardinal.mk M = Cardinal.aleph 1 :=
    Scotts.ModelTheory.CountableUltrapower.cardinal_eq_aleph_one (L := language) hCH
  obtain ⟨c, ⟨j⟩⟩ := exists_setCode_equiv M
  let := c.decodedStructure
  have hs : Scotts.ModelTheory.CountablySaturated language c.domain := hM.of_equiv j
  let ec : ℕ ↪ₑ[language] c.domain := j.toElementaryEmbedding.comp e
  refine ⟨c, ⟨ec⟩, hs, ?_, full_arithmetic_standardSystem_of_countablySaturated ec hs⟩
  apply Cardinal.lift_inj.{0, 1}.mp
  calc
    Cardinal.lift.{1} c.domain.card = Cardinal.mk c.domain :=
      ZFSet.cardinalMk_coe_sort.symm
    _ = Cardinal.lift.{1} (Cardinal.mk M) := by
      simpa only [Cardinal.lift_id'] using j.toEquiv.lift_cardinal_eq.symm
    _ = Cardinal.lift.{1} (Cardinal.aleph 1) := congrArg Cardinal.lift hcard

end

end Scotts.Arithmetic.SetCodes
end Mod_Scotts_Arithmetic_SetCodes

section Mod_Scotts_FOL_RankLevels
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A concrete first-order definition of rank segments, with semantic verification. -/

open FirstOrder FirstOrder.Language Erdos501.FOL

namespace Scotts.FOL.RankLevels

open Scotts.SetTheory.RankGraphs

@[simp] private theorem std_pair (v : Fin 2 → ZFSet.{0}) :
    Structure.funMap (L := L) Func.pair v = ZFSet.pair (v 0) (v 1) := rfl

@[simp] private theorem std_mem (v : Fin 2 → ZFSet.{0}) :
    Structure.RelMap (L := L) Rel.mem v ↔ v 0 ∈ v 1 := Iff.rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem rankHierarchyFormula_realize_iff (θ h : ZFSet.{0}) :
    rankHierarchyFormula.Realize default ![θ, h] ↔ IsRankHierarchy θ h := by
  simp [rankHierarchyFormula, rankHierarchyF, inSuccessorF, appF, subsetF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, memF, eqF,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, Relations.boundedFormula₂, Relations.boundedFormula,
    Term.bdEqual, Term.realize, varT, pairT,
    IsRankHierarchy, ZFSet.mem_insert_iff, or_comm]
  simp only [← not_exists, ← or_iff_not_imp_left, ZFSet.subset_def]
  simp

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem rankLevelFormula_realize_iff (θ V : ZFSet.{0}) :
    rankLevelFormula.Realize default ![θ, V] ↔
      ∃ h, IsRankHierarchy θ h ∧ ZFSet.pair θ V ∈ h := by
  simp [rankLevelFormula, rankLevelF, rankHierarchyF, inSuccessorF, appF, subsetF,
    allIn, exIn, allF, exF, andF, orF, impF, iffF, memF, eqF,
    BoundedFormula.Realize, BoundedFormula.realize_inf, BoundedFormula.realize_sup,
    BoundedFormula.realize_iff, Relations.boundedFormula₂, Relations.boundedFormula,
    Term.bdEqual, Term.realize, varT, pairT,
    IsRankHierarchy, ZFSet.mem_insert_iff, or_comm]
  simp only [← not_exists, ← or_iff_not_imp_left, ZFSet.subset_def]

/-- This concrete set-theoretic formula defines precisely `V_θ` on ordinal input. -/
theorem rankLevelFormula_defines_vonNeumann (θ : Ordinal.{0}) (V : ZFSet.{0}) :
    rankLevelFormula.Realize default ![θ.toZFSet, V] ↔ V = ZFSet.vonNeumann θ :=
  (rankLevelFormula_realize_iff _ _).trans (rank_level_iff θ V)

end Scotts.FOL.RankLevels
end Mod_Scotts_FOL_RankLevels

section Mod_Scotts_Forcing_SyntaxGrounding
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual Boolean grounding of finite formula trees

The syntax predicate quantifies over all constructor-closed sets.  Its ground
catalogue is a check name.  In particular its powerset-based tags must first be
shown equal to their ground check names; this uses the finite-set theorem, not
an invalid general commutation of check names with powersets.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.SyntaxGrounding

open Scotts.SetTheory.FormulaTrees
open Scotts.SetTheory.SatisfactionCodes
open Scotts.SetTheory.AssignmentGraphs
open FiniteCheck

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Ground representatives of the five finite rank tags. -/
def tagP : ℕ → PSet
  | 0 => ∅
  | n + 1 => PSet.powerset (tagP n)

instance tagP_finite (n : ℕ) : Finite (tagP n).Type := by
  induction n with
  | zero => change Finite PEmpty; infer_instance
  | succ n ih => change Finite (Set (tagP n).Type); infer_instance

theorem tagP_mk (n : ℕ) : ZFSet.mk (tagP n) = (tag n : ZFSet) := by
  induction n with
  | zero => simp [tagP, tag]; rfl
  | succ n ih =>
    change ZFSet.powerset (ZFSet.mk (tagP n)) = tag (n + 1)
    rw [ih]
    simp [tag, Nat.cast_add, ZFSet.vonNeumann_add_one]

noncomputable def tagB : ℕ → bSet β
  | 0 => ∅
  | n + 1 => bv_powerset (tagB n)

theorem tagB_check (n : ℕ) : (⊤ : β) ≤ tagB n =ᴮ check (tagP n) := by
  induction n with
  | zero => simp only [tagB, tagP, check_empty_eq_empty]; exact bv_refl
  | succ n ih => exact bv_trans (bv_powerset_congr ih) (powerset_check (tagP n))

/-- Literal ground set codes for the already verified finite syntax trees. -/
def codeP : Tree → PSet
  | .falsum => PSet.pSet_pair (tagP 0) ∅
  | .equal i j => PSet.pSet_pair (tagP 1) (PSet.pSet_pair (PSet.ofNat i) (PSet.ofNat j))
  | .mem i j => PSet.pSet_pair (tagP 2) (PSet.pSet_pair (PSet.ofNat i) (PSet.ofNat j))
  | .imp p q => PSet.pSet_pair (tagP 3) (PSet.pSet_pair (codeP p) (codeP q))
  | .all p => PSet.pSet_pair (tagP 4) (codeP p)

theorem codeP_mk (p : Tree) : ZFSet.mk (codeP p) = p.code := by
  induction p <;> simp_all only [codeP, Tree.code, PSet.pSet_pair_sound,
    tagP_mk, ← natSet_eq_mk_ofNat]
  rfl

theorem check_codeP (p : Tree) :
    (⊤ : β) ≤ check (codeP p) =ᴮ check p.code.out :=
  check_bv_eq (ZFSet.exact ((codeP_mk p).trans (ZFSet.mk_out p.code).symm))

def catalogue : PSet := .mk Tree codeP

noncomputable def botB : bSet β := pair (tagB 0) ∅
noncomputable def binaryB (k : ℕ) (x y : bSet β) : bSet β := pair (tagB k) (pair x y)
noncomputable def allB (x : bSet β) : bSet β := pair (tagB 4) x

private theorem binaryB_check (k : ℕ) (x y : PSet) :
    (⊤ : β) ≤ binaryB k (check x) (check y) =ᴮ
      check (PSet.pSet_pair (tagP k) (PSet.pSet_pair x y)) :=
  bv_trans (pair_congr (tagB_check k) (bv_symm check_pset_pair)) (bv_symm check_pset_pair)

private theorem allB_check (x : PSet) :
    (⊤ : β) ≤ allB (check x) =ᴮ check (PSet.pSet_pair (tagP 4) x) :=
  bv_trans (pair_congr (tagB_check 4) bv_refl) (bv_symm check_pset_pair)

private theorem botB_check : (⊤ : β) ≤ botB =ᴮ check (codeP .falsum) := by
  exact bv_trans (pair_congr (tagB_check 0)
    (show (⊤ : β) ≤ (∅ : bSet β) =ᴮ check (∅ : PSet) by
      rw [check_empty_eq_empty]; exact bv_refl)) (bv_symm check_pset_pair)

/-- The explicit Boolean value of the five constructor-closure clauses. -/
noncomputable def closedValue (D : bSet β) : β :=
  (botB ∈ᴮ D) ⊓
  (⨅ i : bSet β, imp (i ∈ᴮ omega) (⨅ j : bSet β, imp (j ∈ᴮ omega) (binaryB 1 i j ∈ᴮ D))) ⊓
  (⨅ i : bSet β, imp (i ∈ᴮ omega) (⨅ j : bSet β, imp (j ∈ᴮ omega) (binaryB 2 i j ∈ᴮ D))) ⊓
  (⨅ p : bSet β, imp (p ∈ᴮ D) (⨅ q : bSet β, imp (q ∈ᴮ D) (binaryB 3 p q ∈ᴮ D))) ⊓
  (⨅ p : bSet β, imp (p ∈ᴮ D) (allB p ∈ᴮ D))

/-- Least-constructor-closed-set recognition, in actual Boolean semantics. -/
noncomputable def treeValue (x : bSet β) : β :=
  ⨅ D : bSet β, imp (closedValue D) (x ∈ᴮ D)

private theorem binary_check_closed (a b c : PSet) (f : bSet β → bSet β → bSet β)
    (hc : ∀ {Γ x x' y y'}, Γ ≤ x =ᴮ x' → Γ ≤ y =ᴮ y' → Γ ≤ f x y =ᴮ f x' y')
    (hf : ∀ (i : a.Type) (j : b.Type), (⊤ : β) ≤ f (check (a.Func i)) (check (b.Func j)) ∈ᴮ check c) :
    (⊤ : β) ≤ ⨅ x : bSet β, imp (x ∈ᴮ check a)
      (⨅ y : bSet β, imp (y ∈ᴮ check b) (f x y ∈ᴮ check c)) := by
  apply le_iInf; intro x; rw [← deduction]
  apply le_iInf; intro y; rw [← deduction]
  apply le_of_locally_le
  intro Γ hΓ hΓle
  obtain ⟨i, Δ, hΔ, hΔΓ, hx⟩ := eq_check_of_mem_check hΓ (hΓle.trans (inf_le_left.trans inf_le_right))
  obtain ⟨j, Θ, hΘ, hΘΔ, hy⟩ := eq_check_of_mem_check hΔ (hΔΓ.trans (hΓle.trans inf_le_right))
  exact ⟨Θ, hΘ, hΘΔ.trans hΔΓ, subst_congr_mem_left'
    (bv_symm (hc (hΘΔ.trans hx) hy)) (le_top.trans (hf i j))⟩

private theorem unary_check_closed (a c : PSet) (f : bSet β → bSet β)
    (hc : ∀ {Γ x x'}, Γ ≤ x =ᴮ x' → Γ ≤ f x =ᴮ f x')
    (hf : ∀ i : a.Type, (⊤ : β) ≤ f (check (a.Func i)) ∈ᴮ check c) :
    (⊤ : β) ≤ ⨅ x : bSet β, imp (x ∈ᴮ check a) (f x ∈ᴮ check c) := by
  apply le_iInf; intro x; rw [← deduction]
  apply le_of_locally_le
  intro Γ hΓ hΓle
  obtain ⟨i, Δ, hΔ, hΔΓ, hx⟩ := eq_check_of_mem_check hΓ (hΓle.trans inf_le_right)
  exact ⟨Δ, hΔ, hΔΓ, subst_congr_mem_left' (bv_symm (hc hx)) (le_top.trans (hf i))⟩

theorem catalogue_closed : (⊤ : β) ≤ closedValue (check catalogue) := by
  refine le_inf (le_inf (le_inf (le_inf ?_ ?_) ?_) ?_) ?_
  · exact subst_congr_mem_left' (bv_symm botB_check)
      (mem_check_of_mem (x := catalogue) (i := Tree.falsum))
  · apply binary_check_closed PSet.omega PSet.omega catalogue (binaryB 1)
      (fun hx hy => pair_congr bv_refl (pair_congr hx hy))
    intro i j
    exact subst_congr_mem_left' (bv_symm (binaryB_check 1 _ _))
      (mem_check_of_mem (x := catalogue) (i := Tree.equal i.down j.down))
  · apply binary_check_closed PSet.omega PSet.omega catalogue (binaryB 2)
      (fun hx hy => pair_congr bv_refl (pair_congr hx hy))
    intro i j
    exact subst_congr_mem_left' (bv_symm (binaryB_check 2 _ _))
      (mem_check_of_mem (x := catalogue) (i := Tree.mem i.down j.down))
  · apply binary_check_closed catalogue catalogue catalogue (binaryB 3)
      (fun hx hy => pair_congr bv_refl (pair_congr hx hy))
    intro p q
    exact subst_congr_mem_left' (bv_symm (binaryB_check 3 _ _))
      (mem_check_of_mem (x := catalogue) (i := Tree.imp p q))
  · apply unary_check_closed catalogue catalogue allB (fun hx => pair_congr bv_refl hx)
    intro p
    exact subst_congr_mem_left' (bv_symm (allB_check _))
      (mem_check_of_mem (x := catalogue) (i := Tree.all p))

private theorem apply_binary_clause {Γ : β} {D A : bSet β} {k : ℕ}
    (h : Γ ≤ ⨅ x : bSet β, imp (x ∈ᴮ A)
      (⨅ y : bSet β, imp (y ∈ᴮ A) (binaryB k x y ∈ᴮ D)))
    {x y : bSet β} (hx : Γ ≤ x ∈ᴮ A) (hy : Γ ≤ y ∈ᴮ A) :
    Γ ≤ binaryB k x y ∈ᴮ D :=
  (le_inf (((le_inf (h.trans (iInf_le _ x)) hx).trans bv_imp_elim).trans
    (iInf_le _ y)) hy).trans bv_imp_elim

/-- Every genuine ground tree belongs to each Boolean constructor-closed set. -/
theorem code_mem_of_closed (D : bSet β) (p : Tree) :
    closedValue D ≤ check (codeP p) ∈ᴮ D := by
  induction p with
  | falsum =>
    exact subst_congr_mem_left' (le_top.trans botB_check)
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  | equal i j =>
    apply subst_congr_mem_left' (le_top.trans (binaryB_check 1 (PSet.ofNat i) (PSet.ofNat j)))
    exact apply_binary_clause
      (inf_le_left.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up i))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up j))
  | mem i j =>
    apply subst_congr_mem_left' (le_top.trans (binaryB_check 2 (PSet.ofNat i) (PSet.ofNat j)))
    exact apply_binary_clause (inf_le_left.trans (inf_le_left.trans inf_le_right))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up i))
      (mem_check_of_mem (x := PSet.omega) (i := ULift.up j))
  | imp p q hp hq =>
    apply subst_congr_mem_left' (le_top.trans (binaryB_check 3 (codeP p) (codeP q)))
    exact apply_binary_clause (inf_le_left.trans inf_le_right) hp hq
  | all p hp =>
    apply subst_congr_mem_left' (le_top.trans (allB_check (codeP p)))
    exact (le_inf (inf_le_right.trans (iInf_le _ (check (codeP p)))) hp).trans bv_imp_elim

theorem treeValue_eq_mem_catalogue (x : bSet β) : treeValue x = x ∈ᴮ check catalogue := by
  apply le_antisymm
  · exact (le_inf (iInf_le _ (check catalogue)) (le_top.trans catalogue_closed)).trans bv_imp_elim
  · have hm : (x ∈ᴮ (check catalogue : bSet β)) = ⨆ p : Tree, x =ᴮ check (codeP p) := by
      rw [check_unfold]
      change (⨆ p : Tree, ⊤ ⊓ x =ᴮ check (codeP p)) = _
      simp only [top_inf_eq]
    rw [hm]
    apply iSup_le
    intro p
    apply le_iInf
    intro D
    rw [← deduction]
    exact subst_congr_mem_left' (bv_symm inf_le_left) (inf_le_right.trans (code_mem_of_closed D p))

/-- Exact truth value: an internally recognized code is locally a genuine ground tree. -/
theorem treeValue_eq_iSup (x : bSet β) : treeValue x = ⨆ p : Tree, x =ᴮ check (codeP p) := by
  rw [treeValue_eq_mem_catalogue, check_unfold]
  change (⨆ p : Tree, ⊤ ⊓ x =ᴮ check (codeP p)) = _
  simp only [top_inf_eq]

theorem exists_local_ground_tree (x : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hx : Γ ≤ treeValue x) :
    ∃ (p : Tree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ x =ᴮ check (codeP p) := by
  obtain ⟨p, Δ, hΔ, hle, he⟩ :=
    eq_check_of_mem_check hΓ (hx.trans_eq (treeValue_eq_mem_catalogue x))
  exact ⟨p, Δ, hΔ, hle, he⟩

section Formula

open Fol Erdos501.FOL Scotts.FOL.Satisfaction

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Literal translated syntax, evaluated in `V β`; this is not a transfer from `ZFSet`. -/
theorem treeCodeFormula_realize (x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x .nil)
      (tr treeCodeFormula) .nil = treeValue x := by
  simp only [treeCodeFormula, treeCodeF, constructorClosedF, andsF, andF, allIn,
    allF, impF, memF, botT, equalT, memT, impT, allT, tagT, powT, pairT, empT, omT,
    varT, tr_inf, tr, trT, FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall]
  change (⨅ D : bSet β, imp _ (x ∈ᴮ D)) = _
  congr 1
  funext D
  congr 1
  simp only [closedValue, botB, binaryB, allB, tagB, inf_assoc]
  rfl

theorem treeCodeFormula_eq_iSup (x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x .nil)
      (tr treeCodeFormula) .nil = ⨆ p : Tree, x =ᴮ check (codeP p) :=
  (treeCodeFormula_realize x).trans (treeValue_eq_iSup x)

/-- The same equality, stated using the established `Tree.code` rather than its representative. -/
theorem treeCodeFormula_eq_iSup_code (x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x .nil)
      (tr treeCodeFormula) .nil = ⨆ p : Tree, x =ᴮ check p.code.out := by
  rw [treeCodeFormula_eq_iSup]
  apply iSup_congr
  intro p
  exact le_antisymm (bv_trans le_rfl (le_top.trans (check_codeP p)))
    (bv_trans le_rfl (le_top.trans (bv_symm (check_codeP p))))

/-- Genuine local extraction directly from the actual first-order syntax predicate. -/
theorem exists_local_tree_of_formula (x : bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hx : Γ ≤ boolean_realize_bounded_formula (S := V β) (.cons x .nil)
      (tr treeCodeFormula) .nil) :
    ∃ (p : Tree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ x =ᴮ check p.code.out := by
  obtain ⟨p, Δ, hΔ, hle, he⟩ := exists_local_ground_tree x hΓ
    (hx.trans_eq (treeCodeFormula_realize x))
  exact ⟨p, Δ, hΔ, hle, bv_trans he (le_top.trans (check_codeP p))⟩

end Formula

end Scotts.Forcing.SyntaxGrounding
end Mod_Scotts_Forcing_SyntaxGrounding

section Mod_Scotts_Cohen_OpenReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Ground codes for open subsets of Cantor space, interpreted at actual new
Boolean-valued reals. The code stores finite positive and negative patterns;
it is not the check name of the ground set of old points. -/

namespace Scotts.Cohen.OpenReading

open bSet Lattice
open scoped Flypitch

noncomputable def finiteCode (s : Finset ℕ) : PSet :=
  .mk {n : ℕ // n ∈ s} (fun n => PSet.ofNat n.val)

noncomputable def conditionCode (p : Condition ℕ) : PSet :=
  PSet.pSet_pair (finiteCode p.positive) (finiteCode p.negative)

noncomputable def openCode (b : Algebra ℕ) : PSet :=
  .mk {p : Condition ℕ // p.value ≤ b} (fun p => conditionCode p.val)

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def patternValue (A B r : bSet β) : β :=
  (A ⊆ᴮ r) ⊓ ⨅ n : bSet β, imp (n ∈ᴮ B) (n ∈ᴮ r)ᶜ

noncomputable def openValue (O r : bSet β) : β :=
  ⨆ A : bSet β, ⨆ B : bSet β, (pair A B ∈ᴮ O) ⊓ patternValue A B r

theorem patternValue_ext_left (B r : bSet β) : B_ext (fun A => patternValue A B r) :=
  B_ext_inf B_ext_subset_left B_ext_const

theorem patternValue_ext_right (A r : bSet β) : B_ext (fun B => patternValue A B r) :=
  B_ext_inf B_ext_const (B_ext_iInf (h := fun _ =>
    B_ext_imp (h₁ := B_ext_mem_right) (h₂ := B_ext_const)))

theorem patternValue_check (p : Condition ℕ) (r : bSet β) :
    patternValue (check (finiteCode p.positive)) (check (finiteCode p.negative)) r =
      (⨅ n : p.positive, nameBits r n.val) ⊓
        (⨅ n : p.negative, (nameBits r n.val)ᶜ) := by
  unfold patternValue
  rw [← bounded_forall (h_congr := B_ext_neg (h := B_ext_mem_left))]
  simp only [finiteCode, check, bSet.subset, bSet.bval, bSet.func, imp, compl_top, bot_sup_eq]
  rfl

/-- The internal existential formula reads the whole coded open set as the
join of the truth values of its finite patterns. -/
theorem openValue_check (b : Algebra ℕ) (r : bSet β) :
    openValue (check (openCode b)) r =
      ⨆ p : {p : Condition ℕ // p.value ≤ b},
        patternValue (check (finiteCode p.val.positive)) (check (finiteCode p.val.negative)) r := by
  apply le_antisymm
  · apply iSup_le
    intro A
    apply iSup_le
    intro B
    rw [check_unfold, mem_unfold, iSup_inf_eq]
    apply iSup_le
    intro p
    change ((⊤ : β) ⊓ (pair A B =ᴮ check (conditionCode p.val))) ⊓ patternValue A B r ≤ _
    rw [top_inf_eq]
    apply le_iSup_of_le p
    have he : (pair A B =ᴮ check (conditionCode p.val)) ⊓ patternValue A B r ≤
        pair A B =ᴮ pair (check (finiteCode p.val.positive)) (check (finiteCode p.val.negative)) :=
      bv_trans inf_le_left check_pset_pair
    obtain ⟨hA, hB⟩ := pair_eq_pair_iff.mp he
    have hp := (le_inf hA inf_le_right).trans (patternValue_ext_left B r A _)
    exact (le_inf hB hp).trans (patternValue_ext_right _ r B _)
  · apply iSup_le
    intro p
    apply le_iSup_of_le (check (finiteCode p.val.positive))
    apply le_iSup_of_le (check (finiteCode p.val.negative))
    apply le_inf _ le_rfl
    exact mem_congr check_pset_pair bv_refl
      (check_mem (PSet.func_mem (openCode b) p))

noncomputable def canonicalReal : bSet (Algebra ℕ) := realName coordinateBit

theorem patternValue_canonicalReal (p : Condition ℕ) :
    patternValue (check (finiteCode p.positive)) (check (finiteCode p.negative)) canonicalReal =
      p.value := by
  rw [patternValue_check]
  simp only [canonicalReal, nameBits_realName]
  exact p.value_eq_bits.symm

/-- Reading the ground open code at the actual newly added Cohen real has
exactly the specified Boolean truth value. -/
theorem openValue_canonicalReal (b : Algebra ℕ) :
    openValue (check (openCode b)) canonicalReal = b := by
  rw [openValue_check]
  simp only [patternValue_canonicalReal]
  exact (eq_iSup_conditions b).symm

section Formula

open Fol Erdos501.FOL FirstOrder FirstOrder.Language

def patternF (A B r : Tm) : Fm := andF (subsetF A r)
  (allIn B fun n => notF (memF (varT n) r))

def openF (O r : Tm) : Fm := exF fun A => exF fun B => andF
  (memF (pairT (varT A) (varT B)) O) (patternF (varT A) (varT B) r)

def openFormula : L.BoundedFormula Empty 2 := openF (varT 0) (varT 1) 2

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
theorem openFormula_realize (O r : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons r (.cons O .nil))
      (tr openFormula) .nil = openValue O r := by
  simp only [openFormula, openF, patternF, subsetF, allIn, allF, exF,
    andF, impF, notF, memF, varT, pairT, tr_inf, tr, trT,
    FirstOrder.Language.Relations.boundedFormula₂, FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos,
    Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term_pair', boolean_realize_bounded_term,
    DVec.nth, V_forall, imp_bot, compl_iInf, compl_compl]
  simp only [openValue, patternValue, subset_unfold']

/-- The reading theorem is for a concrete translated first-order formula, so
it applies internally to the new real rather than to ground points alone. -/
theorem openFormula_canonicalReal (b : Algebra ℕ) :
    boolean_realize_bounded_formula (S := V (Algebra ℕ))
      (.cons canonicalReal (.cons (check (openCode b)) .nil)) (tr openFormula) .nil = b := by
  rw [openFormula_realize]
  exact openValue_canonicalReal b

/-- Every actual forcing truth value over one Cohen real has a ground open
code whose internal reading has precisely that value. Turning this into a
category reading for a relation requires its varying-parameter semantics too. -/
theorem formula_has_open_reading {n : ℕ} (φ : bounded_formula L_ZFC n)
    (v : DVec (bSet (Algebra ℕ)) n) :
    ∃ O : PSet, boolean_realize_bounded_formula (S := V (Algebra ℕ)) v φ .nil =
      boolean_realize_bounded_formula (S := V (Algebra ℕ))
        (.cons canonicalReal (.cons (check O) .nil)) (tr openFormula) .nil := by
  exact ⟨openCode (boolean_realize_bounded_formula (S := V (Algebra ℕ)) v φ .nil),
    (openFormula_canonicalReal _).symm⟩

end Formula

end Scotts.Cohen.OpenReading
end Mod_Scotts_Cohen_OpenReading

section Mod_Scotts_Cohen_SupportedHomomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Factoring complete homomorphisms through actual coordinate algebras.
Both arbitrary joins and meets, and smaller coordinate supports, are preserved
in this factorization. -/

namespace Scotts.Cohen

open Set

universe u v
variable {I : Type u} {β : Type v} [CompleteLattice β]

noncomputable def supportedHomValue (s : Set I)
    (j : CompleteLatticeHom β (Algebra I)) (hj : ∀ b, Supports s (j b).val)
    (b : β) : Algebra s :=
  (coordinateFactorIso s).symm ⟨j b, hj b⟩

theorem coordinateEmbed_supportedHomValue (s : Set I)
    (j : CompleteLatticeHom β (Algebra I)) (hj : ∀ b, Supports s (j b).val) (b : β) :
    coordinateEmbed s (supportedHomValue s j hj b) = j b :=
  coordinateEmbed_factorIso_symm s _

noncomputable def supportedHom (s : Set I)
    (j : CompleteLatticeHom β (Algebra I)) (hj : ∀ b, Supports s (j b).val) :
    CompleteLatticeHom β (Algebra s) where
  toFun := supportedHomValue s j hj
  map_sSup' := by
    intro A
    apply coordinateHom_injective s
    change coordinateEmbed s _ = coordinateEmbed s _
    rw [coordinateEmbed_supportedHomValue, coordinateEmbed_sSup, Set.image_image]
    simp only [coordinateEmbed_supportedHomValue, map_sSup]
  map_sInf' := by
    intro A
    apply coordinateHom_injective s
    change coordinateEmbed s _ = coordinateEmbed s _
    rw [coordinateEmbed_supportedHomValue, coordinateEmbed_sInf, Set.image_image]
    simp only [coordinateEmbed_supportedHomValue, map_sInf]

@[simp] theorem coordinateEmbed_supportedHom (s : Set I)
    (j : CompleteLatticeHom β (Algebra I)) (hj : ∀ b, Supports s (j b).val) (b : β) :
    coordinateEmbed s (supportedHom s j hj b) = j b :=
  coordinateEmbed_supportedHomValue s j hj b

theorem supportedHom_injective (s : Set I)
    (j : CompleteLatticeHom β (Algebra I)) (hj : ∀ b, Supports s (j b).val)
    (hinj : Function.Injective j) : Function.Injective (supportedHom s j hj) := by
  intro a b hab
  apply hinj
  simpa only [coordinateEmbed_supportedHom] using congrArg (coordinateEmbed s) hab

theorem supportedHom_support (s t : Set I)
    (j : CompleteLatticeHom β (Algebra I)) (hj : ∀ b, Supports s (j b).val)
    (ht : ∀ b, Supports t (j b).val) (b : β) :
    Supports (Subtype.val ⁻¹' t : Set s) (supportedHom s j hj b).val := by
  classical
  intro x y hxy
  change coordinateSection s x ∈ (j b).val ↔ coordinateSection s y ∈ (j b).val
  apply ht b
  intro i hi
  by_cases his : i ∈ s
  · have hx := (congrFun (coordinateProjection_section s x) ⟨i, his⟩).to_iff
    have hy := (congrFun (coordinateProjection_section s y) ⟨i, his⟩).to_iff
    exact hx.trans ((hxy ⟨i, his⟩ hi).trans hy.symm)
  · change (if h : i ∈ s then x ⟨i, h⟩ else False) ↔
      (if h : i ∈ s then y ⟨i, h⟩ else False)
    simp only [his, dite_false]

end Scotts.Cohen
end Mod_Scotts_Cohen_SupportedHomomorphisms

section Mod_Scotts_Cohen_FactorImages
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Automorphic images of countable Cohen coordinate factors

The factor family used by the small-index argument includes automorphic images, not just
literal coordinate factors. Transporting the concrete extension theorem proves the full
factor-extension input for these presented factors.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u}

/-- Restrict an ambient order automorphism to an isomorphism onto the image of a subset. -/
noncomputable def imageOrderIso {α : Type*} [PartialOrder α] (g : α ≃o α) (C : Set α) :
    C ≃o g '' C where
  toFun a := ⟨g a.val, ⟨a.val, a.property, rfl⟩⟩
  invFun b := ⟨g.symm b.val, by
    obtain ⟨a, ha, heq⟩ := b.property
    rw [← heq, OrderIso.symm_apply_apply]
    exact ha⟩
  left_inv a := Subtype.ext (g.symm_apply_apply a.val)
  right_inv b := Subtype.ext (g.apply_symm_apply b.val)
  map_rel_iff' := by
    intro a b
    change g a.val ≤ g b.val ↔ a.val ≤ b.val
    exact g.le_iff_le

/-- A countable coordinate factor together with its actual ambient automorphic presentation. -/
structure PresentedFactor (I : Type u) where
  coordinates : Set I
  countable_coordinates : coordinates.Countable
  presentation : Algebra I ≃o Algebra I

namespace PresentedFactor

def carrier (C : PresentedFactor I) : Set (Algebra I) :=
  C.presentation '' coordinateFactor C.coordinates

noncomputable def coordinatePresentation (C : PresentedFactor I) :
    coordinateFactor C.coordinates ≃o C.carrier :=
  imageOrderIso C.presentation (coordinateFactor C.coordinates)

@[simp] theorem coordinatePresentation_val (C : PresentedFactor I)
    (a : coordinateFactor C.coordinates) :
    (C.coordinatePresentation a).val = C.presentation a.val := rfl

theorem presentation_symm_val (C : PresentedFactor I) (a : C.carrier) :
    C.presentation ((C.coordinatePresentation.symm a).val) = a.val :=
  congrArg Subtype.val (C.coordinatePresentation.apply_symm_apply a)

/-- The full factor-extension lemma: every complete isomorphism between automorphic images
of countable coordinate factors extends to an ambient Cohen automorphism. -/
theorem exists_extension [Uncountable I] (C D : PresentedFactor I)
    (σ : C.carrier ≃o D.carrier) :
    ∃ g : Algebra I ≃o Algebra I, ∀ a : C.carrier, g a.val = (σ a).val := by
  let σ₀ := C.coordinatePresentation.trans (σ.trans D.coordinatePresentation.symm)
  obtain ⟨g, hg⟩ := exists_countable_coordinateFactor_extension C.coordinates D.coordinates
    C.countable_coordinates D.countable_coordinates σ₀
  refine ⟨C.presentation.symm.trans (g.trans D.presentation), ?_⟩
  intro a
  let a₀ := C.coordinatePresentation.symm a
  have ha₀ : C.presentation.symm a.val = a₀.val := by
    rw [← C.presentation_symm_val a, OrderIso.symm_apply_apply]
  change D.presentation (g (C.presentation.symm a.val)) = (σ a).val
  rw [ha₀, hg a₀]
  change D.presentation ((D.coordinatePresentation.symm
    (σ (C.coordinatePresentation (C.coordinatePresentation.symm a)))).val) = (σ a).val
  rw [OrderIso.apply_symm_apply, D.presentation_symm_val]

/-- A countable family of presented factors has a common invariant coordinate enlargement.
Keeping each presentation invariant supplies a simultaneous coordinate presentation of the
original factor and its enlargement, not merely inclusion of their underlying sets. -/
theorem exists_countable_coordinate_enlargement {κ : Type*} [Countable κ]
    (C : κ → PresentedFactor I) (Γ : Set (Algebra I ≃o Algebra I)) (hΓ : Γ.Countable)
    (t : Set I) (ht : t.Countable) :
    ∃ s : Set I, s.Countable ∧ t ⊆ s ∧
      (∀ g ∈ Γ, g '' coordinateFactor s = coordinateFactor s) ∧
      ∀ i, (C i).coordinates ⊆ s ∧
        (C i).presentation '' coordinateFactor s = coordinateFactor s := by
  let Γ' := Γ ∪ Set.range (fun i => (C i).presentation)
  have hΓ' : Γ'.Countable := hΓ.union (Set.countable_range _)
  let t' := t ∪ ⋃ i, (C i).coordinates
  have ht' : t'.Countable := ht.union (Set.countable_iUnion fun i => (C i).countable_coordinates)
  obtain ⟨s, hs, hts, hinv⟩ := exists_countable_invariant_coordinateFactor Γ' hΓ' t' ht'
  refine ⟨s, hs, Set.Subset.trans Set.subset_union_left hts,
    fun g hg => hinv g (Or.inl hg), ?_⟩
  intro i
  constructor
  · intro j hj
    exact hts (Or.inr (Set.mem_iUnion.mpr ⟨i, hj⟩))
  · exact hinv (C i).presentation (Or.inr ⟨i, rfl⟩)

end PresentedFactor
end Scotts.Cohen
end Mod_Scotts_Cohen_FactorImages

section Mod_Scotts_Forcing_DefinableSmallFamilies
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# From literal internal smallness and definability to a member stabilizer bound

The cardinal-comparison formulas are Flypitch's existing `at_most_f` and
`injects_into_f`, interpreted in the actual structure `V β`. Their established
semantics and the maximum principle supply the external enumeration needed by
the family-code bound. Thus neither family invariance nor enumeration is a
separate hypothesis in the final theorem.
-/

open Fol bSet
open scoped Flypitch

namespace Scotts.Forcing.DefinableSmallFamilies

open Expanded Enumeration DefinableFamilies

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Extraction directly from the existing first-order cardinal-comparison formula. -/
theorem exists_familyName_of_at_most_formula (a : PSet) (A x : bSet β) {Γ : β}
    (hsmall : Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons A (.cons (check a) .nil)) at_most_f .nil)
    (hx : Γ ≤ x ∈ᴮ A) :
    ∃ e : a.Type → bSet β, Γ ≤ A =ᴮ Scotts.Cohen.familyName e := by
  apply exists_familyName_of_larger_than a A x _ hx
  exact hsmall.trans_eq realize_at_most_f

/-- Extraction directly from the existing first-order injection formula. -/
theorem exists_familyName_of_injection_formula (a : PSet) (A x : bSet β) {Γ : β}
    (hsmall : Γ ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (check a) (.cons A .nil)) injects_into_f .nil)
    (hx : Γ ≤ x ∈ᴮ A) :
    ∃ e : a.Type → bSet β, Γ ≤ A =ᴮ Scotts.Cohen.familyName e := by
  apply exists_familyName_of_injects_into a A x _ hx
  exact hsmall.trans_eq (realize_injects_into (x := A) (y := check a))

/-- An actual formula uniquely defines the family, and another actual formula says it
injects into a small ground set. These hypotheses imply the required stabilizer index bound. -/
theorem check_defined_small_stabilizer_cardinal_le_continuum {n : ℕ}
    (hccc : CCC β) (hβ : Cardinal.mk β ≤ Cardinal.continuum)
    (a : PSet) (ha : Cardinal.mk a.Type ≤ Cardinal.continuum)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → PSet)
    (A x : bSet β)
    (hdef : (⊤ : β) ≤ Expanded.uniqueDefinitionValue (Erdos501.FOL.tr φ)
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β))) A)
    (hsmall : (⊤ : β) ≤ boolean_realize_bounded_formula (S := V β)
      (.cons (check a) (.cons A .nil)) injects_into_f .nil)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    Cardinal.mk ((β ≃o β) ⧸ nameStabilizer x) ≤ Cardinal.continuum := by
  obtain ⟨e, he⟩ := exists_familyName_of_injection_formula a A x hsmall hx
  exact check_defined_stabilizer_cardinal_le_continuum hccc hβ ha φ p e A x hdef he hx

/-- Cohen specialization with ordinal parameters and an ordinal cardinal bound. Both
definability and smallness are literal Boolean realizations of first-order formulas. -/
theorem cohen_ordinal_defined_small_stabilizer_cardinal_le_continuum
    {I : Type} [Infinite I] {n : ℕ}
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (θ : Ordinal)
    (hθ : θ.card ≤ Cardinal.continuum)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → Ordinal)
    (A x : bSet (Scotts.Cohen.Algebra I))
    (hdef : (⊤ : Scotts.Cohen.Algebra I) ≤
      boolean_realize_bounded_formula (S := V (Scotts.Cohen.Algebra I))
        (.cons A (Erdos501.FOL.dvecOfCtx (fun i => (check (p i).toPSet :
          bSet (Scotts.Cohen.Algebra I)))))
        (uniqueDefinitionFormula (Erdos501.FOL.tr φ)) .nil)
    (hsmall : (⊤ : Scotts.Cohen.Algebra I) ≤
      boolean_realize_bounded_formula (S := V (Scotts.Cohen.Algebra I))
        (.cons (check θ.toPSet) (.cons A .nil)) injects_into_f .nil)
    (hx : (⊤ : Scotts.Cohen.Algebra I) ≤ x ∈ᴮ A) :
    Cardinal.mk (((Scotts.Cohen.Algebra I) ≃o (Scotts.Cohen.Algebra I)) ⧸
      nameStabilizer x) ≤ Cardinal.continuum := by
  apply check_defined_small_stabilizer_cardinal_le_continuum (Scotts.Cohen.ccc I)
    (Scotts.Cohen.algebra_cardinal_le_continuum hI) θ.toPSet
    (by simpa only [Ordinal.type_toPSet, Cardinal.mk_toType] using hθ)
    φ (fun i => (p i).toPSet) A x _ hsmall hx
  exact hdef.trans_eq (uniqueDefinitionFormula_realize _ _ _)

end Scotts.Forcing.DefinableSmallFamilies
end Mod_Scotts_Forcing_DefinableSmallFamilies

section Mod_Scotts_Forcing_EvaluationGraphs
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Realizing the literal evaluation recursion on ground domains closed under
the first components of coded pairs. -/

namespace Scotts.Forcing.EvaluationCertificates

open bSet Lattice
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def PairClosed (D : PSet) : Prop :=
  ∀ d ∈ D, ∀ a b : PSet, PSet.pSet_pair a b ∈ d → a ∈ D

theorem closed_check (D : PSet) (hD : PairClosed D) : (⊤ : β) ≤ closedValue (check D) := by
  apply le_iInf
  intro d
  rw [← deduction, top_inf_eq]
  apply le_iInf
  intro a
  apply le_iInf
  intro b
  rw [← deduction]
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ h
  obtain ⟨i, Δ₁, h₁, h₁Γ, hd⟩ := eq_check_of_mem_check hΓ (h.trans inf_le_left)
  have hpair : Δ₁ ≤ pair a b ∈ᴮ check (D.Func i) :=
    subst_congr_mem_right' hd (h₁Γ.trans (h.trans inf_le_right))
  obtain ⟨a', b', Δ, hΔ, hΔ₁, ha, _, hab⟩ := exists_local_check_pair a b (D.Func i) h₁ hpair
  refine ⟨Δ, hΔ, hΔ₁.trans h₁Γ, ?_⟩
  exact subst_congr_mem_left' (bv_symm ha) (check_mem (hD _ (PSet.func_mem D i) a' b' hab))

theorem entry_mem_evalCode (H z : bSet β) (d a : PSet) (b : β)
    (hab : PSet.pSet_pair a (coefficientCode b) ∈ d) :
    (check (coefficientCode b) ∈ᴮ H) ⊓ (z =ᴮ evalCode H a) ≤ z ∈ᴮ evalCode H d := by
  obtain ⟨i, hi⟩ := hab
  let e : CodeEntry (β := β) d := ⟨(i, b), ⟨a, hi.symm⟩⟩
  have hpair := e.child_spec.symm.trans hi.symm
  have ha : PSet.Equiv a e.child := (PSet.equiv_iff_eq_pSet_pair.mpr hpair).1.symm
  rw [evalCode.eq_def H d]
  change _ ≤ ⨆ e : CodeEntry (β := β) d,
    (check (coefficientCode e.val.2) ∈ᴮ H) ⊓ (z =ᴮ evalCode H e.child)
  apply le_iSup_of_le e
  exact le_inf inf_le_left (bv_trans inf_le_right (le_top.trans (evalCode_eq_of_equiv H a e.child ha)))

theorem mem_evalCode_le_step (H z : bSet β) (D d : PSet)
    (hD : PairClosed D) (hd : d ∈ D) :
    (z ∈ᴮ evalCode H d) ≤ stepValue H (check D) (evalGraph H D) (check d) z := by
  rw [evalCode.eq_def, mem_unfold]
  apply iSup_le
  intro e
  have hentry : PSet.pSet_pair e.child (coefficientCode e.val.2) ∈ d :=
    ⟨e.val.1, e.child_spec.symm⟩
  have haD : e.child ∈ D := hD d hd _ _ hentry
  apply le_iSup_of_le (check e.child)
  apply le_inf (check_mem haD)
  apply le_iSup_of_le (check (coefficientCode e.val.2))
  apply le_inf inf_le_left
  apply le_inf
  · exact subst_congr_mem_left' check_pset_pair (check_mem hentry)
  · rw [evalGraph_at_check H z D e.child haD]
    exact inf_le_right

theorem step_le_mem_evalCode (H z : bSet β) (D d : PSet)
    (hD : PairClosed D) (hd : d ∈ D)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) :
    stepValue H (check D) (evalGraph H D) (check d) z ≤ z ∈ᴮ evalCode H d := by
  apply iSup_le
  intro a
  rw [inf_iSup_eq]
  apply iSup_le
  intro b
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ h
  have hpair : Γ ≤ pair a b ∈ᴮ check d :=
    h.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))
  have hbH : Γ ≤ b ∈ᴮ H := h.trans (inf_le_right.trans inf_le_left)
  have hgraph : Γ ≤ pair a z ∈ᴮ evalGraph H D :=
    h.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))
  obtain ⟨a', b', Δ, hΔ, hΔΓ, ha, hb, hab⟩ := exists_local_check_pair a b d hΓ hpair
  have hb'H : Δ ≤ check b' ∈ᴮ H := subst_congr_mem_left' hb (hΔΓ.trans hbH)
  have hb'carrier : b' ∈ coefficientCarrier β := check_mem_reflect hΔ
    (mem_of_mem_subset (le_top.trans hH) hb'H)
  obtain ⟨b₀, hb₀⟩ := hb'carrier
  have hentry : PSet.pSet_pair a' (coefficientCode b₀) ∈ d :=
    (PSet.Mem.congr_left (PSet.equiv_iff_eq_pSet_pair.mp ⟨PSet.Equiv.refl _, hb₀⟩)).mp hab
  have ha'D : a' ∈ D := hD d hd a' b' hab
  have hz : Δ ≤ z =ᴮ evalCode H a' := by
    have hz := subst_congr_mem_left' (pair_congr ha bv_refl) (hΔΓ.trans hgraph)
    simpa only [evalGraph_at_check H z D a' ha'D] using hz
  have hb₀H : Δ ≤ check (coefficientCode b₀) ∈ᴮ H :=
    subst_congr_mem_left' (check_bv_eq hb₀) hb'H
  exact ⟨Δ, hΔ, hΔΓ, (le_inf hb₀H hz).trans (entry_mem_evalCode H z d a' b₀ hentry)⟩

theorem step_at_check (H z : bSet β) (D d : PSet)
    (hD : PairClosed D) (hd : d ∈ D)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) :
    stepValue H (check D) (evalGraph H D) (check d) z = z ∈ᴮ evalCode H d :=
  le_antisymm (step_le_mem_evalCode H z D d hD hd hH) (mem_evalCode_le_step H z D d hD hd)

private theorem step_ext_domain (H D f z : bSet β) :
    B_ext (fun d => stepValue H D f d z) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_iSup (h := fun _ => B_ext_inf B_ext_const (B_ext_inf B_ext_mem_right B_ext_const))))

theorem evalGraph_recursion (H : bSet β) (D : PSet) (hD : PairClosed D)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) :
    (⊤ : β) ≤ recursionValue H (check D) (evalGraph H D) := by
  apply le_iInf
  intro d
  apply le_iInf
  intro V
  rw [← deduction, top_inf_eq, mem_evalGraph]
  apply iSup_le
  intro i
  apply le_iInf
  intro z
  rw [bv_biimp_iff]
  intro Γ hΓ
  have hd := (pair_eq_pair_iff.mp hΓ).1
  have hV := (pair_eq_pair_iff.mp hΓ).2
  constructor
  · intro hz
    have hm : Γ ≤ z ∈ᴮ evalCode H (D.Func i) := subst_congr_mem_right' hV hz
    have hs : Γ ≤ stepValue H (check D) (evalGraph H D) (check (D.Func i)) z := by
      rwa [step_at_check H z D (D.Func i) hD (PSet.func_mem D i) hH]
    exact (le_inf (bv_symm hd) hs).trans
      (step_ext_domain H (check D) (evalGraph H D) z (check (D.Func i)) d)
  · intro hs
    have hm := (le_inf hd hs).trans
      (step_ext_domain H (check D) (evalGraph H D) z d (check (D.Func i)))
    dsimp only at hm
    rw [step_at_check H z D (D.Func i) hD (PSet.func_mem D i) hH] at hm
    exact subst_congr_mem_right' (bv_symm hV) hm

/-- The constructed set-sized graph satisfies every clause of the literal
evaluation certificate on a ground domain closed under pair components. -/
theorem evalGraph_certificate (H : bSet β) (D : PSet) (hD : PairClosed D)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) :
    (⊤ : β) ≤ graphValue H (check D) (evalGraph H D) :=
  le_inf (evalGraph_total H D)
    (le_inf (evalGraph_shape H D) (le_inf (closed_check D hD) (evalGraph_recursion H D hD hH)))

theorem evalCode_has_certificate (H : bSet β) (D c : PSet) (hD : PairClosed D) (hc : c ∈ D)
    (hH : (⊤ : β) ≤ H ⊆ᴮ check (coefficientCarrier β)) :
    (⊤ : β) ≤ evaluatesValue H (check c) (evalCode H c) := by
  apply le_iSup_of_le (check D)
  apply le_iSup_of_le (evalGraph H D)
  apply le_inf (evalGraph_certificate H D hD hH)
  apply le_inf (check_mem hc)
  rw [evalGraph_at_check H _ D c hc]
  exact bv_refl

end Scotts.Forcing.EvaluationCertificates
end Mod_Scotts_Forcing_EvaluationGraphs

section Mod_Scotts_Forcing_EvaluationReconstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Recovering a local Boolean isomorphism from a name-evaluation reconstruction.
The membership values of the second filter are assumed here to form a complete
Boolean homomorphism. This precise genericity consequence is a separate step;
it is not inferred for an arbitrary name for a subset of the Boolean algebra. -/

namespace Scotts.Forcing

open bSet
open scoped Flypitch

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β]

/-- If the original generic filter can be recovered from `H` by one ground code
below `p`, the complete homomorphism encoded by `H` is locally surjective. -/
theorem local_surjective_of_evaluation_reconstruction
    (j : CompleteLatticeHom β β) (H : bSet β)
    (hj : ∀ b : β, check (coefficientCode b) ∈ᴮ H = j b)
    (c : PSet.{u}) (p : β) (hc : p ≤ evalCode H c =ᴮ genericFilterName) :
    ∀ a : β, a ≤ p → ∃ b : β, p ⊓ j b = a := by
  intro a ha
  let b : β := check (coefficientCode a) ∈ᴮ evalCode genericFilterName c
  have hb : j b = check (coefficientCode a) ∈ᴮ evalCode H c := by
    rw [evalCode_eq_homName j H hj c]
    symm
    simpa only [homName_check] using
      homName_mem j (check (coefficientCode a)) (evalCode genericFilterName c)
  refine ⟨b, ?_⟩
  rw [hb]
  apply le_antisymm
  · have hmem := mem_congr bv_refl (inf_le_left.trans hc)
      (show p ⊓ (check (coefficientCode a) ∈ᴮ evalCode H c) ≤
        check (coefficientCode a) ∈ᴮ evalCode H c from inf_le_right)
    simpa only [code_mem_genericFilterName] using hmem
  · apply le_inf ha
    apply mem_congr bv_refl (ha.trans (bv_symm hc))
    rw [code_mem_genericFilterName]

/-- Actual ground principal ideals, and an actual order isomorphism between
them, result from reconstruction; they are not supplied as hypotheses. -/
theorem exists_principal_iso_of_evaluation_reconstruction
    (j : CompleteLatticeHom β β) (H : bSet β)
    (hj : ∀ b : β, check (coefficientCode b) ∈ᴮ H = j b)
    (c : PSet.{u}) (p : β) (hc : p ≤ evalCode H c =ᴮ genericFilterName) :
    ∃ d : β, ∃ e : Set.Iic d ≃o Set.Iic p,
      ∀ b : Set.Iic d, (e b).val = p ⊓ (check (coefficientCode b.val) ∈ᴮ H) := by
  obtain ⟨d, e, he⟩ := exists_principal_iso_of_local_surjective j p
    (local_surjective_of_evaluation_reconstruction j H hj c p hc)
  exact ⟨d, e, fun b => by rw [hj]; exact he b⟩

end Scotts.Forcing
end Mod_Scotts_Forcing_EvaluationReconstruction

section Mod_Scotts_Forcing_HomomorphismBoundedTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Covariance of genuinely set-bounded pure-membership formulas under
arbitrary complete Boolean homomorphisms. The quantifiers in this syntax are
bounded by a previously assigned set, not merely scoped by a finite list of
variables. Its semantics quantifies over all actual names, and is identified
with actual Flypitch formulas in the pure-membership structure. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HomomorphismBoundedTruth

universe u

variable {β γ : Type u}
  [NontrivialCompleteBooleanAlgebra β] [NontrivialCompleteBooleanAlgebra γ]

/-- The new bound variable is variable zero; previous variables shift by one.
Only set-bounded quantifiers occur. -/
inductive Formula : ℕ → Type
  | falsum {n} : Formula n
  | equal {n} (i j : Fin n) : Formula n
  | mem {n} (i j : Fin n) : Formula n
  | imp {n} (p q : Formula n) : Formula n
  | allMem {n} (i : Fin n) (p : Formula (n + 1)) : Formula n
  | exMem {n} (i : Fin n) (p : Formula (n + 1)) : Formula n

noncomputable def value : {n : ℕ} → Formula n → DVec (bSet β) n → β
  | _, .falsum, _ => ⊥
  | _, .equal i j, v => v.nth' i =ᴮ v.nth' j
  | _, .mem i j, v => v.nth' i ∈ᴮ v.nth' j
  | _, .imp p q, v => imp (value p v) (value q v)
  | _, .allMem i p, v => ⨅ x : bSet β, imp (x ∈ᴮ v.nth' i) (value p (.cons x v))
  | _, .exMem i p, v => ⨆ x : bSet β, (x ∈ᴮ v.nth' i) ⊓ value p (.cons x v)

private theorem relation_restricted (R : bSet β → bSet β → β)
    (hR : ∀ {Δ x x' y y'}, Δ ≤ x =ᴮ x' → Δ ≤ y =ᴮ y' → Δ ≤ R x y → Δ ≤ R x' y')
    {Γ : β} {x x' y y' : bSet β} (hx : Γ ≤ x =ᴮ x') (hy : Γ ≤ y =ᴮ y') :
    Γ ⊓ R x y = Γ ⊓ R x' y' := by
  apply le_antisymm
  · exact le_inf inf_le_left (hR (inf_le_left.trans hx) (inf_le_left.trans hy) inf_le_right)
  · exact le_inf inf_le_left (hR (bv_symm (inf_le_left.trans hx))
      (bv_symm (inf_le_left.trans hy)) inf_le_right)

private theorem inf_restricted {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ (a ⊓ b) = Γ ⊓ (a' ⊓ b') := by
  apply le_antisymm
  · exact le_inf inf_le_left (le_inf
      (((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans_eq ha).trans inf_le_right)
      (((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq hb).trans inf_le_right))
  · exact le_inf inf_le_left (le_inf
      (((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans_eq ha.symm).trans inf_le_right)
      (((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq hb.symm).trans inf_le_right))

private theorem imp_restricted_le {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b ≤ Γ ⊓ imp a' b' := by
  apply le_inf inf_le_left
  rw [← _root_.deduction]
  have hΓ : Γ ⊓ imp a b ⊓ a' ≤ Γ := inf_le_left.trans inf_le_left
  have ha' : Γ ⊓ imp a b ⊓ a' ≤ a :=
    ((le_inf hΓ inf_le_right).trans_eq ha.symm).trans inf_le_right
  have hb₀ : Γ ⊓ imp a b ⊓ a' ≤ b :=
    (le_inf (inf_le_left.trans inf_le_right) ha').trans bv_imp_elim
  exact ((le_inf hΓ hb₀).trans_eq hb).trans inf_le_right

private theorem imp_restricted {Γ a a' b b' : β}
    (ha : Γ ⊓ a = Γ ⊓ a') (hb : Γ ⊓ b = Γ ⊓ b') :
    Γ ⊓ imp a b = Γ ⊓ imp a' b' :=
  le_antisymm (imp_restricted_le ha hb) (imp_restricted_le ha.symm hb.symm)

private theorem iInf_restricted {α : Sort*} {Γ : β} {p q : α → β}
    (h : ∀ i, Γ ⊓ p i = Γ ⊓ q i) : Γ ⊓ (⨅ i, p i) = Γ ⊓ (⨅ i, q i) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_iInf; intro i
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (h i)).trans inf_le_right
  · apply le_inf inf_le_left
    apply le_iInf; intro i
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ i))).trans_eq (h i).symm).trans inf_le_right

theorem value_congr {n : ℕ} (p : Formula n) (v w : DVec (bSet β) n) {Γ : β}
    (hv : ∀ i, Γ ≤ v.nth' i =ᴮ w.nth' i) : Γ ⊓ value p v = Γ ⊓ value p w := by
  induction p with
  | falsum => rfl
  | equal i j =>
    exact relation_restricted (fun x y => x =ᴮ y)
      (fun hx hy hxy => bv_trans (bv_symm hx) (bv_trans hxy hy)) (hv i) (hv j)
  | mem i j =>
    exact relation_restricted (fun x y => x ∈ᴮ y)
      (fun hx hy hxy => mem_congr hx hy hxy) (hv i) (hv j)
  | imp p q ihp ihq => exact imp_restricted (ihp v w hv) (ihq v w hv)
  | allMem i p ih =>
    apply iInf_restricted
    intro x
    apply imp_restricted
    · exact relation_restricted (fun x y => x ∈ᴮ y)
        (fun hx hy hxy => mem_congr hx hy hxy) bv_refl (hv i)
    · apply ih
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact bv_refl
      · exact hv j
  | exMem i p ih =>
    simp only [value, inf_iSup_eq]
    apply iSup_congr; intro x
    apply inf_restricted
    · exact relation_restricted (fun x y => x ∈ᴮ y)
        (fun hx hy hxy => mem_congr hx hy hxy) bv_refl (hv i)
    · apply ih
      intro k
      refine Fin.cases ?_ (fun j => ?_) k
      · exact bv_refl
      · exact hv j

theorem value_first_ext {n : ℕ} (p : Formula (n + 1)) (v : DVec (bSet β) n) :
    B_ext (fun x => value p (.cons x v)) := by
  intro x y
  have he := value_congr p (.cons x v) (.cons y v) (Γ := x =ᴮ y) (by
    intro k
    refine Fin.cases ?_ (fun _ => ?_) k
    · exact le_rfl
    · exact bv_refl)
  exact he.le.trans inf_le_right

/-- A bounded quantifier in the target still ranges over all target names.
Extensionality reduces it to the entries of the lifted bounding name. -/
theorem hom_bounded_forall (j : CompleteLatticeHom β γ) (A : bSet β)
    (P : bSet β → β) (Q : bSet γ → γ) (hP : B_ext P) (hQ : B_ext Q)
    (hPQ : ∀ x, Q (homName j x) = j (P x)) :
    (⨅ y : bSet γ, imp (y ∈ᴮ homName j A) (Q y)) =
      j (⨅ x : bSet β, imp (x ∈ᴮ A) (P x)) := by
  rw [← bounded_forall (h_congr := hQ), ← bounded_forall (h_congr := hP)]
  cases A with
  | mk α a b => simp only [homName_mk, bSet.type, bSet.func, bSet.bval,
      map_iInf, hom_map_imp, hPQ]

theorem hom_bounded_exists (j : CompleteLatticeHom β γ) (A : bSet β)
    (P : bSet β → β) (Q : bSet γ → γ) (hP : B_ext P) (hQ : B_ext Q)
    (hPQ : ∀ x, Q (homName j x) = j (P x)) :
    (⨆ y : bSet γ, (y ∈ᴮ homName j A) ⊓ Q y) =
      j (⨆ x : bSet β, (x ∈ᴮ A) ⊓ P x) := by
  rw [← bounded_exists (h_congr := hQ), ← bounded_exists (h_congr := hP)]
  cases A with
  | mk α a b => simp only [homName_mk, bSet.type, bSet.func, bSet.bval,
      map_iSup, map_inf, hPQ]

/-- Exact covariance under an arbitrary complete Boolean homomorphism.
Neither injectivity nor surjectivity of the homomorphism is assumed. -/
theorem value_hom (j : CompleteLatticeHom β γ) {n : ℕ} (p : Formula n)
    (v : DVec (bSet β) n) :
    value p (v.map (homName j)) = j (value p v) := by
  induction p with
  | falsum => exact (map_bot j).symm
  | equal i k => simpa only [value, DVec.nth', DVec.map_nth] using homName_bv_eq j (v.nth' i) (v.nth' k)
  | mem i k => simpa only [value, DVec.nth', DVec.map_nth] using homName_mem j (v.nth' i) (v.nth' k)
  | imp p q ihp ihq => simp only [value, ihp, ihq, hom_map_imp]
  | allMem i p ih =>
    simp only [value, DVec.nth', DVec.map_nth]
    apply hom_bounded_forall j (v.nth' i) _ _ (value_first_ext p v) (value_first_ext p _)
    intro x
    exact ih (.cons x v)
  | exMem i p ih =>
    simp only [value, DVec.nth', DVec.map_nth]
    apply hom_bounded_exists j (v.nth' i) _ _ (value_first_ext p v) (value_first_ext p _)
    intro x
    exact ih (.cons x v)

private def memFormula {n} (i j : Fin n) : bounded_formula membershipLanguage.{u} n :=
  .bd_apprel (.bd_apprel (.bd_rel MembershipRelation.mem) (.bd_var i)) (.bd_var j)

/-- Compilation to the actual first-order pure-membership syntax. -/
def Formula.toFormula : {n : ℕ} → Formula n → bounded_formula membershipLanguage.{u} n
  | _, .falsum => .bd_falsum
  | _, .equal i j => .bd_equal (.bd_var i) (.bd_var j)
  | _, .mem i j => memFormula i j
  | _, .imp p q => .bd_imp p.toFormula q.toFormula
  | _, .allMem i p => .bd_all (.bd_imp (memFormula 0 i.succ) p.toFormula)
  | _, .exMem i p => bd_not (.bd_all (.bd_imp (memFormula 0 i.succ) (bd_not p.toFormula)))

theorem toFormula_realize {n : ℕ} (p : Formula n) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := membershipStructure β) v p.toFormula .nil = value p v := by
  induction p with
  | falsum => rfl
  | equal i j => rfl
  | mem i j => rfl
  | imp p q ihp ihq => simp only [Formula.toFormula, boolean_realize_bounded_formula, ihp, ihq, value]
  | allMem i p ih =>
    change (⨅ x : bSet β, imp (x ∈ᴮ v.nth' i)
      (boolean_realize_bounded_formula (S := membershipStructure β) (.cons x v) p.toFormula .nil)) = _
    simp only [ih, value]
  | exMem i p ih =>
    change imp (⨅ x : bSet β, imp (x ∈ᴮ v.nth' i)
      (imp (boolean_realize_bounded_formula (S := membershipStructure β) (.cons x v) p.toFormula .nil) ⊥)) ⊥ = _
    simp only [ih, value, imp, sup_bot_eq, compl_iInf, compl_sup, compl_compl]

theorem toFormula_hom (j : CompleteLatticeHom β γ) {n : ℕ} (p : Formula n)
    (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := membershipStructure γ) (v.map (homName j)) p.toFormula .nil =
      j (boolean_realize_bounded_formula (S := membershipStructure β) v p.toFormula .nil) := by
  rw [toFormula_realize, toFormula_realize, value_hom]

end Scotts.Forcing.HomomorphismBoundedTruth
end Mod_Scotts_Forcing_HomomorphismBoundedTruth

section Mod_Scotts_Forcing_HomomorphismLocality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Local equality for actual homomorphic name lifts, and the corresponding
local congruence of full first-order truth in the expanded ground structure.
No unrestricted elementary-embedding property of a complete homomorphism is
assumed. -/

namespace Scotts.Forcing

open bSet Lattice
open scoped Flypitch

universe u
variable {β γ : Type u} [NontrivialCompleteBooleanAlgebra β]
  [NontrivialCompleteBooleanAlgebra γ]

theorem homName_eq_of_local_agreement (j k : CompleteLatticeHom β γ) (p : γ)
    (h : ∀ b, p ⊓ j b = p ⊓ k b) (x : bSet β) :
    p ≤ homName j x =ᴮ homName k x := by
  induction x with
  | mk α A B ih =>
      simp only [homName_mk, bv_eq]
      apply le_inf
      · apply le_iInf
        intro i
        rw [← deduction]
        apply le_iSup_of_le i
        exact le_inf ((h (B i)).le.trans inf_le_right) (inf_le_left.trans (ih i))
      · apply le_iInf
        intro i
        rw [← deduction]
        apply le_iSup_of_le i
        exact le_inf ((h (B i)).symm.le.trans inf_le_right) (inf_le_left.trans (ih i))

theorem mapName_homName (σ : γ ≃o γ) (j : CompleteLatticeHom β γ) (x : bSet β) :
    mapName σ (homName j x) =
      homName ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ).comp j) x := by
  rw [← homName_orderIso, homName_comp]

theorem mapName_homName_eq_of_local_agreement (σ : γ ≃o γ)
    (j k : CompleteLatticeHom β γ) (p : γ) (h : ∀ b, p ⊓ σ (j b) = p ⊓ k b)
    (x : bSet β) : p ≤ mapName σ (homName j x) =ᴮ homName k x := by
  rw [mapName_homName]
  exact homName_eq_of_local_agreement _ k p h x

theorem eq_of_dense_local_agreement (a b : γ)
    (h : ∀ Γ : γ, ⊥ < Γ → ∃ q : γ, ⊥ < q ∧ q ≤ Γ ∧ q ⊓ a = q ⊓ b) : a = b := by
  have hle (a b : γ)
      (h : ∀ Γ : γ, ⊥ < Γ → ∃ q : γ, ⊥ < q ∧ q ≤ Γ ∧ q ⊓ a = q ⊓ b) : a ≤ b := by
    by_contra hn
    have hpos : ⊥ < a ⊓ bᶜ := by
      apply bot_lt_iff_ne_bot.mpr
      intro hz
      exact hn (disjoint_compl_right_iff.mp (disjoint_iff.mpr hz))
    obtain ⟨q, hq, hqΓ, hab⟩ := h (a ⊓ bᶜ) hpos
    have hqa : q ⊓ a = q := inf_eq_left.mpr (hqΓ.trans inf_le_left)
    have hqb : q ⊓ b = ⊥ := by
      apply le_antisymm _ bot_le
      exact (inf_le_inf_right b (hqΓ.trans inf_le_right)).trans_eq compl_inf_eq_bot
    exact (ne_of_gt hq) (hqa.symm.trans (hab.trans hqb))
  exact le_antisymm (hle a b h) (hle b a fun Γ hΓ => by
    obtain ⟨q, hq, hqΓ, heq⟩ := h Γ hΓ
    exact ⟨q, hq, hqΓ, heq.symm⟩)

namespace GroundStructure

variable {δ : Type} [NontrivialCompleteBooleanAlgebra δ]

theorem realize_congr_below {n : ℕ} (φ : Fol.bounded_formula language n)
    (v w : DVec (bSet δ) n) (p : δ)
    (h : ∀ i : Fin n, p ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt) :
    p ⊓ realize φ v = p ⊓ realize φ w := by
  have hle (v w : DVec (bSet δ) n)
      (h : ∀ i : Fin n, p ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt) :
      p ⊓ realize φ v ≤ p ⊓ realize φ w := by
    apply le_inf inf_le_left
    have he : p ≤ ⨅ i : Fin n, (model δ).eq (v.nth i.val i.isLt) (w.nth i.val i.isLt) :=
      le_iInf h
    exact (inf_le_inf_right _ he).trans
      (Fol.boolean_realize_bounded_formula_congr (S := model δ) inferInstance v w φ .nil)
  exact le_antisymm (hle v w h) (hle w v fun i => bv_symm (h i))

end GroundStructure

end Scotts.Forcing
end Mod_Scotts_Forcing_HomomorphismLocality

section Mod_Scotts_Forcing_ProductRealLocalization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Every real in a closed-by-CCC product is locally an old right-factor
real name. The local condition belongs to the left factor; arbitrary mixtures
of these names are retained in the resulting catalogue statement. -/

open bSet Lattice Flypitch
open scoped Flypitch

namespace Scotts.Forcing.ProductRealLocalization

open Scotts.Cohen

variable {β γ : Type} [NontrivialCompleteBooleanAlgebra β]
  [NontrivialCompleteBooleanAlgebra γ]

theorem homName_realName (j : CompleteLatticeHom β γ) (b : ℕ → β) :
    homName j (realName b) = realName (fun n => j (b n)) := by
  change bSet.mk (ULift ℕ) (fun n => homName j (of_nat n.down)) (fun n => j (b n.down)) = _
  simp only [of_nat, homName_check]
  rfl

theorem realName_congr_on (a b : ℕ → β) {Γ : β}
    (h : ∀ n, Γ ⊓ a n = Γ ⊓ b n) : Γ ≤ realName a =ᴮ realName b := by
  have hsub : ∀ (a b : ℕ → β), (∀ n, Γ ⊓ a n = Γ ⊓ b n) →
      Γ ≤ realName a ⊆ᴮ realName b := by
    intro a b hab
    rw [subset_unfold]
    apply le_iInf; intro i; rw [← _root_.deduction]
    change Γ ⊓ a i.down ≤ nameBits (realName b) i.down
    rw [nameBits_realName, hab]
    exact inf_le_right
  exact subset_ext (hsub a b h) (hsub b a (fun n => (h n).symm))

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
  [Nonempty X] [Nonempty Y]

open ProductAlgebra

theorem exists_local_real {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) (x : bSet (Algebra X Y))
    (a : RegularOpens X) (ha : ⊥ < a) {Γ : Algebra X Y} (hx : Γ ≤ x ⊆ᴮ omega) :
    ∃ d : RegularOpens X, d ∈ D ∧ ⊥ < d ∧ d ≤ a ∧ ∃ b : ℕ → RegularOpens Y,
      leftHom d ⊓ Γ ≤ x =ᴮ homName rightHom (realName b) := by
  obtain ⟨d, hdD, hd, hda, b, hb⟩ :=
    exists_simultaneous_localization hD hccc (nameBits x) a ha
  refine ⟨d, hdD, hd, hda, b, bv_trans (eq_realName_of_subset_omega (inf_le_right.trans hx)) ?_⟩
  rw [homName_realName]
  apply realName_congr_on
  intro n
  have he := congrArg (fun z : Algebra X Y => Γ ⊓ z) (hb n)
  simpa only [← inf_assoc, inf_comm Γ (leftHom d)] using he

theorem reals_subset_lifted_catalogue {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (hccc : CCC (RegularOpens Y)) :
    (⊤ : Algebra X Y) ≤ bv_powerset omega ⊆ᴮ
      familyName (fun b : ℕ → RegularOpens Y => homName rightHom (realName b)) := by
  rw [subset_unfold']
  apply le_iInf; intro x; rw [← _root_.deduction]
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ hle
  have hx : Γ ≤ x ⊆ᴮ omega := mem_powerset_iff.mp (hle.trans inf_le_right)
  obtain ⟨a, c, ha, hc, hac⟩ := exists_positive_rectangle_below Γ hΓ
  obtain ⟨d, _hdD, hd, hda, b, hb⟩ := exists_local_real hD hccc x a ha hx
  have hdΓ : rectangle d c ≤ Γ :=
    (inf_le_inf (OrderHomClass.monotone leftHom hda) le_rfl).trans hac
  refine ⟨rectangle d c, (rectangle_pos_iff d c).mpr ⟨hd, hc⟩, hdΓ, ?_⟩
  rw [mem_familyName]
  exact le_iSup_of_le b ((le_inf inf_le_left hdΓ).trans hb)

end Scotts.Forcing.ProductRealLocalization
end Mod_Scotts_Forcing_ProductRealLocalization


