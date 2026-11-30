-- Prove2me | Definitions.hex_51.hex_d5.Def_definable_saturated_scotts_02
-- name    : definable_saturated_scotts_02
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:00:40.880956+00:00
-- url     : https://prove2.me/theorems/51d53a7d-d36d-4707-97f2-16a49c634cce
-- title:
--   Definable saturated arithmetic: forcing and category library (part 02)
-- statement:
--   Part 02 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.ModelTheory.CountableSaturation, Scotts.SetTheory.ReflectedDefinitions, Scotts.Category.FinalSegments, Scotts.Cohen.Cardinality, Scotts.Cohen.Support, Scotts.Forcing.BooleanComposition, Scotts.Cohen.SmallFamilies, Scotts.Forcing.ExpandedFormulaAutomorphisms, ... (10 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_0a.hex_04.Def_definable_saturated_scotts_01
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.SetNotation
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
import Mathlib.Topology.Bases
import Mathlib.Topology.Clopen
import Mathlib.Topology.Constructions
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Sets.Opens

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_ModelTheory_CountableSaturation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable partial types and binary patterns

This file uses Mathlib's actual first-order syntax and semantics. A partial
one-type over `M` is a set of formulas whose free variables are `M ⊕ Unit`:
the left variables name their values in `M`, and the right variable is the
single element being sought. Countability of the set of formulas entails
countability of all parameters occurring in it, because formulas are finite.

For a countable language, `CountablySaturated` is the usual countable
partial-type formulation of countable saturation. For an arbitrary language,
the definition says exactly that all countable partial types are realized.
This file does not prove the existence of saturated
models or the equivalence with a separately formalized complete-type API.
-/

open FirstOrder

namespace Scotts.ModelTheory

universe u v w

variable {L : FirstOrder.Language.{u, v}} {M : Type w} [L.Structure M]

/-- Realization of a one-variable formula with named parameters from `M`. -/
def RealizesWithParameters (m : M) (φ : L.Formula (M ⊕ Unit)) : Prop :=
  φ.Realize (Sum.elim id (fun _ => m))

/-- Finite satisfiability in the given structure, with all parameters fixed. -/
def FinitelySatisfiableIn (p : Set (L.Formula (M ⊕ Unit))) : Prop :=
  ∀ s : Finset (L.Formula (M ⊕ Unit)), (↑s : Set _) ⊆ p →
    ∃ m : M, ∀ φ ∈ s, RealizesWithParameters m φ

/-- Every countable finitely satisfiable partial one-type over `M` is realized.
The formulas and their interpretations are Mathlib first-order formulas. -/
def CountablySaturated (L : FirstOrder.Language.{u, v}) (M : Type w)
    [L.Structure M] : Prop :=
  ∀ p : Set (L.Formula (M ⊕ Unit)), p.Countable →
    FinitelySatisfiableIn p → ∃ m : M, ∀ φ ∈ p, RealizesWithParameters m φ

/-- A countable sequence of formulas whose every finite subfamily has a
common realization has a common realization in a countably saturated model. -/
theorem CountablySaturated.realize_sequence
    (hM : CountablySaturated L M) (φ : ℕ → L.Formula (M ⊕ Unit))
    (hfin : ∀ s : Finset ℕ, ∃ m : M, ∀ n ∈ s, RealizesWithParameters m (φ n)) :
    ∃ m : M, ∀ n, RealizesWithParameters m (φ n) := by
  classical
  have hf : FinitelySatisfiableIn (Set.range φ) := by
    intro s hs
    have hpre : ∀ ψ : s, ∃ n, φ n = ψ.val := fun ψ => hs ψ.property
    choose f hf using hpre
    obtain ⟨m, hm⟩ := hfin (Finset.univ.image f)
    refine ⟨m, ?_⟩
    intro ψ hψ
    let ψ' : s := ⟨ψ, hψ⟩
    have h := hm (f ψ') (Finset.mem_image.mpr ⟨ψ', Finset.mem_univ _, rfl⟩)
    simpa only [hf ψ'] using h
  obtain ⟨m, hm⟩ := hM (Set.range φ) (Set.countable_range φ) hf
  exact ⟨m, fun n => hm (φ n) ⟨n, rfl⟩⟩

/-- The parameter-free specialization, still with actual first-order formulas. -/
theorem CountablySaturated.realize_parameterFree_sequence
    (hM : CountablySaturated L M) (φ : ℕ → L.Formula Unit)
    (hfin : ∀ s : Finset ℕ, ∃ m : M,
      ∀ n ∈ s, (φ n).Realize (fun _ => m)) :
    ∃ m : M, ∀ n, (φ n).Realize (fun _ => m) := by
  have hf : ∀ s : Finset ℕ, ∃ m : M, ∀ n ∈ s,
      RealizesWithParameters m
        ((φ n).relabel (Sum.inr : Unit → M ⊕ Unit)) := by
    intro s
    obtain ⟨m, hm⟩ := hfin s
    refine ⟨m, ?_⟩
    intro n hn
    simpa [RealizesWithParameters, FirstOrder.Language.Formula.realize_relabel,
      Function.comp_def] using hm n hn
  obtain ⟨m, hm⟩ := hM.realize_sequence
    (fun n => (φ n).relabel (Sum.inr : Unit → M ⊕ Unit)) hf
  refine ⟨m, ?_⟩
  intro n
  simpa [RealizesWithParameters, FirstOrder.Language.Formula.realize_relabel,
    Function.comp_def] using hm n

/-- Saturation realizes every binary pattern for a sequence of unary formulas,
provided all finite portions of that pattern are realizable. -/
theorem CountablySaturated.realize_binary_pattern
    (hM : CountablySaturated L M) (φ : ℕ → L.Formula Unit) (r : Set ℕ)
    (hfin : ∀ s : Finset ℕ, ∃ m : M,
      ∀ n ∈ s, ((φ n).Realize (fun _ => m) ↔ n ∈ r)) :
    ∃ m : M, ∀ n, ((φ n).Realize (fun _ => m) ↔ n ∈ r) := by
  classical
  let ψ : ℕ → L.Formula Unit := fun n => if n ∈ r then φ n else (φ n).not
  have hf : ∀ s : Finset ℕ, ∃ m : M,
      ∀ n ∈ s, (ψ n).Realize (fun _ => m) := by
    intro s
    obtain ⟨m, hm⟩ := hfin s
    refine ⟨m, ?_⟩
    intro n hn
    by_cases hnr : n ∈ r
    · simpa [ψ, hnr] using (hm n hn).mpr hnr
    · simpa [ψ, hnr] using fun h => hnr ((hm n hn).mp h)
  obtain ⟨m, hm⟩ := hM.realize_parameterFree_sequence ψ hf
  refine ⟨m, ?_⟩
  intro n
  by_cases hn : n ∈ r
  · have h := hm n
    simpa [ψ, hn] using h
  · have h := hm n
    simpa [ψ, hn] using h

/-- Finite patterns transfer along an elementary embedding. This is the
model-theoretic transfer step needed for the arithmetic application. -/
theorem finite_binary_patterns_of_elementaryEmbedding
    {N : Type*} [L.Structure N] (e : N ↪ₑ[L] M)
    (φ : ℕ → L.Formula Unit) (r : Set ℕ)
    (hfin : ∀ s : Finset ℕ, ∃ a : N,
      ∀ n ∈ s, ((φ n).Realize (fun _ => a) ↔ n ∈ r)) :
    ∀ s : Finset ℕ, ∃ m : M,
      ∀ n ∈ s, ((φ n).Realize (fun _ => m) ↔ n ∈ r) := by
  intro s
  obtain ⟨a, ha⟩ := hfin s
  refine ⟨e a, ?_⟩
  intro n hn
  exact (e.map_formula (φ n) (fun _ => a)).trans (ha n hn)

end Scotts.ModelTheory
end Mod_Scotts_ModelTheory_CountableSaturation

section Mod_Scotts_SetTheory_ReflectedDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Local definitions over rank segments

This module supplies actual first-order formulas and their actual satisfaction relation on
`(V_ θ, ∈)`. A `ReflectedDefinitionCode` consists of a height, a finite tuple of ordinal
parameters below that height, and a formula. `Defines` says that the formula has exactly the
specified set as its realization in that rank segment.

The language has only membership: arbitrary rank segments need not be closed under the function
symbols in the expanded set-theory language used by Flypitch. These are metatheoretic codes for
local definitions, not yet an internal coding of syntax by sets. Neither a reflection theorem nor
an equivalence with ambient ordinal definability is claimed here. Those require additional
reflection and satisfaction-internalization arguments.
-/

universe u

open FirstOrder FirstOrder.Language

namespace Scotts.SetTheory

/-- The single relation symbol of the pure language of set theory. -/
inductive MembershipRelation : ℕ → Type
  | mem : MembershipRelation 2

/-- Pure membership, without function symbols or constants. -/
abbrev membershipLanguage : Language :=
  ⟨fun _ => Empty, MembershipRelation⟩

/-- The domain of the actual rank segment `V_ θ`. -/
abbrev RankSegment (θ : Ordinal.{u}) :=
  {x : ZFSet.{u} // x ∈ ZFSet.vonNeumann θ}

/-- Membership in a rank segment is ordinary membership between its underlying sets. -/
instance rankSegmentStructure (θ : Ordinal.{u}) :
    membershipLanguage.Structure (RankSegment θ) where
  funMap := fun f => Empty.elim f
  RelMap := fun r xs => match r with
    | .mem => (xs 0).val ∈ (xs 1).val

/-- A finite formula with ordinal parameters, interpreted in a specified rank segment.

Free variable `0` is the proposed defined object; variables `i.succ` are the parameters.
The word `Reflected` indicates the intended use of the code, not an assertion that an ambient
formula has already been reflected to this height.
-/
structure ReflectedDefinitionCode where
  height : Ordinal.{u}
  arity : ℕ
  formula : membershipLanguage.Formula (Fin (arity + 1))
  parameters : Fin arity → {α : Ordinal.{u} // α < height}

namespace ReflectedDefinitionCode

/-- Each ordinal parameter, viewed as an element of the code's rank segment. -/
noncomputable def parameterValues (c : ReflectedDefinitionCode.{u}) :
    Fin c.arity → RankSegment c.height := fun i =>
  ⟨(c.parameters i).val.toZFSet, by
    simpa only [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet] using (c.parameters i).property⟩

/-- The formula's assignment: the proposed object followed by the ordinal parameters. -/
noncomputable def assignment (c : ReflectedDefinitionCode.{u}) (x : RankSegment c.height) :
    Fin (c.arity + 1) → RankSegment c.height :=
  Fin.cons x c.parameterValues

/-- Satisfaction of the code's formula in its actual membership structure. -/
def Realizes (c : ReflectedDefinitionCode.{u}) (x : RankSegment c.height) : Prop :=
  c.formula.Realize (c.assignment x)

/-- The code uniquely defines `x` inside its specified rank segment. -/
def Defines (c : ReflectedDefinitionCode.{u}) (x : ZFSet.{u}) : Prop :=
  ∃ hx : x ∈ ZFSet.vonNeumann c.height,
    c.Realizes ⟨x, hx⟩ ∧ ∀ y, c.Realizes y → y.val = x

theorem Defines.mem {c : ReflectedDefinitionCode.{u}} {x : ZFSet.{u}}
    (h : c.Defines x) : x ∈ ZFSet.vonNeumann c.height :=
  h.choose

/-- A local definition code cannot define two different sets. -/
theorem Defines.unique {c : ReflectedDefinitionCode.{u}} {x y : ZFSet.{u}}
    (hx : c.Defines x) (hy : c.Defines y) : x = y := by
  obtain ⟨_, _, hunique⟩ := hx
  obtain ⟨hyMem, hyRealizes, _⟩ := hy
  exact (hunique ⟨y, hyMem⟩ hyRealizes).symm

theorem defines_coe_iff (c : ReflectedDefinitionCode.{u}) (x : RankSegment c.height) :
    c.Defines x.val ↔ c.Realizes x ∧ ∀ y, c.Realizes y → y = x := by
  constructor
  · rintro ⟨_, hx, hunique⟩
    exact ⟨hx, fun y hy => Subtype.ext (hunique y hy)⟩
  · rintro ⟨hx, hunique⟩
    exact ⟨x.property, hx, fun y hy => congrArg Subtype.val (hunique y hy)⟩

/-- Defining some set is precisely existence of a unique satisfying assignment for the object
variable; uniqueness is not built into the syntax or assumed as a separate axiom. -/
theorem exists_defines_iff (c : ReflectedDefinitionCode.{u}) :
    (∃ x, c.Defines x) ↔ ∃! x : RankSegment c.height, c.Realizes x := by
  constructor
  · rintro ⟨x, hx⟩
    let a : RankSegment c.height := ⟨x, hx.mem⟩
    obtain ⟨ha, hunique⟩ := (c.defines_coe_iff a).mp hx
    exact ⟨a, ha, hunique⟩
  · rintro ⟨x, hx, hunique⟩
    exact ⟨x.val, (c.defines_coe_iff x).mpr ⟨hx, hunique⟩⟩

/-- The code `x = α`, with the one ordinal parameter `α`, at height `α + 1`. -/
noncomputable def ordinalCode (α : Ordinal.{u}) : ReflectedDefinitionCode.{u} where
  height := α + 1
  arity := 1
  formula := (Term.var (0 : Fin 2)).equal (Term.var (1 : Fin 2))
  parameters := fun _ => ⟨α, by simp⟩

@[simp] theorem ordinalCode_realizes (α : Ordinal.{u}) (x : RankSegment (α + 1)) :
    (ordinalCode α).Realizes x ↔ x.val = α.toZFSet := by
  have hα : α.toZFSet ∈ ZFSet.vonNeumann (α + 1) := by
    rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
    simp
  change x = (⟨α.toZFSet, hα⟩ : RankSegment (α + 1)) ↔ x.val = α.toZFSet
  exact Subtype.ext_iff

/-- Every ordinal has a concrete local definition code. -/
theorem ordinalCode_defines (α : Ordinal.{u}) :
    (ordinalCode α).Defines α.toZFSet := by
  refine ⟨?_, ?_, ?_⟩
  · change α.toZFSet ∈ ZFSet.vonNeumann (α + 1)
    rw [ZFSet.mem_vonNeumann, Ordinal.rank_toZFSet]
    simp
  · exact (ordinalCode_realizes α _).mpr rfl
  · intro y hy
    exact (ordinalCode_realizes α y).mp hy

end ReflectedDefinitionCode

end Scotts.SetTheory
end Mod_Scotts_SetTheory_ReflectedDefinitions

section Mod_Scotts_Category_FinalSegments
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable covers by proper final segments

This is the order-theoretic last step of the category argument. It uses
choice in the ambient metatheory. Its use inside a symmetric model will
require that model's corresponding countable choice statement.
-/

namespace Scotts.Category

universe u v

/-- A countable cover by proper final segments supplies a countable strictly
coinitial subset. No decreasing enumeration is needed for the saturation
contradiction. -/
theorem countable_coinitial_of_proper_final_cover
    {M : Type u} [LinearOrder M] {K : Type v} [Countable K]
    (A : Set M) (F : K → Set M)
    (hfinal : ∀ k, ∀ ⦃a⦄, a ∈ F k → ∀ ⦃b⦄, b ∈ A → a ≤ b → b ∈ F k)
    (hproper : ∀ k, ∃ c ∈ A, c ∉ F k)
    (hcover : ∀ d ∈ A, ∃ k, d ∈ F k) :
    ∃ C : Set M, C.Countable ∧ C ⊆ A ∧ ∀ d ∈ A, ∃ c ∈ C, c < d := by
  classical
  choose c hcA hcF using hproper
  refine ⟨Set.range c, Set.countable_range c, ?_, ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact hcA k
  · intro d hd
    obtain ⟨k, hk⟩ := hcover d hd
    refine ⟨c k, ⟨k, rfl⟩, ?_⟩
    by_contra hn
    exact hcF k (hfinal k hk (hcA k) (le_of_not_gt hn))

/-- If a nonempty basic domain is positive and a property holds there
outside a null set, its truth set in any containing domain is positive. -/
theorem positive_of_local_conull {X : Type u} (I : NullIdeal X)
    {U W : Set X} (P : X → Prop) (hWU : W ⊆ U)
    (hpositive : ¬ I.null W) (hbad : I.null {x | x ∈ W ∧ ¬ P x}) :
    ¬ I.null {x | x ∈ U ∧ P x} := by
  classical
  intro hnull
  apply hpositive
  apply I.mono (t := {x | x ∈ U ∧ P x} ∪ {x | x ∈ W ∧ ¬ P x})
  · intro x hx
    by_cases hp : P x
    · exact Or.inl ⟨hWU hx, hp⟩
    · exact Or.inr ⟨hx, hp⟩
  · exact I.union hnull hbad

end Scotts.Category
end Mod_Scotts_Category_FinalSegments

section Mod_Scotts_Cohen_Cardinality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Cardinal bounds for the ordinary Cohen algebra

Each Boolean value is represented by a sequence of finite conditions, with an
extra empty entry for zero. Consequently an infinite coordinate set of size at
most continuum gives an algebra of size at most continuum. These are external
cardinal estimates; preservation of internal cardinals is a separate theorem.
-/

namespace Scotts.Cohen

universe u
variable {I : Type u}

noncomputable def sequenceValue (f : ℕ → Option (Condition I)) : Algebra I :=
  ⨆ n, (f n).elim ⊥ Condition.value

theorem sequenceValue_surjective : Function.Surjective (sequenceValue (I := I)) := by
  classical
  intro b
  by_cases hb : b = ⊥
  · refine ⟨fun _ => none, ?_⟩
    simp [sequenceValue, hb]
  obtain ⟨s, hs, hsup⟩ := exists_countable_iSup_eq (ccc I)
    (fun p : {p : Condition I // p.value ≤ b} => p.val.value)
  have heq : (⨆ p ∈ s, p.val.value) = b := hsup.trans (eq_iSup_conditions b).symm
  have hsne : s.Nonempty := by
    by_contra hn
    have hzero : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    apply hb
    simpa only [hzero, Set.mem_empty_iff_false, iSup_false, iSup_bot] using heq.symm
  obtain ⟨f, hf⟩ := hs.exists_surjective hsne
  refine ⟨fun n => some (f n).val.val, ?_⟩
  change (⨆ n, (f n).val.val.value) = b
  rw [hf.iSup_comp (fun p : s => p.val.val.value), iSup_subtype]
  exact heq

theorem condition_cardinal_le [Infinite I] :
    Cardinal.mk (Condition I) ≤ Cardinal.mk I := by
  have hinj : Function.Injective (fun p : Condition I => (p.positive, p.negative)) := by
    rintro ⟨a, b, h⟩ ⟨c, d, k⟩ heq
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
    rfl
  calc
    Cardinal.mk (Condition I) ≤ Cardinal.mk (Finset I × Finset I) :=
      Cardinal.mk_le_of_injective hinj
    _ = Cardinal.mk I := by
      rw [Cardinal.mk_prod, Cardinal.mk_finset_of_infinite, Cardinal.lift_id,
        Cardinal.mul_eq_self (Cardinal.aleph0_le_mk I)]

theorem algebra_cardinal_le_continuum [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (Algebra I) ≤ Cardinal.continuum := by
  have hc : Cardinal.mk (Option (Condition I)) ≤ Cardinal.continuum := by
    rw [Cardinal.mk_option]
    calc
      Cardinal.mk (Condition I) + 1 ≤ Cardinal.continuum + 1 :=
        by simpa only [add_comm] using add_le_add_right (condition_cardinal_le.trans hI) 1
      _ = Cardinal.continuum := Cardinal.add_eq_left Cardinal.aleph0_le_continuum
        (Cardinal.one_le_aleph0.trans Cardinal.aleph0_le_continuum)
  calc
    Cardinal.mk (Algebra I) ≤ Cardinal.mk (ℕ → Option (Condition I)) :=
      Cardinal.mk_le_of_surjective sequenceValue_surjective
    _ = Cardinal.mk (Option (Condition I)) ^ Cardinal.aleph0 := by
      simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id', Cardinal.lift_aleph0]
    _ ≤ Cardinal.continuum ^ Cardinal.aleph0 := Cardinal.power_le_power_right hc
    _ = Cardinal.continuum := Cardinal.continuum_power_aleph0

end Scotts.Cohen
end Mod_Scotts_Cohen_Cardinality

section Mod_Scotts_Cohen_Support
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable coordinate support of Cohen Boolean values

Support here is literal dependence on coordinates in the product space. The
proof uses countable suprema of finite cylinders and the fact that closure and
complement preserve coordinate support. It does not identify a forcing name
with a ground-model name or assume a forcing-theoretic support lemma.
-/

open Set Flypitch Flypitch.RegularOpens

namespace Scotts.Cohen

universe u
variable {I : Type u}

/-- A set of points depends only on the indicated coordinates. -/
def Supports (s : Set I) (U : Set (Set I)) : Prop :=
  ∀ x y : Set I, (∀ i ∈ s, (i ∈ x ↔ i ∈ y)) → (x ∈ U ↔ y ∈ U)

theorem Supports.mono {s t : Set I} {U : Set (Set I)}
    (h : Supports s U) (hst : s ⊆ t) : Supports t U :=
  fun x y hxy => h x y fun i hi => hxy i (hst hi)

theorem Supports.compl {s : Set I} {U : Set (Set I)}
    (h : Supports s U) : Supports s Uᶜ :=
  fun x y hxy => not_congr (h x y hxy)

theorem Supports.iUnion {ι : Sort*} {s : Set I} {U : ι → Set (Set I)}
    (h : ∀ j, Supports s (U j)) : Supports s (⋃ j, U j) := by
  intro x y hxy
  simp only [Set.mem_iUnion]
  exact exists_congr fun j => h j x y hxy

/-- Flip a fixed set of coordinates; this is a homeomorphism of the product. -/
noncomputable def toggle (t : Set I) (x : Set I) : Set I := by
  classical
  exact {i | if i ∈ t then i ∉ x else i ∈ x}

theorem toggle_involutive (t : Set I) : Function.Involutive (toggle t) := by
  classical
  intro x
  ext i
  by_cases hi : i ∈ t <;> simp [toggle, hi]

theorem toggle_continuous (t : Set I) : Continuous (toggle t) := by
  classical
  apply continuous_pi
  intro i
  change Continuous (fun x : I → Prop => if i ∈ t then ¬x i else x i)
  by_cases hi : i ∈ t
  · simpa only [if_pos hi, Function.comp_def] using
      ((continuous_of_discreteTopology : Continuous (fun p : Prop => ¬p)).comp
        (continuous_apply i : Continuous (fun x : Set I => x i)))
  · simpa only [if_neg hi] using
      (continuous_apply i : Continuous (fun x : Set I => x i))

noncomputable def toggleHomeomorph (t : Set I) : Set I ≃ₜ Set I where
  toFun := toggle t
  invFun := toggle t
  left_inv := toggle_involutive t
  right_inv := toggle_involutive t
  continuous_toFun := toggle_continuous t
  continuous_invFun := toggle_continuous t

theorem Supports.toggle_preimage {s t : Set I} {U : Set (Set I)}
    (h : Supports s U) (hst : Disjoint s t) : toggle t ⁻¹' U = U := by
  classical
  ext x
  apply h
  intro i hi
  have hit : i ∉ t := fun hit => Set.disjoint_left.mp hst hi hit
  simp [toggle, hit]

/-- Closure does not introduce dependence on any new coordinates. -/
theorem Supports.closure {s : Set I} {U : Set (Set I)}
    (h : Supports s U) : Supports s (closure U) := by
  classical
  intro x y hxy
  let t : Set I := {i | ¬ (i ∈ x ↔ i ∈ y)}
  have hst : Disjoint s t := Set.disjoint_left.mpr fun i hi hit => hit (hxy i hi)
  have hpre := (toggleHomeomorph t).preimage_closure U
  have hU : (toggleHomeomorph t) ⁻¹' U = U := h.toggle_preimage hst
  rw [hU] at hpre
  have htoggle : toggle t x = y := by
    ext i
    by_cases hx : i ∈ x <;> by_cases hy : i ∈ y <;> simp [toggle, t, hx, hy]
  have heq := Set.ext_iff.mp hpre x
  change (toggle t x ∈ _root_.closure U ↔ x ∈ _root_.closure U) at heq
  rwa [htoggle, Iff.comm] at heq

theorem Supports.perp {s : Set I} {U : Set (Set I)}
    (h : Supports s U) : Supports s (Flypitch.perp U) :=
  h.closure.compl

theorem Condition.supports_cylinder (p : Condition I) :
    Supports (↑p.positive ∪ ↑p.negative) p.cylinder := by
  intro x y hxy
  exact p.cylinder_agreement fun i hi => hxy i hi

/-- Every Cohen Boolean value is determined by countably many coordinates. -/
theorem exists_countable_support (b : Algebra I) :
    ∃ s : Set I, s.Countable ∧ Supports s b.val := by
  classical
  let P := {p : Condition I // p.value ≤ b}
  obtain ⟨a, hac, ha⟩ := exists_countable_iSup_eq (ccc I) (fun p : P => p.val.value)
  let s : Set I := ⋃ p ∈ a, (↑p.val.positive ∪ ↑p.val.negative : Set I)
  have hsc : s.Countable := hac.biUnion fun p _ =>
    p.val.positive.countable_toSet.union p.val.negative.countable_toSet
  have hb : b = ⨆ p ∈ a, p.val.value := (eq_iSup_conditions b).trans ha.symm
  have hcyl : ∀ p : P, p ∈ a → Supports s p.val.cylinder := by
    intro p hp
    apply p.val.supports_cylinder.mono
    intro i hi
    exact Set.mem_iUnion.mpr ⟨p, Set.mem_iUnion.mpr ⟨hp, hi⟩⟩
  have hu : Supports s (⋃ p ∈ a, p.val.cylinder) :=
    Supports.iUnion fun p => Supports.iUnion fun hp => hcyl p hp
  refine ⟨s, hsc, ?_⟩
  rw [hb]
  have hsup : (⨆ p ∈ a, p.val.value : Algebra I) =
      sSup (Set.range (fun p : a => p.val.val.value)) := by
    simp only [sSup_range, iSup_subtype]
  rw [hsup, sSup_val]
  have hunion : ⋃₀ ((fun x : Algebra I => x.val) '' Set.range (fun p : a => p.val.val.value)) =
      ⋃ p ∈ a, p.val.cylinder := by
    ext x
    simp only [Set.mem_sUnion, Set.mem_image, Set.mem_range, Set.mem_iUnion]
    constructor
    · rintro ⟨_, ⟨_, ⟨p, rfl⟩, rfl⟩, hx⟩
      exact ⟨p.val, p.property, hx⟩
    · rintro ⟨p, hp, hx⟩
      exact ⟨p.val.cylinder, ⟨p.val.value, ⟨⟨p, hp⟩, rfl⟩, rfl⟩, hx⟩
  change Supports s (Flypitch.perp (Flypitch.perp
    (⋃₀ ((fun x : Algebra I => x.val) '' Set.range (fun p : a => p.val.val.value)))))
  rw [hunion]
  exact hu.perp.perp

end Scotts.Cohen
end Mod_Scotts_Cohen_Support

section Mod_Scotts_Forcing_BooleanComposition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Boolean semantics of capture-free predicate insertion.  The auxiliary ordinary
structure below is used only to interpret terms. Equality and relation values in
formulas are Boolean values, not equality or truth in that ordinary structure. -/

open FirstOrder FirstOrder.Language
open Erdos501.FOL Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanComposition

set_option backward.isDefEq.respectTransparency false

namespace Semantics

universe u v w z
variable {K : FirstOrder.Language.{u, v}} {M : Type w} [K.Structure M]
  {δ : Type z} [CompleteBooleanAlgebra δ]

noncomputable def value (eqv : M → M → δ)
    (relv : ∀ {n}, K.Relations n → (Fin n → M) → δ) :
    ∀ {α : Type*} {n}, K.BoundedFormula α n → (α → M) → (Fin n → M) → δ
  | _, _, .falsum, _, _ => ⊥
  | _, _, .equal t s, v, xs => eqv (t.realize (Sum.elim v xs)) (s.realize (Sum.elim v xs))
  | _, _, .rel R ts, v, xs => relv R (fun i => (ts i).realize (Sum.elim v xs))
  | _, _, .imp φ ψ, v, xs => imp (value eqv relv φ v xs) (value eqv relv ψ v xs)
  | _, _, .all φ, v, xs => ⨅ a : M, value eqv relv φ v (Fin.snoc xs a)

variable (eqv : M → M → δ) (relv : ∀ {n}, K.Relations n → (Fin n → M) → δ)
variable {α γ : Type*} {n : ℕ}

theorem value_mapTermRel_id
    {ft : ∀ n, K.Term (α ⊕ Fin n) → K.Term (γ ⊕ Fin n)}
    {φ : K.BoundedFormula α n} {v : α → M} {v' : γ → M} {xs : Fin n → M}
    (h : ∀ n (t : K.Term (α ⊕ Fin n)) (xs : Fin n → M),
      (ft n t).realize (Sum.elim v' xs) = t.realize (Sum.elim v xs)) :
    value eqv relv (φ.mapTermRel ft (fun _ => id) (fun _ => id)) v' xs =
      value eqv relv φ v xs := by
  induction φ with
  | falsum => simp [BoundedFormula.mapTermRel, value]
  | equal => simp [BoundedFormula.mapTermRel, value, h]
  | rel => simp [BoundedFormula.mapTermRel, value, h]
  | imp _ _ ih₁ ih₂ => simp [BoundedFormula.mapTermRel, value, ih₁, ih₂]
  | all _ ih => simp only [BoundedFormula.mapTermRel, value, ih, id]

theorem value_relabel {m : ℕ} (φ : K.BoundedFormula α n)
    (g : α → γ ⊕ Fin m) (v : γ → M) (xs : Fin (m + n) → M) :
    value eqv relv (φ.relabel g) v xs =
      value eqv relv φ (Sum.elim v (xs ∘ Fin.castAdd n) ∘ g) (xs ∘ Fin.natAdd m) := by
  induction φ with
  | falsum => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, value]
  | equal => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, value]
  | rel => simp [BoundedFormula.relabel, BoundedFormula.mapTermRel, value]
  | imp _ _ ih₁ ih₂ => simp [BoundedFormula.relabel_imp, value, ih₁, ih₂]
  | all _ ih =>
    simp only [BoundedFormula.relabel_all, value, ih,
      Fin.snoc_comp_castAdd, Fin.snoc_comp_natAdd]

theorem value_subst (φ : K.BoundedFormula α n) (tf : α → K.Term γ)
    (v : γ → M) (xs : Fin n → M) :
    value eqv relv (φ.subst tf) v xs =
      value eqv relv φ (fun a => (tf a).realize v) xs := by
  apply value_mapTermRel_id
  intro n t x
  rw [Term.realize_subst]
  congr 1
  funext a
  cases a with
  | inl a => simp only [Sum.elim_inl, Function.comp_apply, Term.realize_relabel,
      Sum.elim_comp_inl]
  | inr a => rfl

theorem value_formula_relabel (φ : K.Formula α) (g : α → γ) (v : γ → M) :
    value eqv relv (φ.relabel g) v Fin.elim0 =
      value eqv relv φ (v ∘ g) Fin.elim0 := by
  rw [Formula.relabel, value_relabel]
  congr 1

theorem value_formula_relabel_sumInr (φ : K.Formula (Fin n))
    (v : α → M) (xs : Fin n → M) :
    value eqv relv (BoundedFormula.relabel (Sum.inr : Fin n → α ⊕ Fin n) φ) v xs =
      value eqv relv φ xs Fin.elim0 := by
  rw [value_relabel]
  congr 1
  exact Subsingleton.elim _ _

theorem value_toFormula (φ : K.BoundedFormula α n) (v : α ⊕ Fin n → M) :
    value eqv relv φ.toFormula v Fin.elim0 =
      value eqv relv φ (v ∘ Sum.inl) (v ∘ Sum.inr) := by
  induction φ with
  | falsum => simp [BoundedFormula.toFormula, value]
  | equal => simp [BoundedFormula.toFormula, Term.equal, Term.bdEqual, value]
  | rel => simp [BoundedFormula.toFormula, Relations.formula, Relations.boundedFormula, value]
  | imp _ _ ih₁ ih₂ => simp only [BoundedFormula.toFormula, value, ih₁, ih₂]
  | all _ ih =>
    rw [BoundedFormula.toFormula, value, value]
    apply iInf_congr; intro a
    have h := ih (Sum.elim (v ∘ Sum.inl) (Fin.snoc (v ∘ Sum.inr) a))
    simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
    rw [← h, value_relabel]
    simp only [Function.comp_def]
    congr 1
    · funext x
      cases x with
      | inl x => simp
      | inr x =>
        refine Fin.lastCases ?_ (fun i => ?_) x
        · simp [Fin.snoc]
        · simp only [Fin.castSucc, Sum.elim_inr,
            finSumFinEquiv_symm_apply_castAdd, Sum.map_inl, Sum.elim_inl]
          rw [← Fin.castSucc]
          simp
    · exact Subsingleton.elim _ _

theorem value_freeFormula {k : ℕ} (φ : K.BoundedFormula Empty k) (xs : Fin k → M) :
    value eqv relv (Scotts.FOL.Composition.freeFormula φ) xs Fin.elim0 =
      value eqv relv φ Empty.elim xs := by
  rw [Scotts.FOL.Composition.freeFormula, value_formula_relabel, value_toFormula]
  congr 1
  exact Subsingleton.elim _ _

theorem value_insertFormula {k : ℕ} (φ : K.BoundedFormula Empty k)
    (ts : Fin k → K.Term (Empty ⊕ Fin n)) (xs : Fin n → M) :
    value eqv relv (Scotts.FOL.Composition.insertFormula φ ts) Empty.elim xs =
      value eqv relv φ Empty.elim
        (fun i => (ts i).realize (Sum.elim Empty.elim xs)) := by
  rw [Scotts.FOL.Composition.insertFormula, value_formula_relabel_sumInr, value_subst,
    value_freeFormula]
  simp only [Term.realize_relabel]
  congr 1
  funext i
  congr 1
  funext j
  cases j with
  | inl e => exact e.elim
  | inr j => rfl

end Semantics

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- This structure supplies the actual Boolean universe's term functions only.
The Boolean semantics of formulas below uses Boolean equality and membership. -/
@[reducible] noncomputable def termStructure : L.Structure (bSet β) where
  funMap f xs := (V β).fun_map (funcToF f) (dvecOfFn xs)
  RelMap r xs := (V β).rel_map (relToF r) (dvecOfFn xs) = ⊤

attribute [local instance] termStructure

@[simp] theorem termStructure_funMap {n : ℕ} (f : Func n) (xs : Fin n → bSet β) :
    Structure.funMap (L := L) (M := bSet β) f xs =
      (V β).fun_map (funcToF f) (dvecOfFn xs) := rfl

theorem value_trT {n : ℕ} (v : Empty → bSet β) (xs : Fin n → bSet β) :
    ∀ t : L.Term (Empty ⊕ Fin n),
      Term.realize (Sum.elim v xs) t =
        boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT t) .nil
  | .var (.inl e) => e.elim
  | .var (.inr ⟨ℓ, h⟩) => by
    simp only [Term.realize, Sum.elim_inr, trT, boolean_realize_bounded_term]
    exact (dvecOfCtx_nth xs ℓ h).symm
  | .func Func.emptyset ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_zero]
    rfl
  | .func Func.omega ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_zero]
    rfl
  | .func Func.powerset ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_one, value_trT v xs (ts 0)]
    rfl
  | .func Func.union ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_one, value_trT v xs (ts 0)]
    rfl
  | .func Func.pair ts => by
    simp only [Term.realize, trT, termStructure_funMap, dvecOfFn_two,
      value_trT v xs (ts 0), value_trT v xs (ts 1)]
    rfl

noncomputable def relationValue {n : ℕ} (r : L.Relations n) (xs : Fin n → bSet β) : β :=
  (V β).rel_map (relToF r) (dvecOfFn xs)

theorem value_tr (v : Empty → bSet β) :
    ∀ {n : ℕ} (φ : L.BoundedFormula Empty n) (xs : Fin n → bSet β),
      Semantics.value (fun x y => x =ᴮ y) relationValue φ v xs =
        boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs) (tr φ) .nil
  | _, .falsum, _ => by simp [Semantics.value, tr]
  | _, .equal t s, xs => by
    simp only [Semantics.value, tr, boolean_realize_bounded_formula, V_eq, value_trT]
  | _, .rel Rel.mem ts, xs => by
    simp only [Semantics.value, tr, relationValue, dvecOfFn_two, value_trT v xs (ts 0),
      value_trT v xs (ts 1)]
    rfl
  | _, .imp φ ψ, xs => by
    simp only [Semantics.value, tr, boolean_realize_bounded_formula,
      value_tr v φ xs, value_tr v ψ xs]
  | _, .all φ, xs => by
    simp only [Semantics.value, tr, boolean_realize_bounded_formula, V_forall]
    apply iInf_congr; intro a
    rw [value_tr v φ (Fin.snoc xs a), dvecOfCtx_snoc]

/-- Capture-free insertion computes exactly in the actual Boolean-valued universe. -/
theorem insertFormula_realize {k n : ℕ} (φ : L.BoundedFormula Empty k)
    (ts : Fin k → L.Term (Empty ⊕ Fin n)) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.insertFormula φ ts)) .nil =
    boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx (fun i => boolean_realize_bounded_term (S := V β)
        (dvecOfCtx xs) (trT (ts i)) .nil)) (tr φ) .nil := by
  rw [← value_tr Empty.elim, Semantics.value_insertFormula]
  simp only [value_trT, value_tr]

theorem predicateF_realize {k n : ℕ} (φ : L.BoundedFormula Empty k)
    (ts : Fin k → Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ts n)) .nil =
    boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx (fun i => boolean_realize_bounded_term (S := V β)
        (dvecOfCtx xs) (trT (ts i n)) .nil)) (tr φ) .nil :=
  insertFormula_realize φ _ xs

theorem predicateF_one_realize {n : ℕ} (φ : L.BoundedFormula Empty 1)
    (t : Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ![t] n)) .nil =
    boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t n)) .nil])
      (tr φ) .nil := by
  rw [predicateF_realize]
  congr 2
  funext i; fin_cases i; rfl

theorem predicateF_two_realize {n : ℕ} (φ : L.BoundedFormula Empty 2)
    (t₀ t₁ : Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ![t₀, t₁] n)) .nil =
    boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t₀ n)) .nil,
        boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t₁ n)) .nil])
      (tr φ) .nil := by
  rw [predicateF_realize]
  congr 2
  funext i; fin_cases i <;> rfl

theorem predicateF_four_realize {n : ℕ} (φ : L.BoundedFormula Empty 4)
    (t₀ t₁ t₂ t₃ : Tm) (xs : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β) (dvecOfCtx xs)
      (tr (Scotts.FOL.Composition.predicateF φ ![t₀, t₁, t₂, t₃] n)) .nil =
    boolean_realize_bounded_formula (S := V β)
      (dvecOfCtx ![boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t₀ n)) .nil,
        boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t₁ n)) .nil,
        boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t₂ n)) .nil,
        boolean_realize_bounded_term (S := V β) (dvecOfCtx xs) (trT (t₃ n)) .nil])
      (tr φ) .nil := by
  rw [predicateF_realize]
  congr 2
  funext i; fin_cases i <;> rfl

end Scotts.Forcing.BooleanComposition
end Mod_Scotts_Forcing_BooleanComposition

section Mod_Scotts_Cohen_SmallFamilies
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Countable mixture codes for members of arbitrary-rank families

The enumeration index is arbitrary: in the intended application it has cardinality aleph one.
The enumerated names and their members have unrestricted rank. The countable chain condition
makes each individual member a countable compatible mixture of enumeration entries. This is
the name-counting input to the small-index argument, not a small-index theorem or a claim that
arbitrary-rank names have countable coordinate support.
-/

open bSet
open scoped Flypitch

namespace Scotts.Cohen

universe u
variable {β : Type u} [NontrivialCompleteBooleanAlgebra β] {ι : Type u}

/-- The actual Boolean-valued family enumerated by `e`; entries can have any rank. -/
noncomputable def familyName (e : ι → bSet β) : bSet β :=
  .mk ι e (fun _ => ⊤)

theorem mem_familyName (e : ι → bSet β) (x : bSet β) :
    x ∈ᴮ familyName e = ⨆ i, x =ᴮ e i := by
  simp only [familyName, bSet.mem, top_inf_eq]

/-- Equality coefficients of a single name are compatible, without needing disjointification. -/
theorem equality_coefficients_compatible (e : ι → bSet β) (x : bSet β) (i j : ι) :
    (x =ᴮ e i) ⊓ (x =ᴮ e j) ≤ e i =ᴮ e j :=
  bv_trans (bv_symm inf_le_left) inf_le_right

/-- A countable subfamily of the equality coefficients covers the whole membership value. -/
theorem exists_countable_member_cover (hccc : CCC β) (e : ι → bSet β) (x : bSet β) :
    ∃ s : Set ι, s.Countable ∧ (⨆ i : s, x =ᴮ e i) = x ∈ᴮ familyName e := by
  obtain ⟨s, hs, hsup⟩ := exists_countable_iSup_eq hccc (fun i => x =ᴮ e i)
  exact ⟨s, hs, by rw [iSup_subtype, hsup, mem_familyName]⟩

/-- Every total member is equal at the top Boolean value to a countable compatible mixture.
Only the selected entries are countable; the original family need not be countable. -/
theorem exists_countable_member_mixture (hccc : CCC β) (e : ι → bSet β) (x : bSet β)
    (hx : (⊤ : β) ≤ x ∈ᴮ familyName e) :
    ∃ s : Set ι, s.Countable ∧
      (⊤ : β) ≤ x =ᴮ mixture (fun i : s => x =ᴮ e i) (fun i : s => e i) := by
  obtain ⟨s, hs, hcover⟩ := exists_countable_member_cover hccc e x
  refine ⟨s, hs, ?_⟩
  apply (hx.trans_eq hcover.symm).trans
  apply iSup_le
  intro i
  apply bv_trans le_rfl
  apply bv_symm
  exact mixing_lemma' (fun j : s => x =ᴮ e j) (fun j : s => e j)
    (fun j k => equality_coefficients_compatible e x j k) i

/-- A code with a fixed countable domain for a mixture of entries of an arbitrary family.
The lift accommodates names and Boolean algebras in any universe. -/
noncomputable def codedMixture (e : ι → bSet β) (code : ℕ → β × ι) : bSet β :=
  mixture (fun n : ULift.{u} ℕ => (code n.down).1)
    (fun n : ULift.{u} ℕ => e (code n.down).2)

/-- Every total member has a code in `(β × ι)^ℕ`, with equality at the top Boolean value.
This coding statement retains arbitrary-rank entries and places no countability bound on `ι`. -/
theorem exists_member_code (hccc : CCC β) (e : ι → bSet β) (x : bSet β)
    (hx : (⊤ : β) ≤ x ∈ᴮ familyName e) :
    ∃ code : ℕ → β × ι, (⊤ : β) ≤ x =ᴮ codedMixture e code := by
  classical
  obtain ⟨s, hs, hcover⟩ := exists_countable_member_cover hccc e x
  have hsne : s.Nonempty := by
    by_contra hn
    have hempty : s = ∅ := Set.not_nonempty_iff_eq_empty.mp hn
    have hbot : x ∈ᴮ familyName e = ⊥ := by
      rw [← hcover, hempty]
      simp
    exact top_ne_bot (le_antisymm (hbot ▸ hx) bot_le)
  obtain ⟨f, hf⟩ := hs.exists_surjective hsne
  let code : ℕ → β × ι := fun n => (x =ᴮ e (f n), (f n).val)
  refine ⟨code, ?_⟩
  have hcover' : (⨆ n : ULift.{u} ℕ, x =ᴮ e (f n.down)) = x ∈ᴮ familyName e := by
    calc
      (⨆ n : ULift.{u} ℕ, x =ᴮ e (f n.down)) = ⨆ n : ℕ, x =ᴮ e (f n) :=
        (Equiv.ulift : ULift.{u} ℕ ≃ ℕ).iSup_comp (g := fun n => x =ᴮ e (f n))
      _ = ⨆ i : s, x =ᴮ e i := hf.iSup_comp (fun i : s => x =ᴮ e i)
      _ = x ∈ᴮ familyName e := hcover
  apply (hx.trans_eq hcover'.symm).trans
  apply iSup_le
  intro n
  apply bv_trans le_rfl
  apply bv_symm
  exact mixing_lemma' _ _
    (fun i j => equality_coefficients_compatible e x (f i.down) (f j.down)) n

/-- The actual name action preserves membership in a family fixed up to Boolean equality.
No literal syntactic invariance of the family name is required. -/
theorem mapName_mem_of_family_invariant (σ : β ≃o β) (A x : bSet β)
    (hA : (⊤ : β) ≤ Scotts.Forcing.mapName σ A =ᴮ A)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    (⊤ : β) ≤ Scotts.Forcing.mapName σ x ∈ᴮ A := by
  apply subst_congr_mem_right' hA
  rw [Scotts.Forcing.mapName_mem]
  simpa only [map_top] using σ.monotone hx

/-- The orbit of any total member of an invariant enumerated family is represented by the
same set of countable mixture codes. The action is the recursive action on actual `bSet` names. -/
theorem exists_orbit_member_code (hccc : CCC β) (σ : β ≃o β)
    (e : ι → bSet β) (A x : bSet β)
    (he : (⊤ : β) ≤ A =ᴮ familyName e)
    (hA : (⊤ : β) ≤ Scotts.Forcing.mapName σ A =ᴮ A)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    ∃ code : ℕ → β × ι,
      (⊤ : β) ≤ Scotts.Forcing.mapName σ x =ᴮ codedMixture e code := by
  apply exists_member_code hccc
  exact subst_congr_mem_right' he (mapName_mem_of_family_invariant σ A x hA hx)

/-- Top-forced equality classes of total members of an actual family name. The quotient
retains the entire universe of `bSet` names; no bound on ranks is imposed. -/
def MemberClasses (A : bSet β) :=
  {q : Quotient (b_setoid (⊤ : β)) //
    b_setoid_mem (⊤ : β) q (Quotient.mk (b_setoid (⊤ : β)) A)}

theorem exists_member_class_code (hccc : CCC β) (e : ι → bSet β) (A : bSet β)
    (he : (⊤ : β) ≤ A =ᴮ familyName e) (q : MemberClasses A) :
    ∃ code : ℕ → β × ι,
      q.val = Quotient.mk (b_setoid (⊤ : β)) (codedMixture e code) := by
  obtain ⟨q, hq⟩ := q
  induction q using Quotient.inductionOn with
  | h x =>
    obtain ⟨code, hcode⟩ := exists_member_code hccc e x (subst_congr_mem_right' he hq)
    exact ⟨code, bv_cc_mk hcode⟩

/-- The entire set of top-forced member classes embeds into the set of countable codes.
This is an embedding across universes: actual names are one universe larger than the Boolean
algebra. In particular it does not confuse small real names with arbitrary-rank members. -/
noncomputable def memberClassEmbedding (hccc : CCC β) (e : ι → bSet β) (A : bSet β)
    (he : (⊤ : β) ≤ A =ᴮ familyName e) : MemberClasses A ↪ (ℕ → β × ι) where
  toFun q := (exists_member_class_code hccc e A he q).choose
  inj' := by
    intro q r h
    apply Subtype.ext
    exact (exists_member_class_code hccc e A he q).choose_spec |>.trans
      ((congrArg (fun code => Quotient.mk (b_setoid (⊤ : β)) (codedMixture e code)) h).trans
        (exists_member_class_code hccc e A he r).choose_spec.symm)

/-- The universe-correct cardinal bound used before applying the small-index theorem. -/
theorem memberClasses_cardinal_le (hccc : CCC β) (e : ι → bSet β) (A : bSet β)
    (he : (⊤ : β) ≤ A =ᴮ familyName e) :
    Cardinal.lift.{u} (Cardinal.mk (MemberClasses A)) ≤
      Cardinal.lift.{u + 1} (Cardinal.mk (ℕ → β × ι)) :=
  Cardinal.lift_mk_le_lift_mk_of_injective (memberClassEmbedding hccc e A he).injective

/-- A Boolean automorphism fixing the family modulo forced equality acts on its actual
member classes. Covariance proves well-definedness on the equality quotient. -/
noncomputable def mapMemberClass (σ : β ≃o β) (A : bSet β)
    (hA : (⊤ : β) ≤ Scotts.Forcing.mapName σ A =ᴮ A) : MemberClasses A → MemberClasses A :=
  fun q => ⟨Quotient.map (Scotts.Forcing.mapName σ)
    (by
      intro x y hxy
      change (⊤ : β) ≤ Scotts.Forcing.mapName σ x =ᴮ Scotts.Forcing.mapName σ y
      rw [Scotts.Forcing.mapName_bv_eq]
      simpa only [map_top] using σ.monotone hxy) q.val, by
        obtain ⟨q, hq⟩ := q
        induction q using Quotient.inductionOn with
        | h x => exact mapName_mem_of_family_invariant σ A x hA hq⟩

theorem mapMemberClass_mk (σ : β ≃o β) (A x : bSet β)
    (hA : (⊤ : β) ≤ Scotts.Forcing.mapName σ A =ᴮ A)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    (mapMemberClass σ A hA ⟨Quotient.mk (b_setoid (⊤ : β)) x, hx⟩).val =
      Quotient.mk (b_setoid (⊤ : β)) (Scotts.Forcing.mapName σ x) := rfl

/-- Stabilizing a member class means precisely top-forced equality of actual names,
rather than literal equality of names or equality in one selected generic extension. -/
theorem mapMemberClass_mk_eq_iff (σ : β ≃o β) (A x : bSet β)
    (hA : (⊤ : β) ≤ Scotts.Forcing.mapName σ A =ᴮ A)
    (hx : (⊤ : β) ≤ x ∈ᴮ A) :
    mapMemberClass σ A hA ⟨Quotient.mk (b_setoid (⊤ : β)) x, hx⟩ =
      ⟨Quotient.mk (b_setoid (⊤ : β)) x, hx⟩ ↔
        (⊤ : β) ≤ Scotts.Forcing.mapName σ x =ᴮ x := by
  constructor
  · intro h
    exact bv_cc_mk_iff.mpr (congrArg Subtype.val h)
  · intro h
    exact Subtype.ext (bv_cc_mk h)

end Scotts.Cohen
end Mod_Scotts_Cohen_SmallFamilies

section Mod_Scotts_Forcing_ExpandedFormulaAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Automorphism covariance for the actual expanded Boolean set structure

The five function symbols of `L_ZFC` are interpreted exactly as in Flypitch's `V β`.
Powerset and union commute with the recursive action up to Boolean equality at top.
This suffices for covariance of every formula, without transferring standard-set
semantic equivalences to Boolean models.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.Expanded

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

@[simp] theorem mapName_empty (σ : β ≃o β) : mapName σ (∅ : bSet β) = ∅ := by
  change bSet.mk PEmpty _ _ = bSet.mk PEmpty _ _
  congr 1 <;> funext i <;> exact i.elim

@[simp] theorem mapName_insert1 (σ : β ≃o β) (x y : bSet β) :
    mapName σ (bSet.insert1 x y) = bSet.insert1 (mapName σ x) (mapName σ y) := by
  cases y with
  | mk α A B =>
    simp only [bSet.insert1, bSet.insert, mapName_mk]
    congr 1
    · funext i; cases i <;> rfl
    · funext i; cases i with
      | none => exact map_top σ
      | some i => rfl

@[simp] theorem mapName_pair (σ : β ≃o β) (x y : bSet β) :
    mapName σ (pair x y) = pair (mapName σ x) (mapName σ y) := by
  change mapName σ (bSet.insert1 (bSet.insert1 x ∅)
    (bSet.insert1 (bSet.insert1 x (bSet.insert1 y ∅)) ∅)) = _
  rw [mapName_insert1, mapName_insert1, mapName_insert1, mapName_insert1,
    mapName_insert1, mapName_empty]
  rfl

private theorem equal_of_mem_equal {x y : bSet β}
    (h : ∀ z, z ∈ᴮ x = z ∈ᴮ y) : (⊤ : β) ≤ x =ᴮ y := by
  apply mem_ext
  · apply le_iInf; intro z; rw [h z, ← _root_.deduction]; exact inf_le_right
  · apply le_iInf; intro z; rw [h z, ← _root_.deduction]; exact inf_le_right

private theorem mem_powerset_value (x y : bSet β) :
    x ∈ᴮ bv_powerset y = x ⊆ᴮ y :=
  le_antisymm (bv_powerset_spec.mpr le_rfl) (bv_powerset_spec.mp le_rfl)

theorem mapName_powerset (σ : β ≃o β) (x : bSet β) :
    (⊤ : β) ≤ mapName σ (bv_powerset x) =ᴮ bv_powerset (mapName σ x) := by
  apply equal_of_mem_equal
  intro z
  obtain ⟨w, rfl⟩ := (nameEquiv σ).surjective z
  change mapName σ w ∈ᴮ mapName σ (bv_powerset x) = _
  rw [mapName_mem, mem_powerset_value, mem_powerset_value]
  exact (mapName_subset σ w x).symm

private theorem mem_union_value (x y : bSet β) :
    x ∈ᴮ bv_union y = ⨆ z : bSet β, z ∈ᴮ y ⊓ x ∈ᴮ z :=
  le_antisymm ((bv_union_spec_split y x).mp le_rfl)
    ((bv_union_spec_split y x).mpr le_rfl)

theorem mapName_union (σ : β ≃o β) (x : bSet β) :
    (⊤ : β) ≤ mapName σ (bv_union x) =ᴮ bv_union (mapName σ x) := by
  apply equal_of_mem_equal
  intro z
  obtain ⟨w, rfl⟩ := (nameEquiv σ).surjective z
  change mapName σ w ∈ᴮ mapName σ (bv_union x) = _
  rw [mapName_mem, mem_union_value, mem_union_value, OrderIso.map_iSup]
  calc
    _ = ⨆ y : bSet β, mapName σ y ∈ᴮ mapName σ x ⊓
        mapName σ w ∈ᴮ mapName σ y := by
      apply iSup_congr
      intro y
      exact (σ.map_inf _ _).trans (congrArg₂ (· ⊓ ·)
        (mapName_mem σ y x).symm (mapName_mem σ w y).symm)
    _ = _ := by
      exact (nameEquiv σ).iSup_comp (g := fun z : bSet β =>
        z ∈ᴮ mapName σ x ⊓ mapName σ w ∈ᴮ z)

private theorem mem_value_congr_top {x y x' y' : bSet β}
    (hx : (⊤ : β) ≤ x =ᴮ x') (hy : (⊤ : β) ≤ y =ᴮ y') :
    x ∈ᴮ y = x' ∈ᴮ y' := by
  apply le_antisymm
  · exact mem_congr (le_top.trans hx) (le_top.trans hy) le_rfl
  · exact mem_congr (le_top.trans (bv_symm hx)) (le_top.trans (bv_symm hy)) le_rfl

private theorem eq_value_congr_top {x y x' y' : bSet β}
    (hx : (⊤ : β) ≤ x =ᴮ x') (hy : (⊤ : β) ≤ y =ᴮ y') :
    x =ᴮ y = x' =ᴮ y' := by
  apply le_antisymm
  · exact bv_trans (le_top.trans (bv_symm hx)) (bv_trans le_rfl (le_top.trans hy))
  · exact bv_trans (le_top.trans hx) (bv_trans le_rfl (le_top.trans (bv_symm hy)))

theorem function_covariance (σ : β ≃o β) {n} (f : L_ZFC.functions n)
    (xs : DVec (bSet β) n) :
    (⊤ : β) ≤ (V β).fun_map f (DVec.map (mapName σ) xs) =ᴮ
      mapName σ ((V β).fun_map f xs) := by
  cases f with
  | emptyset =>
      change (⊤ : β) ≤ (∅ : bSet β) =ᴮ mapName σ ∅
      rw [mapName_empty]
      exact bv_refl
  | ω => simpa only [V, bSet_model_fun_map, mapName_omega] using
      (bv_refl : (⊤ : β) ≤ (omega : bSet β) =ᴮ omega)
  | pr =>
    match xs with
    | .cons x (.cons y .nil) =>
      simp only [V, bSet_model_fun_map, DVec.map, mapName_pair]
      exact bv_refl
  | P =>
    match xs with
    | .cons x .nil => exact bv_symm (mapName_powerset σ x)
  | Union =>
    match xs with
    | .cons x .nil => exact bv_symm (mapName_union σ x)

private theorem args_refl {n} (xs : DVec (bSet β) n) :
    (⊤ : β) ≤ (DVec.map2 (fun x y => x =ᴮ y) xs xs).fInf := by
  induction xs with
  | nil => exact le_rfl
  | cons x xs ih => exact le_inf bv_refl ih

/-- Terms commute with the action up to top Boolean equality; the stronger statement
allows already congruent arguments, as needed for nested function applications. -/
theorem boundedTerm_covariance_congr (σ : β ≃o β) :
    ∀ {n l} (v : DVec (bSet β) n) (t : bounded_preterm L_ZFC n l)
      (xs ys : DVec (bSet β) l),
      (⊤ : β) ≤ (DVec.map2 (fun x y => x =ᴮ y) ys (DVec.map (mapName σ) xs)).fInf →
      (⊤ : β) ≤
        boolean_realize_bounded_term (S := V β) (DVec.map (mapName σ) v) t ys =ᴮ
          mapName σ (boolean_realize_bounded_term (S := V β) v t xs)
  | _, _, v, .bd_var k, _, _, _ => by
      change (⊤ : β) ≤ (DVec.map (mapName σ) v).nth k.val k.isLt =ᴮ
        mapName σ (v.nth k.val k.isLt)
      rw [DVec.map_nth]
      exact bv_refl
  | _, _, _, .bd_func f, xs, ys, hargs =>
      bv_trans (hargs.trans ((V β).fun_congr f ys (DVec.map (mapName σ) xs)))
        (function_covariance σ f xs)
  | _, _, v, .bd_app t s, xs, ys, hargs => by
      exact boundedTerm_covariance_congr σ v t
        (.cons (boolean_realize_bounded_term (S := V β) v s .nil) xs)
        (.cons (boolean_realize_bounded_term (S := V β) (DVec.map (mapName σ) v)
          s .nil) ys)
        (le_inf (boundedTerm_covariance_congr σ v s .nil .nil le_rfl) hargs)

theorem boundedTerm_covariance (σ : β ≃o β) {n l} (v : DVec (bSet β) n)
    (t : bounded_preterm L_ZFC n l) (xs : DVec (bSet β) l) :
    (⊤ : β) ≤
      boolean_realize_bounded_term (S := V β) (DVec.map (mapName σ) v) t
        (DVec.map (mapName σ) xs) =ᴮ
      mapName σ (boolean_realize_bounded_term (S := V β) v t xs) :=
  boundedTerm_covariance_congr σ v t xs _ (args_refl _)

/-- Covariance of every formula in Flypitch's actual expanded language of set theory. -/
theorem boundedFormula_covariance_congr (σ : β ≃o β) :
    ∀ {n l} (v : DVec (bSet β) n) (φ : bounded_preformula L_ZFC n l)
      (xs ys : DVec (bSet β) l),
      (⊤ : β) ≤ (DVec.map2 (fun x y => x =ᴮ y) ys (DVec.map (mapName σ) xs)).fInf →
      boolean_realize_bounded_formula (S := V β) (DVec.map (mapName σ) v) φ ys =
        σ (boolean_realize_bounded_formula (S := V β) v φ xs)
  | _, _, _, .bd_falsum, _, _, _ => (map_bot σ).symm
  | _, _, v, .bd_equal t s, _, _, _ => by
      exact (eq_value_congr_top (boundedTerm_covariance σ v t .nil)
        (boundedTerm_covariance σ v s .nil)).trans (mapName_bv_eq σ _ _)
  | _, _, _, .bd_rel R, xs, ys, hargs => by
      cases R with
      | ε =>
        match xs, ys with
        | .cons x (.cons y .nil), .cons x' (.cons y' .nil) =>
          exact (mem_value_congr_top (hargs.trans inf_le_left)
            ((hargs.trans inf_le_right).trans inf_le_left)).trans (mapName_mem σ x y)
  | _, _, v, .bd_apprel φ t, xs, ys, hargs => by
      exact boundedFormula_covariance_congr σ v φ
        (.cons (boolean_realize_bounded_term (S := V β) v t .nil) xs)
        (.cons (boolean_realize_bounded_term (S := V β) (DVec.map (mapName σ) v)
          t .nil) ys)
        (le_inf (boundedTerm_covariance σ v t .nil) hargs)
  | _, _, v, .bd_imp φ ψ, xs, ys, hargs => by
      simp only [boolean_realize_bounded_formula,
        boundedFormula_covariance_congr σ v φ xs ys hargs,
        boundedFormula_covariance_congr σ v ψ xs ys hargs, map_imp]
  | _, _, v, .bd_all φ, xs, ys, hargs => by
      change (⨅ x : bSet β, boolean_realize_bounded_formula (S := V β)
        (.cons x (DVec.map (mapName σ) v)) φ ys) =
        σ (⨅ x : bSet β, boolean_realize_bounded_formula (S := V β) (.cons x v) φ xs)
      rw [OrderIso.map_iInf]
      calc
        _ = ⨅ x : bSet β, boolean_realize_bounded_formula (S := V β)
            (.cons (mapName σ x) (DVec.map (mapName σ) v)) φ ys :=
          (nameEquiv σ).iInf_comp.symm
        _ = _ := by
          apply iInf_congr
          intro x
          exact boundedFormula_covariance_congr σ (.cons x v) φ xs ys hargs

theorem boundedFormula_covariance (σ : β ≃o β) {n l} (v : DVec (bSet β) n)
    (φ : bounded_preformula L_ZFC n l) (xs : DVec (bSet β) l) :
    boolean_realize_bounded_formula (S := V β) (DVec.map (mapName σ) v) φ
      (DVec.map (mapName σ) xs) =
      σ (boolean_realize_bounded_formula (S := V β) v φ xs) :=
  boundedFormula_covariance_congr σ v φ xs _ (args_refl _)

/-- Mapping a Mathlib variable context agrees with mapping its reversed Flypitch vector. -/
theorem map_dvecOfCtx {α γ : Type*} (f : α → γ) :
    ∀ {n : ℕ} (v : Fin n → α),
      DVec.map f (Erdos501.FOL.dvecOfCtx v) = Erdos501.FOL.dvecOfCtx (f ∘ v)
  | 0, _ => rfl
  | n + 1, v => by
      change DVec.cons (f (v (Fin.last n)))
        (DVec.map f (Erdos501.FOL.dvecOfCtx (v ∘ Fin.castSucc))) = _
      rw [map_dvecOfCtx f (v ∘ Fin.castSucc)]
      rfl

/-- Covariance applies directly to the actual translation of each Mathlib formula.
This defines its Boolean interpretation by the existing syntax translation `tr`. -/
theorem translatedFormula_covariance (σ : β ≃o β) {n : ℕ}
    (φ : Erdos501.FOL.L.BoundedFormula Empty n) (v : Fin n → bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (Erdos501.FOL.dvecOfCtx (mapName σ ∘ v)) (Erdos501.FOL.tr φ) .nil =
      σ (boolean_realize_bounded_formula (S := V β)
        (Erdos501.FOL.dvecOfCtx v) (Erdos501.FOL.tr φ) .nil) := by
  erw [← map_dvecOfCtx (mapName σ) v]
  exact boundedFormula_covariance σ _ (Erdos501.FOL.tr φ) .nil

theorem translatedTerm_covariance (σ : β ≃o β) {n : ℕ}
    (t : Erdos501.FOL.L.Term (Empty ⊕ Fin n)) (v : Fin n → bSet β) :
    (⊤ : β) ≤ boolean_realize_bounded_term (S := V β)
      (Erdos501.FOL.dvecOfCtx (mapName σ ∘ v)) (Erdos501.FOL.trT t) .nil =ᴮ
      mapName σ (boolean_realize_bounded_term (S := V β)
        (Erdos501.FOL.dvecOfCtx v) (Erdos501.FOL.trT t) .nil) := by
  erw [← map_dvecOfCtx (mapName σ) v]
  exact boundedTerm_covariance σ _ (Erdos501.FOL.trT t) .nil

/-- Truth of an actual expanded-language formula at an object and a finite parameter tuple. -/
noncomputable def definitionValue {n : ℕ} (φ : bounded_formula L_ZFC (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) : β :=
  boolean_realize_bounded_formula (S := V β) (.cons x p) φ .nil

theorem definitionValue_covariance {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n) (x : bSet β) :
    definitionValue φ (DVec.map (mapName σ) p) (mapName σ x) =
      σ (definitionValue φ p x) := by
  exact boundedFormula_covariance σ (.cons x p) φ DVec.nil

/-- Defining truth and uniqueness, using Boolean equality of actual names. -/
noncomputable def uniqueDefinitionValue {n : ℕ}
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n) (x : bSet β) : β :=
  definitionValue φ p x ⊓ ⨅ y : bSet β, imp (definitionValue φ p y) (y =ᴮ x)

/-- The literal first-order formula asserting that the current object uniquely satisfies
`φ`. In the quantified clause, insertion at index one retains the new candidate at zero. -/
def uniqueDefinitionFormula {n : ℕ} (φ : bounded_formula L_ZFC (n + 1)) :
    bounded_formula L_ZFC (n + 1) :=
  bd_and φ (bd_all (bd_imp (φ ↑ᶠᵇ' 1 # 1)
    (bd_equal (bd_var ⟨0, by omega⟩) (bd_var ⟨1, by omega⟩))))

theorem uniqueDefinitionFormula_realize {n : ℕ}
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n) (x : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons x p)
      (uniqueDefinitionFormula φ) .nil = uniqueDefinitionValue φ p x := by
  rw [uniqueDefinitionFormula, boolean_realize_bounded_formula_and]
  change definitionValue φ p x ⊓ (⨅ y : bSet β,
    imp (boolean_realize_bounded_formula (S := V β) (.cons y (.cons x p))
      (φ ↑ᶠᵇ' 1 # 1) .nil) (y =ᴮ x)) = _
  apply congrArg (fun b => definitionValue φ p x ⊓ b)
  apply iInf_congr
  intro y
  congr 1
  exact boolean_realize_bounded_formula_insert_lift (S := V β)
    (.cons y p) x 1 (by omega) φ .nil

/-- A uniquely defined name is fixed below every invariant condition where its
parameters are fixed up to Boolean equality. The formula can use all five set functions. -/
theorem uniquely_defined_fixed_of_forced_parameters {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n) (x : bSet β)
    {Γ : β} (hΓ : σ Γ = Γ)
    (hp : ∀ i : Fin n, Γ ≤ mapName σ (p.nth i.val i.isLt) =ᴮ p.nth i.val i.isLt)
    (hdef : Γ ≤ uniqueDefinitionValue φ p x) : Γ ≤ mapName σ x =ᴮ x := by
  have htrue : Γ ≤ definitionValue φ p x := hdef.trans inf_le_left
  have hmapped : Γ ≤ definitionValue φ (DVec.map (mapName σ) p) (mapName σ x) := by
    rw [definitionValue_covariance, ← hΓ]
    exact σ.monotone htrue
  have henv : Γ ≤ ⨅ i : Fin (n + 1), (V β).eq
      ((DVec.cons (mapName σ x) (DVec.map (mapName σ) p)).nth i.val i.isLt)
      ((DVec.cons (mapName σ x) p).nth i.val i.isLt) := by
    apply le_iInf
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact bv_refl
    · change Γ ≤ (DVec.map (mapName σ) p).nth j.val j.isLt =ᴮ p.nth j.val j.isLt
      rw [DVec.map_nth]
      exact hp j
  have himage : Γ ≤ definitionValue φ p (mapName σ x) := by
    exact (le_inf henv hmapped).trans
      (boolean_realize_bounded_formula_congr (S := V β) inferInstance
        (.cons (mapName σ x) (DVec.map (mapName σ) p)) (.cons (mapName σ x) p) φ .nil)
  have huni : Γ ≤ imp (definitionValue φ p (mapName σ x)) (mapName σ x =ᴮ x) :=
    (hdef.trans inf_le_right).trans (iInf_le _ (mapName σ x))
  exact (le_inf huni himage).trans bv_imp_elim

theorem uniquely_defined_fixed {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n) (x : bSet β)
    {Γ : β} (hΓ : σ Γ = Γ) (hp : DVec.map (mapName σ) p = p)
    (hdef : Γ ≤ uniqueDefinitionValue φ p x) : Γ ≤ mapName σ x =ᴮ x := by
  apply uniquely_defined_fixed_of_forced_parameters σ φ p x hΓ _ hdef
  intro i
  have hi := congrArg (fun v : DVec (bSet β) n => v.nth i.val i.isLt) hp
  simp only [DVec.map_nth] at hi
  rw [hi]
  exact bv_refl

theorem uniquely_defined_fixed_top {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula L_ZFC (n + 1)) (p : DVec (bSet β) n) (x : bSet β)
    (hp : DVec.map (mapName σ) p = p)
    (hdef : (⊤ : β) ≤ uniqueDefinitionValue φ p x) : (⊤ : β) ≤ mapName σ x =ᴮ x :=
  uniquely_defined_fixed σ φ p x (map_top σ) hp hdef

/-- Every finite tuple of check names is literally fixed. No ordinal restriction is needed. -/
theorem check_context_fixed (σ : β ≃o β) {n : ℕ} (p : Fin n → PSet) :
    DVec.map (mapName σ) (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β))) =
      Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β)) := by
  rw [map_dvecOfCtx]
  congr 1
  funext i
  exact mapName_check σ (p i)

/-- The direct uniquely-defined-name corollary for a translated formula. The last
Mathlib variable is the defined object; the preceding variables are check-name parameters. -/
theorem translated_unique_check_fixed {n : ℕ} (σ : β ≃o β)
    (φ : Erdos501.FOL.L.BoundedFormula Empty (n + 1)) (p : Fin n → PSet)
    (x : bSet β) {Γ : β} (hΓ : σ Γ = Γ)
    (hdef : Γ ≤ uniqueDefinitionValue (Erdos501.FOL.tr φ)
      (Erdos501.FOL.dvecOfCtx (fun i => (check (p i) : bSet β))) x) :
    Γ ≤ mapName σ x =ᴮ x :=
  uniquely_defined_fixed σ _ _ x hΓ (check_context_fixed σ p) hdef

end Scotts.Forcing.Expanded
end Mod_Scotts_Forcing_ExpandedFormulaAutomorphisms

section Mod_Scotts_Forcing_FormulaAutomorphisms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Formula covariance and uniquely defined names

We interpret Flypitch's actual first-order syntax and Boolean semantics in the pure language
of membership. The structure has all `bSet` names as its domain. Formula covariance follows
by induction; the universal-quantifier step uses the proved bijection `nameEquiv` to reindex
over all names. It then follows that a uniquely defined object is fixed when its parameters
and the condition witnessing the definition are fixed.

This module does not identify the pure language with the expanded language `L_ZFC` or with
the separate Mathlib presentation of membership. Those syntax/semantics bridges remain
separate obligations. In particular, no covariance of expanded-language function symbols
is assumed here.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing

universe u

/-- The relation symbol in the pure membership language, at the universe of the names. -/
inductive MembershipRelation : ℕ → Type (u + 1)
  | mem : MembershipRelation 2

/-- Pure membership has no function symbols, including no constants. -/
def membershipLanguage : Fol.Language.{u + 1} where
  functions := fun _ => PEmpty
  relations := MembershipRelation

variable (β : Type u) [NontrivialCompleteBooleanAlgebra β]

/-- The actual Boolean-valued membership structure on all forcing names. -/
@[reducible] noncomputable def membershipStructure : bStructure membershipLanguage β where
  carrier := bSet β
  fun_map := fun f => PEmpty.elim f
  rel_map := fun R xs => match R, xs with
    | .mem, .cons x (.cons y .nil) => x ∈ᴮ y
  eq := fun x y => x =ᴮ y
  eq_refl := bv_eq_refl
  eq_symm := fun _ _ => bv_eq_symm
  eq_trans := fun _ => bv_eq_trans
  fun_congr := fun f => PEmpty.elim f
  rel_congr := by
    intro n R
    cases R with
    | mem =>
      intro xs ys
      match xs, ys with
      | .cons a (.cons b .nil), .cons c (.cons d .nil) =>
        simp only [DVec.map2, DVec.fInf_cons, DVec.fInf_nil, inf_top_eq]
        exact mem_congr (inf_le_left.trans inf_le_left)
          (inf_le_left.trans inf_le_right) inf_le_right

variable {β}

/-- Covariance of term evaluation in the actual pure-membership structure. -/
theorem boundedTerm_covariance (σ : β ≃o β) :
    ∀ {n l} (v : DVec (bSet β) n) (t : bounded_preterm membershipLanguage n l)
      (xs : DVec (bSet β) l),
      boolean_realize_bounded_term (S := membershipStructure β) (DVec.map (mapName σ) v)
          t (DVec.map (mapName σ) xs) =
        mapName σ (boolean_realize_bounded_term (S := membershipStructure β) v t xs)
  | _, _, v, .bd_var k, xs => by
      simp only [boolean_realize_bounded_term, DVec.map_nth]
  | _, _, _, .bd_func f, _ => PEmpty.elim f
  | _, _, v, .bd_app t s, xs => by
      simp only [boolean_realize_bounded_term]
      have hs := boundedTerm_covariance σ v s DVec.nil
      simp only [DVec.map] at hs
      rw [hs]
      simpa only [DVec.map] using boundedTerm_covariance σ v t
        (.cons (boolean_realize_bounded_term (S := membershipStructure β) v s .nil) xs)

/-- Full first-order covariance, including arbitrary quantifier alternations over all names. -/
theorem boundedFormula_covariance (σ : β ≃o β) :
    ∀ {n l} (v : DVec (bSet β) n) (φ : bounded_preformula membershipLanguage n l)
      (xs : DVec (bSet β) l),
      boolean_realize_bounded_formula (S := membershipStructure β) (DVec.map (mapName σ) v)
          φ (DVec.map (mapName σ) xs) =
        σ (boolean_realize_bounded_formula (S := membershipStructure β) v φ xs)
  | _, _, _, .bd_falsum, _ => (map_bot σ).symm
  | _, _, v, .bd_equal t s, xs => by
      simp only [boolean_realize_bounded_formula]
      have ht := boundedTerm_covariance σ v t DVec.nil
      have hs := boundedTerm_covariance σ v s DVec.nil
      simp only [DVec.map] at ht hs
      rw [ht, hs]
      exact mapName_bv_eq σ _ _
  | _, _, _, .bd_rel R, xs => by
      cases R with
      | mem =>
        match xs with
        | .cons x (.cons y .nil) => exact mapName_mem σ x y
  | _, _, v, .bd_apprel φ t, xs => by
      simp only [boolean_realize_bounded_formula]
      have ht := boundedTerm_covariance σ v t DVec.nil
      simp only [DVec.map] at ht
      rw [ht]
      simpa only [DVec.map] using boundedFormula_covariance σ v φ
        (.cons (boolean_realize_bounded_term (S := membershipStructure β) v t .nil) xs)
  | _, _, v, .bd_imp φ ψ, xs => by
      simp only [boolean_realize_bounded_formula,
        boundedFormula_covariance σ v φ xs, boundedFormula_covariance σ v ψ xs, map_imp]
  | _, _, v, .bd_all φ, xs => by
      simp only [boolean_realize_bounded_formula, OrderIso.map_iInf]
      rw [← (nameEquiv σ).iInf_comp]
      apply iInf_congr
      intro x
      exact boundedFormula_covariance σ (.cons x v) φ xs

/-- A formula's actual Boolean truth value at an object and its finite parameter tuple. -/
noncomputable def definitionValue {n : ℕ} (φ : bounded_formula membershipLanguage (n + 1))
    (p : DVec (bSet β) n) (x : bSet β) : β :=
  boolean_realize_bounded_formula (S := membershipStructure β) (.cons x p) φ .nil

theorem definitionValue_covariance {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula membershipLanguage (n + 1)) (p : DVec (bSet β) n) (x : bSet β) :
    definitionValue φ (DVec.map (mapName σ) p) (mapName σ x) =
      σ (definitionValue φ p x) := by
  simpa only [DVec.map, definitionValue] using
    boundedFormula_covariance σ (.cons x p) φ DVec.nil

/-- The Boolean conjunction of the defining formula and uniqueness among all names.
Equality in the uniqueness condition is actual Boolean equality of `bSet` names. -/
noncomputable def uniqueDefinitionValue {n : ℕ}
    (φ : bounded_formula membershipLanguage (n + 1)) (p : DVec (bSet β) n) (x : bSet β) : β :=
  definitionValue φ p x ⊓ ⨅ y : bSet β, imp (definitionValue φ p y) (y =ᴮ x)

/-- Boolean equality of the parameters below a fixed condition suffices for the invariance
of an object uniquely defined below that condition. -/
theorem uniquely_defined_fixed_of_forced_parameters {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula membershipLanguage (n + 1)) (p : DVec (bSet β) n) (x : bSet β)
    {Γ : β} (hΓ : σ Γ = Γ)
    (hp : ∀ i : Fin n, Γ ≤ mapName σ (p.nth i.val i.isLt) =ᴮ p.nth i.val i.isLt)
    (hdef : Γ ≤ uniqueDefinitionValue φ p x) : Γ ≤ mapName σ x =ᴮ x := by
  have htrue : Γ ≤ definitionValue φ p x := hdef.trans inf_le_left
  have hmapped : Γ ≤ definitionValue φ (DVec.map (mapName σ) p) (mapName σ x) := by
    rw [definitionValue_covariance, ← hΓ]
    exact σ.monotone htrue
  have henv : Γ ≤ ⨅ i : Fin (n + 1),
      (membershipStructure β).eq
        ((DVec.cons (mapName σ x) (DVec.map (mapName σ) p)).nth i.val i.isLt)
        ((DVec.cons (mapName σ x) p).nth i.val i.isLt) := by
    apply le_iInf
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · exact bv_refl
    · simpa only [Fin.val_succ, DVec.nth, DVec.map_nth] using hp j
  have himage : Γ ≤ definitionValue φ p (mapName σ x) := by
    exact (le_inf henv hmapped).trans
      (boolean_realize_bounded_formula_congr (S := membershipStructure β) inferInstance
        (.cons (mapName σ x) (DVec.map (mapName σ) p)) (.cons (mapName σ x) p) φ .nil)
  have huni : Γ ≤ imp (definitionValue φ p (mapName σ x)) (mapName σ x =ᴮ x) :=
    (hdef.trans inf_le_right).trans (iInf_le _ (mapName σ x))
  exact (le_inf huni himage).trans bv_imp_elim

/-- Literal fixedness of the parameter tuple is a sufficient special case. -/
theorem uniquely_defined_fixed {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula membershipLanguage (n + 1)) (p : DVec (bSet β) n) (x : bSet β)
    {Γ : β} (hΓ : σ Γ = Γ) (hp : DVec.map (mapName σ) p = p)
    (hdef : Γ ≤ uniqueDefinitionValue φ p x) : Γ ≤ mapName σ x =ᴮ x := by
  apply uniquely_defined_fixed_of_forced_parameters σ φ p x hΓ _ hdef
  intro i
  have hi := congrArg (fun v : DVec (bSet β) n => v.nth i.val i.isLt) hp
  simp only [DVec.map_nth] at hi
  rw [hi]
  exact bv_refl

/-- In particular, unique definability forced by top gives invariance at top. -/
theorem uniquely_defined_fixed_top {n : ℕ} (σ : β ≃o β)
    (φ : bounded_formula membershipLanguage (n + 1)) (p : DVec (bSet β) n) (x : bSet β)
    (hp : DVec.map (mapName σ) p = p)
    (hdef : (⊤ : β) ≤ uniqueDefinitionValue φ p x) : (⊤ : β) ≤ mapName σ x =ᴮ x :=
  uniquely_defined_fixed σ φ p x (map_top σ) hp hdef

end Scotts.Forcing
end Mod_Scotts_Forcing_FormulaAutomorphisms

section Mod_Scotts_Forcing_GenericFilterName
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! An actual ground set coding a Boolean algebra and its canonical generic-filter
name. The chosen ground labels are bookkeeping parameters, not equivariant ordinal
labels for elements of a forcing extension. -/

namespace Scotts.Forcing

open bSet
open scoped Flypitch

universe u
variable {β : Type u}

/-- Distinct ground ordinal codes for the elements of a small type. -/
noncomputable def coefficientCode (b : β) : PSet.{u} :=
  (Ordinal.typein WellOrderingRel b).toPSet

theorem coefficientCode_equiv {b c : β} :
    PSet.Equiv (coefficientCode b) (coefficientCode c) ↔ b = c := by
  constructor
  · intro h
    apply Ordinal.typein_injective WellOrderingRel
    simpa only [coefficientCode, Ordinal.rank_toPSet] using PSet.rank_congr h
  · intro h
    subst c
    exact PSet.Equiv.refl _

/-- The ground carrier coding the Boolean algebra. -/
noncomputable def coefficientCarrier (β : Type u) : PSet.{u} :=
  .mk β coefficientCode

variable [NontrivialCompleteBooleanAlgebra β]

/-- The canonical generic-filter name, with ground coefficient `b` included with
Boolean truth value exactly `b`. -/
noncomputable def genericFilterName : bSet β :=
  .mk β (fun b => check (coefficientCode b)) id

@[simp] theorem code_mem_genericFilterName (b : β) :
    (check (coefficientCode b) : bSet β) ∈ᴮ genericFilterName = b := by
  classical
  change (⨆ c : β, c ⊓ (check (coefficientCode b) : bSet β) =ᴮ check (coefficientCode c)) = b
  apply le_antisymm
  · apply iSup_le
    intro c
    by_cases hbc : b = c
    · subst c
      exact inf_le_left
    · have hne := check_bv_eq_bot_of_not_equiv (𝔹 := β) (coefficientCode_equiv.not.mpr hbc)
      rw [hne, inf_bot_eq]
      exact bot_le
  · apply le_iSup_of_le b
    simp only [bv_eq_refl, inf_top_eq, le_refl]

theorem genericFilterName_subset_carrier :
    (⊤ : β) ≤ genericFilterName ⊆ᴮ check (coefficientCarrier β) := by
  apply set_of_indicator_subset (x := check (coefficientCarrier β)) (χ := fun b : β => b)
  intro b
  exact le_top

theorem genericFilterName_meet (b c : β) :
    (check (coefficientCode (b ⊓ c)) : bSet β) ∈ᴮ genericFilterName =
      ((check (coefficientCode b) : bSet β) ∈ᴮ genericFilterName) ⊓
      ((check (coefficientCode c) : bSet β) ∈ᴮ genericFilterName) := by simp

theorem genericFilterName_compl (b : β) :
    (check (coefficientCode bᶜ) : bSet β) ∈ᴮ genericFilterName =
      ((check (coefficientCode b) : bSet β) ∈ᴮ genericFilterName)ᶜ := by simp

/-- The actual name meets every specified ground predense family. Internal
quantification over coded dense families will be a separate syntactic bridge. -/
theorem genericFilterName_meets {D : Set β} (hD : sSup D = ⊤) :
    (⨆ b : D, (check (coefficientCode b.val) : bSet β) ∈ᴮ genericFilterName) = ⊤ := by
  simp only [code_mem_genericFilterName]
  simpa only [sSup_eq_iSup, iSup_subtype] using hD

theorem mapName_genericFilterName (σ : β ≃o β) :
    mapName σ genericFilterName =
      bSet.mk β (fun b => check (coefficientCode b)) σ := by
  simp only [genericFilterName, mapName_mk, mapName_check, id_eq]

end Scotts.Forcing
end Mod_Scotts_Forcing_GenericFilterName


