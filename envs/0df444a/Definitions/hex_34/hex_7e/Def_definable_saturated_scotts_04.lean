-- Prove2me | Definitions.hex_34.hex_7e.Def_definable_saturated_scotts_04
-- name    : definable_saturated_scotts_04
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T03:05:20.532113+00:00
-- url     : https://prove2.me/theorems/347e0286-fac4-4249-9f9a-34d2a2046f50
-- title:
--   Definable saturated arithmetic: forcing and category library (part 04)
-- statement:
--   Part 04 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.ModelTheory.SaturatedBackAndForth, Scotts.ModelTheory.SaturatedExistence, Scotts.ModelTheory.SaturationTransport, Scotts.SetTheory.Reflection, Scotts.SetTheory.SatisfactionCodes, Scotts.Category.FlipCover.
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_25.hex_ee.Def_definable_saturated_scotts_03
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.Logic.Equiv.Set
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.SetNotation
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Ordinal.Basic
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.SetTheory.ZFC.VonNeumann
import Mathlib.Tactic.Choose

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

section Mod_Scotts_ModelTheory_SaturatedBackAndForth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable saturation and uniqueness at cardinality aleph-one

Mathlib's `Language.PartialEquiv` is an isomorphism between substructures;
it does not assert preservation of ambient quantified formulas. We therefore
record a partial elementary map on an arbitrary subset explicitly, using
Mathlib's actual formulas and their ambient realizations.

The construction extends countable partial elementary maps one point at a
time, forms coherent directed unions, and schedules both directions along a
well-order whose proper initial segments are countable. Specializing the
schedule to aleph-one proves that elementarily equivalent countably saturated
models of cardinality aleph-one in a countable language are isomorphic.

The conclusion is an actual Mathlib isomorphism. Existence of saturated
models, forcing, and the ordinal-definability obstruction are separate work.
-/

open FirstOrder FirstOrder.Language

namespace Scotts.ModelTheory

universe u v w w'

variable (L : Language.{u, v}) (M : Type w) (N : Type w')
variable [L.Structure M] [L.Structure N]

/-- A partial elementary map preserves ambient first-order truth for every
formula whose free variables name elements of its domain. -/
structure PartialElementaryMap where
  dom : Set M
  toFun : dom → N
  map_formula : ∀ φ : L.Formula dom,
    φ.Realize Subtype.val ↔ φ.Realize toFun

variable {L M N}

namespace PartialElementaryMap

/-- Formula preservation forces a partial elementary map to be injective. -/
theorem injective (p : PartialElementaryMap L M N) : Function.Injective p.toFun := by
  intro a b h
  apply Subtype.ext
  have he := p.map_formula ((Term.var a).equal (Term.var b))
  simpa using he.mpr h

/-- Extension means extension of the domain together with agreement on it. -/
def Extends (q p : PartialElementaryMap L M N) : Prop :=
  ∃ h : p.dom ⊆ q.dom, ∀ a : p.dom,
    q.toFun ⟨a.val, h a.property⟩ = p.toFun a

theorem extends_refl (p : PartialElementaryMap L M N) : p.Extends p :=
  ⟨Set.Subset.rfl, fun _ => rfl⟩

theorem Extends.trans {p q r : PartialElementaryMap L M N}
    (hrq : r.Extends q) (hqp : q.Extends p) : r.Extends p := by
  obtain ⟨hqr, hqrmap⟩ := hrq
  obtain ⟨hpq, hpqmap⟩ := hqp
  exact ⟨hpq.trans hqr, fun a => (hqrmap ⟨a.val, hpq a.property⟩).trans (hpqmap a)⟩

/-- Every finite part of the type of a new source element over the old domain
is realizable over the image of the old domain. Only elementarity is used. -/
theorem finite_type_realizable (p : PartialElementaryMap L M N) (a : M)
    (s : Finset (L.Formula (p.dom ⊕ Unit)))
    (hs : ∀ φ ∈ s, φ.Realize (Sum.elim Subtype.val (fun _ => a))) :
    ∃ b : N, ∀ φ ∈ s, φ.Realize (Sum.elim p.toFun (fun _ => b)) := by
  classical
  let ψ : L.Formula p.dom :=
    (Formula.iInf (fun φ : s => φ.val)).iExs Unit
  have hM : ψ.Realize (Subtype.val : p.dom → M) := by
    apply Formula.realize_iExs.mpr
    refine ⟨fun _ => a, Formula.realize_iInf.mpr ?_⟩
    exact fun φ => hs φ.val φ.property
  have hN := (p.map_formula ψ).mp hM
  obtain ⟨f, hf⟩ := Formula.realize_iExs.mp hN
  have hconst : f = (fun _ : Unit => f ()) := by
    funext x
    cases x
    rfl
  refine ⟨f (), ?_⟩
  intro φ hφ
  have h := Formula.realize_iInf.mp hf (⟨φ, hφ⟩ : s)
  exact (congrArg φ.Realize (congrArg (Sum.elim p.toFun) hconst)).mp h

/-- Relabel the old parameters by their images and the new variable by itself. -/
theorem realizes_relabel_parameters (p : PartialElementaryMap L M N)
    (b : N) (φ : L.Formula (p.dom ⊕ Unit)) :
    RealizesWithParameters b (φ.relabel (Sum.map p.toFun id)) ↔
      φ.Realize (Sum.elim p.toFun (fun _ => b)) := by
  rw [RealizesWithParameters, Formula.realize_relabel]
  have hv : (Sum.elim id (fun _ : Unit => b)) ∘ Sum.map p.toFun id =
      Sum.elim p.toFun (fun _ => b) := by
    funext x
    cases x <;> rfl
  rw [hv]

/-- Saturation realizes the complete type of a prescribed source element over
a countable partial elementary map. The conclusion preserves all formulas. -/
theorem exists_realizing_extension [Countable L.Symbols]
    (p : PartialElementaryMap L M N) (hp : p.dom.Countable)
    (hN : CountablySaturated L N) (a : M) :
    ∃ b : N, ∀ φ : L.Formula (p.dom ⊕ Unit),
      φ.Realize (Sum.elim Subtype.val (fun _ => a)) ↔
        φ.Realize (Sum.elim p.toFun (fun _ => b)) := by
  classical
  let : Countable p.dom := hp.to_subtype
  let t : Set (L.Formula (p.dom ⊕ Unit)) :=
    {φ | φ.Realize (Sum.elim Subtype.val (fun _ => a))}
  let tr : L.Formula (p.dom ⊕ Unit) → L.Formula (N ⊕ Unit) :=
    fun φ => φ.relabel (Sum.map p.toFun id)
  have ht : t.Countable := Set.to_countable _
  have hf : FinitelySatisfiableIn (tr '' t) := by
    intro s hs
    have hpre : ∀ ψ : s, ∃ φ, φ ∈ t ∧ tr φ = ψ.val := fun ψ => hs ψ.property
    choose f hfmem hfeq using hpre
    obtain ⟨b, hb⟩ := p.finite_type_realizable a (Finset.univ.image f) (by
      intro φ hφ
      rcases Finset.mem_image.mp hφ with ⟨ψ, _, rfl⟩
      exact hfmem ψ)
    refine ⟨b, ?_⟩
    intro ψ hψ
    let ψ' : s := ⟨ψ, hψ⟩
    have h := hb (f ψ') (Finset.mem_image.mpr ⟨ψ', Finset.mem_univ _, rfl⟩)
    have h' := (p.realizes_relabel_parameters b (f ψ')).mpr h
    change RealizesWithParameters b (tr (f ψ')) at h'
    simpa only [hfeq ψ'] using h'
  obtain ⟨b, hb⟩ := hN (tr '' t) (ht.image tr) hf
  have hpos : ∀ φ : L.Formula (p.dom ⊕ Unit),
      φ.Realize (Sum.elim Subtype.val (fun _ => a)) →
        φ.Realize (Sum.elim p.toFun (fun _ => b)) := by
    intro φ hφ
    exact (p.realizes_relabel_parameters b φ).mp
      (hb (tr φ) ⟨φ, hφ, rfl⟩)
  refine ⟨b, ?_⟩
  intro φ
  refine ⟨hpos φ, ?_⟩
  intro hφ
  by_contra hnot
  have hneg := hpos φ.not (Formula.realize_not.mpr hnot)
  exact Formula.realize_not.mp hneg hφ

/-- The old parameters and one new parameter enumerate the enlarged domain. -/
def insertParameter (A : Set M) (a : M) : A ⊕ Unit → (insert a A : Set M)
  | Sum.inl x => ⟨x.val, Set.mem_insert_of_mem a x.property⟩
  | Sum.inr _ => ⟨a, Set.mem_insert a A⟩

theorem insertParameter_bijective (A : Set M) (a : M) (ha : a ∉ A) :
    Function.Bijective (insertParameter A a) := by
  constructor
  · intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y =>
        apply congrArg Sum.inl
        have heq := congrArg (fun z : (insert a A : Set M) => z.val) h
        change x.val = y.val at heq
        exact Subtype.ext heq
      | inr y =>
        have heq := congrArg (fun z : (insert a A : Set M) => z.val) h
        change x.val = a at heq
        exact False.elim (ha (heq ▸ x.property))
    | inr x =>
      cases y with
      | inl y =>
        have heq := congrArg (fun z : (insert a A : Set M) => z.val) h
        change a = y.val at heq
        exact False.elim (ha (heq.symm ▸ y.property))
      | inr y => exact congrArg Sum.inr (Subsingleton.elim x y)
  · intro x
    rcases x.property with h | h
    · exact ⟨Sum.inr (), Subtype.ext h.symm⟩
    · exact ⟨Sum.inl ⟨x.val, h⟩, rfl⟩

/-- The parameter enumeration is an equivalence when the point is new. -/
noncomputable def insertParameterEquiv (A : Set M) (a : M) (ha : a ∉ A) :
    A ⊕ Unit ≃ (insert a A : Set M) :=
  Equiv.ofBijective (insertParameter A a) (insertParameter_bijective A a ha)

theorem insertParameterEquiv_val (A : Set M) (a : M) (ha : a ∉ A) (x : A ⊕ Unit) :
    (insertParameterEquiv A a ha x).val = Sum.elim Subtype.val (fun _ => a) x := by
  cases x <;> rfl

/-- Package a realizing element into a partial elementary map on the enlarged
domain, using the equivalence between its old and new parameter names. -/
noncomputable def extendOfType (p : PartialElementaryMap L M N) (a : M) (b : N)
    (ha : a ∉ p.dom)
    (hb : ∀ φ : L.Formula (p.dom ⊕ Unit),
      φ.Realize (Sum.elim Subtype.val (fun _ => a)) ↔
        φ.Realize (Sum.elim p.toFun (fun _ => b))) : PartialElementaryMap L M N where
  dom := insert a p.dom
  toFun x := Sum.elim p.toFun (fun _ => b) ((insertParameterEquiv p.dom a ha).symm x)
  map_formula φ := by
    let e := insertParameterEquiv p.dom a ha
    have hsrc : (Sum.elim Subtype.val (fun _ => a)) ∘ e.symm =
        (Subtype.val : ↥(insert a p.dom : Set M) → M) := by
      funext x
      rw [Function.comp_apply, ← insertParameterEquiv_val p.dom a ha]
      exact congrArg Subtype.val (e.apply_symm_apply x)
    have h := hb (φ.relabel e.symm)
    simpa only [Formula.realize_relabel, hsrc, Function.comp_def, e] using h

theorem extendOfType_extends (p : PartialElementaryMap L M N) (a : M) (b : N)
    (ha : a ∉ p.dom)
    (hb : ∀ φ : L.Formula (p.dom ⊕ Unit),
      φ.Realize (Sum.elim Subtype.val (fun _ => a)) ↔
        φ.Realize (Sum.elim p.toFun (fun _ => b))) :
    (p.extendOfType a b ha hb).Extends p := by
  refine ⟨Set.subset_insert a p.dom, ?_⟩
  intro x
  change Sum.elim p.toFun (fun _ => b)
    ((insertParameterEquiv p.dom a ha).symm
      (insertParameterEquiv p.dom a ha (Sum.inl x))) = p.toFun x
  rw [Equiv.symm_apply_apply]
  rfl

/-- The genuine one-point extension theorem for countable partial elementary
maps into a countably saturated structure in a countable language. -/
theorem exists_extension_containing [Countable L.Symbols]
    (p : PartialElementaryMap L M N) (hp : p.dom.Countable)
    (hN : CountablySaturated L N) (a : M) :
    ∃ q : PartialElementaryMap L M N,
      q.Extends p ∧ a ∈ q.dom ∧ q.dom.Countable := by
  classical
  by_cases ha : a ∈ p.dom
  · exact ⟨p, p.extends_refl, ha, hp⟩
  · obtain ⟨b, hb⟩ := p.exists_realizing_extension hp hN a
    exact ⟨p.extendOfType a b ha hb, p.extendOfType_extends a b ha hb,
      Set.mem_insert a p.dom, hp.insert a⟩

/-- The inverse partial elementary map, with domain the actual range. -/
noncomputable def symm (p : PartialElementaryMap L M N) : PartialElementaryMap L N M where
  dom := Set.range p.toFun
  toFun y := ((Equiv.ofInjective p.toFun p.injective).symm y).val
  map_formula φ := by
    let e := Equiv.ofInjective p.toFun p.injective
    have htarget : p.toFun ∘ e.symm = (Subtype.val : Set.range p.toFun → N) := by
      funext y
      exact Equiv.apply_ofInjective_symm p.injective y
    have h := p.map_formula (φ.relabel e.symm)
    simpa only [Formula.realize_relabel, htarget, Function.comp_def, e] using h.symm

theorem symm_apply (p : PartialElementaryMap L M N) (x : p.dom) :
    p.symm.toFun ⟨p.toFun x, ⟨x, rfl⟩⟩ = x.val := by
  change ((Equiv.ofInjective p.toFun p.injective).symm ⟨p.toFun x, ⟨x, rfl⟩⟩).val = x.val
  rw [Equiv.ofInjective_symm_apply]

theorem symm_apply_mem (p : PartialElementaryMap L M N) (y : p.symm.dom) :
    p.symm.toFun y ∈ p.dom :=
  ((Equiv.ofInjective p.toFun p.injective).symm y).property

theorem apply_symm (p : PartialElementaryMap L M N) (y : p.symm.dom) :
    p.toFun ⟨p.symm.toFun y, p.symm_apply_mem y⟩ = y.val :=
  Equiv.apply_ofInjective_symm p.injective y

theorem symm_countable (p : PartialElementaryMap L M N) (hp : p.dom.Countable) :
    p.symm.dom.Countable := by
  let : Countable p.dom := hp.to_subtype
  exact Set.countable_range p.toFun

theorem Extends.symm {p q : PartialElementaryMap L M N}
    (h : q.Extends p) : q.symm.Extends p.symm := by
  obtain ⟨hdom, hmap⟩ := h
  have hsub : p.symm.dom ⊆ q.symm.dom := by
    rintro y ⟨x, rfl⟩
    exact ⟨⟨x.val, hdom x.property⟩, hmap x⟩
  refine ⟨hsub, ?_⟩
  intro y
  let x : p.dom := ⟨p.symm.toFun y, p.symm_apply_mem y⟩
  have hx : q.toFun ⟨x.val, hdom x.property⟩ = y.val :=
    (hmap x).trans (p.apply_symm y)
  have hi := q.symm_apply ⟨x.val, hdom x.property⟩
  simpa only [hx] using hi

theorem symm_symm_extends (p : PartialElementaryMap L M N) : p.symm.symm.Extends p := by
  have hdom : p.dom ⊆ p.symm.symm.dom := by
    intro x hx
    exact ⟨⟨p.toFun ⟨x, hx⟩, ⟨⟨x, hx⟩, rfl⟩⟩, p.symm_apply ⟨x, hx⟩⟩
  refine ⟨hdom, ?_⟩
  intro x
  have h := p.symm.symm_apply ⟨p.toFun x, ⟨x, rfl⟩⟩
  simpa only [p.symm_apply x] using h

/-- The back step: force a prescribed target element into the range. -/
theorem exists_extension_covering [Countable L.Symbols]
    (p : PartialElementaryMap L M N) (hp : p.dom.Countable)
    (hM : CountablySaturated L M) (b : N) :
    ∃ q : PartialElementaryMap L M N,
      q.Extends p ∧ b ∈ Set.range q.toFun ∧ q.dom.Countable := by
  obtain ⟨r, hr, hb, hcount⟩ :=
    p.symm.exists_extension_containing (p.symm_countable hp) hM b
  refine ⟨r.symm, hr.symm.trans p.symm_symm_extends, ?_, r.symm_countable hcount⟩
  exact ⟨⟨r.toFun ⟨b, hb⟩, ⟨⟨b, hb⟩, rfl⟩⟩, r.symm_apply ⟨b, hb⟩⟩

section DirectedUnion

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable (p : ι → PartialElementaryMap L M N)
variable (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))

/-- The union map chooses one stage containing an input. Coherence will make
its value independent of this choice. -/
noncomputable def unionValue (x : (⋃ i, (p i).dom : Set M)) : N :=
  (p (Set.mem_iUnion.mp x.property).choose).toFun
    ⟨x.val, (Set.mem_iUnion.mp x.property).choose_spec⟩

omit [Nonempty ι] in
include hmono in
theorem unionValue_agrees (i : ι) (x : (p i).dom) :
    unionValue p ⟨x.val, Set.mem_iUnion.mpr ⟨i, x.property⟩⟩ = (p i).toFun x := by
  classical
  let y : (⋃ i, (p i).dom : Set M) := ⟨x.val, Set.mem_iUnion.mpr ⟨i, x.property⟩⟩
  let j := (Set.mem_iUnion.mp y.property).choose
  have hy : y.val ∈ (p j).dom := (Set.mem_iUnion.mp y.property).choose_spec
  obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
  obtain ⟨hdomi, hmapi⟩ := hmono hik
  obtain ⟨hdomj, hmapj⟩ := hmono hjk
  exact (hmapj ⟨y.val, hy⟩).symm.trans (hmapi x)

/-- The directed union of coherent partial elementary maps is elementary.
Each formula has only finitely many free variables, so one stage suffices. -/
noncomputable def directedUnion : PartialElementaryMap L M N where
  dom := ⋃ i, (p i).dom
  toFun := unionValue p
  map_formula φ := by
    classical
    let stage : φ.freeVarFinset → ι :=
      fun x => (Set.mem_iUnion.mp x.val.property).choose
    obtain ⟨i, hi⟩ := Finite.bddAbove_range stage
    have hmem : ∀ x : φ.freeVarFinset, x.val.val ∈ (p i).dom := by
      intro x
      exact (hmono (hi ⟨x, rfl⟩)).choose
        (Set.mem_iUnion.mp x.val.property).choose_spec
    let f : φ.freeVarFinset → (p i).dom := fun x => ⟨x.val.val, hmem x⟩
    let ψ : L.Formula (p i).dom := φ.restrictFreeVar f
    have hleft : ψ.Realize (Subtype.val : (p i).dom → M) ↔
        φ.Realize Subtype.val :=
      BoundedFormula.realize_restrictFreeVar _ (fun _ => rfl)
    have hright : ψ.Realize (p i).toFun ↔ φ.Realize (unionValue p) :=
      BoundedFormula.realize_restrictFreeVar _ (fun x =>
        (unionValue_agrees p hmono i (f x)).symm)
    exact hleft.symm.trans (((p i).map_formula ψ).trans hright)

theorem directedUnion_extends (i : ι) : (directedUnion p hmono).Extends (p i) :=
  ⟨fun _ hx => Set.mem_iUnion.mpr ⟨i, hx⟩, unionValue_agrees p hmono i⟩

theorem directedUnion_countable [Countable ι] (hp : ∀ i, (p i).dom.Countable) :
    (directedUnion p hmono).dom.Countable :=
  Set.countable_iUnion hp

end DirectedUnion

section UnionWithBase

variable {ι : Type*} [LinearOrder ι]
variable (p₀ : PartialElementaryMap L M N) (p : ι → PartialElementaryMap L M N)
variable (hbase : ∀ i, (p i).Extends p₀)
variable (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))

/-- Add a bottom stage, so that an empty family of predecessors still has a
well-defined elementary union. -/
def familyWithBase : WithBot ι → PartialElementaryMap L M N :=
  WithBot.recBotCoe p₀ p

include hbase hmono in
theorem familyWithBase_monotone : ∀ ⦃i j : WithBot ι⦄, i ≤ j →
    (familyWithBase p₀ p j).Extends (familyWithBase p₀ p i) := by
  intro i j hij
  cases i using WithBot.recBotCoe with
  | bot =>
    cases j using WithBot.recBotCoe with
    | bot => exact p₀.extends_refl
    | coe j => exact hbase j
  | coe i =>
    cases j using WithBot.recBotCoe with
    | bot => simp at hij
    | coe j => exact hmono (WithBot.coe_le_coe.mp hij)

/-- Directed union with an initial map, including the empty predecessor case. -/
noncomputable def unionWithBase : PartialElementaryMap L M N :=
  directedUnion (familyWithBase p₀ p) (familyWithBase_monotone p₀ p hbase hmono)

theorem unionWithBase_extends_base : (unionWithBase p₀ p hbase hmono).Extends p₀ :=
  directedUnion_extends _ _ (⊥ : WithBot ι)

theorem unionWithBase_extends (i : ι) : (unionWithBase p₀ p hbase hmono).Extends (p i) :=
  directedUnion_extends _ _ (i : WithBot ι)

theorem unionWithBase_countable [Countable ι]
    (hp₀ : p₀.dom.Countable) (hp : ∀ i, (p i).dom.Countable) :
    (unionWithBase p₀ p hbase hmono).dom.Countable := by
  apply directedUnion_countable
  intro i
  cases i using WithBot.recBotCoe with
  | bot => exact hp₀
  | coe i => exact hp i

end UnionWithBase

/-- One scheduled requirement: add a source point or cover a target point. -/
def Covers (p : PartialElementaryMap L M N) : M ⊕ N → Prop
  | Sum.inl a => a ∈ p.dom
  | Sum.inr b => b ∈ Set.range p.toFun

theorem Extends.covers {p q : PartialElementaryMap L M N}
    (h : q.Extends p) {x : M ⊕ N} (hx : p.Covers x) : q.Covers x := by
  obtain ⟨hdom, hmap⟩ := h
  cases x with
  | inl a => exact hdom hx
  | inr b =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨⟨a.val, hdom a.property⟩, (hmap a).trans ha⟩

theorem exists_extension_task [Countable L.Symbols]
    (p : PartialElementaryMap L M N) (hp : p.dom.Countable)
    (hM : CountablySaturated L M) (hN : CountablySaturated L N) (x : M ⊕ N) :
    ∃ q : PartialElementaryMap L M N, q.Extends p ∧ q.Covers x ∧ q.dom.Countable := by
  cases x with
  | inl a => exact p.exists_extension_containing hp hN a
  | inr b => exact p.exists_extension_covering hp hM b

/-- A partial elementary map with total domain gives an actual Mathlib
elementary embedding. -/
def toElementaryEmbedding (p : PartialElementaryMap L M N)
    (hdom : ∀ a : M, a ∈ p.dom) : M ↪ₑ[L] N where
  toFun a := p.toFun ⟨a, hdom a⟩
  map_formula' := by
    intro n φ x
    let y : Fin n → p.dom := fun i => ⟨x i, hdom (x i)⟩
    have h := p.map_formula (φ.relabel y)
    simpa only [Formula.realize_relabel, Function.comp_def, y] using h.symm

/-- Totality in both directions gives an actual isomorphism of structures. -/
theorem nonempty_equiv_of_total (p : PartialElementaryMap L M N)
    (hdom : ∀ a : M, a ∈ p.dom) (hran : ∀ b : N, b ∈ Set.range p.toFun) :
    Nonempty (M ≃[L] N) := by
  let e := p.toElementaryEmbedding hdom
  have he : Function.Surjective e := by
    intro b
    obtain ⟨a, ha⟩ := hran b
    exact ⟨a.val, ha⟩
  exact ⟨⟨Equiv.ofBijective e ⟨e.injective, he⟩, e.map_fun, e.map_rel⟩⟩

section WellFoundedSchedule

variable {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
variable [∀ i : ι, Countable (Set.Iio i)] [Countable L.Symbols]
variable (p₀ : PartialElementaryMap L M N) (hp₀ : p₀.dom.Countable)
variable (hM : CountablySaturated L M) (hN : CountablySaturated L N)
variable (tasks : ι → M ⊕ N)

/-- The inductive invariant of the already constructed predecessor stages. -/
def InitialGood (i : ι) (prev : ∀ j, j < i → PartialElementaryMap L M N) : Prop :=
  (∀ j : Set.Iio i, (prev j.val j.property).dom.Countable) ∧
  (∀ j : Set.Iio i, (prev j.val j.property).Extends p₀) ∧
  (∀ j k : Set.Iio i, j ≤ k →
    (prev k.val k.property).Extends (prev j.val j.property))

/-- One well-founded stage: take the coherent union of all earlier stages,
then meet the scheduled source or target requirement. The fallback is only
used to make the recursion total; the invariant proves it is never selected. -/
noncomputable def scheduledStep (i : ι)
    (prev : ∀ j, j < i → PartialElementaryMap L M N) : PartialElementaryMap L M N := by
  classical
  exact if hg : InitialGood p₀ i prev then
    let q := unionWithBase p₀ (fun j : Set.Iio i => prev j.val j.property)
      hg.2.1 (fun {j k} h => hg.2.2 j k h)
    (q.exists_extension_task
      (unionWithBase_countable _ _ _ _ hp₀ hg.1) hM hN (tasks i)).choose
  else p₀

omit [WellFoundedLT ι] in
theorem scheduledStep_spec (i : ι)
    (prev : ∀ j, j < i → PartialElementaryMap L M N)
    (hg : InitialGood p₀ i prev) :
    let q := scheduledStep p₀ hp₀ hM hN tasks i prev
    q.dom.Countable ∧ q.Extends p₀ ∧ q.Covers (tasks i) ∧
      ∀ j : Set.Iio i, q.Extends (prev j.val j.property) := by
  classical
  let u := unionWithBase p₀ (fun j : Set.Iio i => prev j.val j.property)
    hg.2.1 (fun {j k} h => hg.2.2 j k h)
  have hs := (u.exists_extension_task
    (unionWithBase_countable _ _ _ _ hp₀ hg.1) hM hN (tasks i)).choose_spec
  dsimp only [scheduledStep]
  rw [dif_pos hg]
  exact ⟨hs.2.2, hs.1.trans (unionWithBase_extends_base _ _ _ _), hs.2.1,
    fun j => hs.1.trans (unionWithBase_extends _ _ _ _ j)⟩

/-- Well-founded back-and-forth stages along any well-order with countable
proper initial segments. -/
noncomputable def scheduledStage : ι → PartialElementaryMap L M N :=
  wellFounded_lt.fix (scheduledStep p₀ hp₀ hM hN tasks)

theorem scheduledStage_eq (i : ι) :
    scheduledStage p₀ hp₀ hM hN tasks i =
      scheduledStep p₀ hp₀ hM hN tasks i
        (fun j _ => scheduledStage p₀ hp₀ hM hN tasks j) :=
  WellFounded.fix_eq _ _ _

theorem scheduledStage_properties (i : ι) :
    let q := scheduledStage p₀ hp₀ hM hN tasks i
    q.dom.Countable ∧ q.Extends p₀ ∧ q.Covers (tasks i) ∧
      ∀ j, j < i → q.Extends (scheduledStage p₀ hp₀ hM hN tasks j) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hg : InitialGood p₀ i
        (fun j _ => scheduledStage p₀ hp₀ hM hN tasks j) := by
      refine ⟨fun j => (ih j.val j.property).1,
        fun j => (ih j.val j.property).2.1, ?_⟩
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hjk | hjk
      · exact (ih k.val k.property).2.2.2 j.val hjk
      · subst k
        exact (scheduledStage p₀ hp₀ hM hN tasks j.val).extends_refl
    have hs := scheduledStep_spec p₀ hp₀ hM hN tasks i _ hg
    rw [scheduledStage_eq p₀ hp₀ hM hN tasks i]
    exact ⟨hs.1, hs.2.1, hs.2.2.1, fun j hj => hs.2.2.2 ⟨j, hj⟩⟩

theorem scheduledStage_monotone : ∀ ⦃i j : ι⦄, i ≤ j →
    (scheduledStage p₀ hp₀ hM hN tasks j).Extends
      (scheduledStage p₀ hp₀ hM hN tasks i) := by
  intro i j hij
  rcases lt_or_eq_of_le hij with hij | hij
  · exact (scheduledStage_properties p₀ hp₀ hM hN tasks j).2.2.2 i hij
  · subst j
    exact (scheduledStage p₀ hp₀ hM hN tasks i).extends_refl

include p₀ hp₀ hM hN in
/-- Back-and-forth along a surjective well-ordered schedule yields an actual
isomorphism. The countability hypothesis applies only to proper initial
segments, so this theorem includes the aleph-one schedule. -/
theorem equiv_of_surjective_schedule [Nonempty ι]
    (htasks : Function.Surjective tasks) : Nonempty (M ≃[L] N) := by
  let q := directedUnion (scheduledStage p₀ hp₀ hM hN tasks)
    (scheduledStage_monotone p₀ hp₀ hM hN tasks)
  have hc : ∀ x : M ⊕ N, q.Covers x := by
    intro x
    obtain ⟨i, rfl⟩ := htasks x
    exact (directedUnion_extends _ _ i).covers
      (scheduledStage_properties p₀ hp₀ hM hN tasks i).2.2.1
  exact q.nonempty_equiv_of_total (fun a => hc (Sum.inl a)) (fun b => hc (Sum.inr b))

end WellFoundedSchedule

/-- The empty partial map between elementarily equivalent structures is
elementary, including for formulas with no free variables. -/
def empty (hMN : M ≅[L] N) : PartialElementaryMap L M N where
  dom := ∅
  toFun x := False.elim x.property
  map_formula φ := by
    let r : (∅ : Set M) → Empty := fun x => False.elim x.property
    have h := (elementarilyEquivalent_iff.mp hMN) (φ.relabel r)
    have hleft : (default : Empty → M) ∘ r = (Subtype.val : ↥(∅ : Set M) → M) := by
      funext x
      exact False.elim x.property
    have hright : (default : Empty → N) ∘ r =
        (fun x : (∅ : Set M) => (False.elim x.property : N)) := by
      funext x
      exact False.elim x.property
    simpa only [Sentence.Realize, Formula.realize_relabel, hleft, hright] using h

end PartialElementaryMap

section AlephOneUniqueness

variable {M N : Type w} [L.Structure M] [L.Structure N] [Countable L.Symbols]

/-- Countably saturated structures of cardinality aleph-one in a countable
language are isomorphic whenever there is a countable partial elementary map
between them. This specializes the actual well-founded construction above. -/
theorem equiv_of_countable_partialMap_aleph_one
    (p₀ : PartialElementaryMap L M N) (hp₀ : p₀.dom.Countable)
    (hM : CountablySaturated L M) (hN : CountablySaturated L N)
    (hcardM : Cardinal.mk M = Cardinal.aleph 1)
    (hcardN : Cardinal.mk N = Cardinal.aleph 1) : Nonempty (M ≃[L] N) := by
  classical
  let I := (Cardinal.aleph 1 : Cardinal.{w}).ord.ToType
  have hcardI : Cardinal.mk I = Cardinal.aleph 1 := Cardinal.mk_ord_toType _
  let : Nonempty I := Cardinal.mk_ne_zero_iff.mp
    (by rw [hcardI]; exact ne_of_gt (Cardinal.aleph_pos 1))
  let : ∀ i : I, Countable (Set.Iio i) := fun i =>
    Cardinal.mk_le_aleph0_iff.mp (Cardinal.lt_aleph_one_iff.mp (by
      have h := Cardinal.mk_Iio_lt i (by simp [I])
      simpa only [hcardI] using h))
  have hsum : Cardinal.mk (M ⊕ N) = Cardinal.aleph 1 := by
    rw [Cardinal.mk_sum, hcardM, hcardN]
    simpa only [Cardinal.lift_id] using Cardinal.add_eq_self (Cardinal.aleph0_le_aleph 1)
  obtain ⟨e⟩ := Cardinal.eq.mp (hcardI.trans hsum.symm)
  exact p₀.equiv_of_surjective_schedule hp₀ hM hN (fun i : I => e i) e.surjective

/-- The aleph-one uniqueness theorem, with the standard hypotheses stated
explicitly and the conclusion an actual Mathlib isomorphism. -/
theorem countablySaturated_unique_aleph_one
    (hMN : M ≅[L] N)
    (hM : CountablySaturated L M) (hN : CountablySaturated L N)
    (hcardM : Cardinal.mk M = Cardinal.aleph 1)
    (hcardN : Cardinal.mk N = Cardinal.aleph 1) : Nonempty (M ≃[L] N) :=
  equiv_of_countable_partialMap_aleph_one (PartialElementaryMap.empty hMN)
    Set.countable_empty hM hN hcardM hcardN

/-- In particular, two countably saturated elementary extensions of a common
structure, both of cardinality aleph-one, have isomorphic underlying models. -/
theorem saturated_elementary_extensions_unique_aleph_one
    {A : Type*} [L.Structure A] (eM : A ↪ₑ[L] M) (eN : A ↪ₑ[L] N)
    (hM : CountablySaturated L M) (hN : CountablySaturated L N)
    (hcardM : Cardinal.mk M = Cardinal.aleph 1)
    (hcardN : Cardinal.mk N = Cardinal.aleph 1) : Nonempty (M ≃[L] N) := by
  apply countablySaturated_unique_aleph_one _ hM hN hcardM hcardN
  change L.completeTheory M = L.completeTheory N
  exact eM.elementarilyEquivalent.symm.trans eN.elementarilyEquivalent

end AlephOneUniqueness

end Scotts.ModelTheory
end Mod_Scotts_ModelTheory_SaturatedBackAndForth

section Mod_Scotts_ModelTheory_SaturatedExistence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countably saturated elementary extensions by ultrapowers

We use Mathlib's ultraproduct structure and Łoś theorem. The diagonal
argument realizes every countable finitely satisfiable partial one-type.
For a countably infinite base, CH then gives cardinality exactly aleph one.
-/

open FirstOrder Filter

namespace Scotts.ModelTheory

universe u v w

noncomputable section

/-- The ultrapower by a fixed nonprincipal ultrafilter on the natural numbers. -/
def CountableUltrapower (M : Type w) : Type w :=
  ((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ => M)

namespace CountableUltrapower

variable {L : Language.{u, v}} {M : Type w}

instance [L.Structure M] : L.Structure (CountableUltrapower M) :=
  inferInstanceAs (L.Structure
    (((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ => M)))

instance [Nonempty M] : Nonempty (CountableUltrapower M) :=
  inferInstanceAs (Nonempty
    (((Filter.hyperfilter ℕ : Ultrafilter ℕ) : Filter ℕ).Product (fun _ => M)))

/-- The quotient map from sequences. -/
def classOf (f : ℕ → M) : CountableUltrapower M :=
  Quotient.mk (((Filter.hyperfilter ℕ) : Filter ℕ).productSetoid (fun _ => M)) f

/-- Representatives are chosen once, including for all named parameters. -/
noncomputable def representative (a : CountableUltrapower M) : ℕ → M := Quotient.out a

@[simp] theorem classOf_representative (a : CountableUltrapower M) :
    classOf (representative a) = a := Quotient.out_eq a

variable [L.Structure M] [Nonempty M]

/-- The diagonal map is an elementary embedding, by Łoś's theorem. -/
def diagonal : M ↪ₑ[L] CountableUltrapower M where
  toFun m := classOf (fun _ => m)
  map_formula' := by
    intro n φ x
    exact (Language.Ultraproduct.realize_formula_cast φ (fun j _ => x j)).trans
      Filter.eventually_const

/-- Evaluate a formula at one coordinate, using the fixed representatives
of all its ultrapower parameters. -/
def atCoordinate (φ : L.Formula (CountableUltrapower M ⊕ Unit)) (i : ℕ) (m : M) : Prop :=
  φ.Realize (Sum.elim (fun a => representative a i) (fun _ => m))

theorem realizes_classOf_iff (φ : L.Formula (CountableUltrapower M ⊕ Unit)) (f : ℕ → M) :
    RealizesWithParameters (classOf f) φ ↔
      ∀ᶠ i in Filter.hyperfilter ℕ, atCoordinate φ i (f i) := by
  have hv : (fun z => classOf (Sum.elim representative (fun _ : Unit => f) z)) =
      Sum.elim id (fun _ => classOf f) := by
    funext z
    cases z with
    | inl a => exact classOf_representative a
    | inr x => rfl
  have hw (i : ℕ) :
      (fun z => Sum.elim representative (fun _ : Unit => f) z i) =
        Sum.elim (fun a => representative a i) (fun _ => f i) := by
    funext z
    cases z <;> rfl
  have h := Language.Ultraproduct.realize_formula_cast
    (u := Filter.hyperfilter ℕ) φ (Sum.elim representative (fun _ : Unit => f))
  change (φ.Realize (fun z => classOf (Sum.elim representative (fun _ : Unit => f) z)) ↔
    ∀ᶠ i in Filter.hyperfilter ℕ,
      φ.Realize (fun z => Sum.elim representative (fun _ : Unit => f) z i)) at h
  simpa only [hv, hw, RealizesWithParameters, atCoordinate] using h

/-- A direct diagonalization realizes any countable sequence of finitely
satisfiable formulas in the nonprincipal ultrapower. -/
theorem realize_sequence (φ : ℕ → L.Formula (CountableUltrapower M ⊕ Unit))
    (hfin : ∀ s : Finset ℕ, ∃ a : CountableUltrapower M,
      ∀ n ∈ s, RealizesWithParameters a (φ n)) :
    ∃ a : CountableUltrapower M, ∀ n, RealizesWithParameters a (φ n) := by
  classical
  let : Inhabited M := Classical.inhabited_of_nonempty inferInstance
  choose a ha using fun n => hfin (Finset.range (n + 1))
  let f (n : ℕ) : ℕ → M := representative (a n)
  let good (n i : ℕ) : Prop := ∀ k ∈ Finset.range (n + 1), atCoordinate (φ k) i (f n i)
  have hgood (n : ℕ) : ∀ᶠ i in Filter.hyperfilter ℕ, good n i := by
    apply (Filter.eventually_all_finset _).mpr
    intro k hk
    apply (realizes_classOf_iff (φ k) (f n)).mp
    simpa only [f, classOf_representative] using ha n k hk
  let choices (i : ℕ) : Finset ℕ := (Finset.range (i + 1)).filter (fun n => good n i)
  let g (i : ℕ) : M :=
    if h : (choices i).Nonempty then f ((choices i).max' h) i else default
  refine ⟨classOf g, fun n => (realizes_classOf_iff (φ n) g).mpr ?_⟩
  have hlarge : ∀ᶠ i in Filter.hyperfilter ℕ, n ≤ i :=
    Nat.hyperfilter_le_atTop (Filter.eventually_ge_atTop n)
  filter_upwards [hlarge, hgood n] with i hi hgi
  have hn : n ∈ choices i := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), hgi⟩
  have hne : (choices i).Nonempty := ⟨n, hn⟩
  have hmax : good ((choices i).max' hne) i :=
    (Finset.mem_filter.mp ((choices i).max'_mem hne)).2
  have hnmax : n ≤ (choices i).max' hne := (choices i).le_max' n hn
  simpa only [g, dif_pos hne] using
    hmax n (Finset.mem_range.mpr (Nat.lt_succ_of_le hnmax))

/-- The nonprincipal ultrapower realizes every countable finitely satisfiable
partial one-type, with its parameters interpreted as the given elements. -/
theorem countablySaturated : CountablySaturated L (CountableUltrapower M) := by
  classical
  intro p hp hfin
  by_cases hne : p.Nonempty
  · obtain ⟨φ, rfl⟩ := hp.exists_eq_range hne
    have hf : ∀ s : Finset ℕ, ∃ a : CountableUltrapower M,
        ∀ n ∈ s, RealizesWithParameters a (φ n) := by
      intro s
      obtain ⟨a, ha⟩ := hfin (s.image φ) (by
        intro ψ hψ
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hψ
        exact ⟨n, rfl⟩)
      exact ⟨a, fun n hn => ha (φ n) (Finset.mem_image.mpr ⟨n, hn, rfl⟩)⟩
    obtain ⟨a, ha⟩ := realize_sequence φ hf
    exact ⟨a, fun ψ ⟨n, hn⟩ => hn ▸ ha n⟩
  · exact ⟨Classical.choice inferInstance, fun φ hφ => (hne ⟨φ, hφ⟩).elim⟩

end CountableUltrapower

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- An infinite countably saturated structure is uncountable: otherwise the
countable type excluding every element would be finitely satisfiable. -/
theorem CountablySaturated.not_countable [Infinite M]
    (hM : CountablySaturated L M) : ¬Countable M := by
  classical
  intro hc
  let : Countable M := hc
  obtain ⟨e, he⟩ := (Set.countable_univ (α := M)).exists_eq_range Set.univ_nonempty
  let φ (n : ℕ) : L.Formula (M ⊕ Unit) :=
    ((Language.Term.var (Sum.inr ())).equal (Language.Term.var (Sum.inl (e n)))).not
  have hφ (m : M) (n : ℕ) : RealizesWithParameters m (φ n) ↔ m ≠ e n := by
    simp [φ, RealizesWithParameters]
  have hfin : ∀ s : Finset ℕ, ∃ m : M, ∀ n ∈ s, RealizesWithParameters m (φ n) := by
    intro s
    obtain ⟨m, hm⟩ := Infinite.exists_notMem_finset (s.image e)
    refine ⟨m, fun n hn => (hφ m n).mpr ?_⟩
    intro h
    exact hm (Finset.mem_image.mpr ⟨n, hn, h.symm⟩)
  obtain ⟨m, hm⟩ := hM.realize_sequence φ hfin
  have hr : m ∈ Set.range e := he ▸ Set.mem_univ m
  obtain ⟨n, hn⟩ := hr
  exact (hφ m n).mp (hm n) hn.symm

namespace CountableUltrapower

/-- The quotient has at most continuum many elements for a countable base. -/
theorem cardinal_le_continuum [Countable M] :
    Cardinal.mk (CountableUltrapower M) ≤ Cardinal.continuum := by
  calc
    Cardinal.mk (CountableUltrapower M) ≤ Cardinal.mk (ℕ → M) := Cardinal.mk_quotient_le
    _ = Cardinal.mk M ^ Cardinal.aleph0 := by
      simp only [Cardinal.mk_arrow, Cardinal.mk_nat, Cardinal.lift_id', Cardinal.lift_aleph0]
    _ ≤ Cardinal.aleph0 ^ Cardinal.aleph0 :=
      Cardinal.power_le_power_right (Cardinal.mk_le_aleph0_iff.mpr inferInstance)
    _ = Cardinal.continuum := Cardinal.aleph0_power_aleph0

include L in
/-- Under CH the ultrapower of an infinite countable structure has size aleph
one. Infinitude of the base is necessary; finite structures have no such
elementary extension. -/
theorem cardinal_eq_aleph_one [Countable M] [Infinite M]
    (hCH : Cardinal.continuum.{w} = Cardinal.aleph 1) :
    Cardinal.mk (CountableUltrapower M) = Cardinal.aleph 1 := by
  let : Infinite (CountableUltrapower M) :=
    Infinite.of_injective (diagonal (L := L) (M := M)) (diagonal (L := L) (M := M)).injective
  apply le_antisymm
  · exact hCH ▸ cardinal_le_continuum (M := M)
  · apply Cardinal.aleph_one_le_iff.mpr
    apply lt_of_not_ge
    intro h
    exact (countablySaturated (L := L) (M := M)).not_countable
      (Cardinal.mk_le_aleph0_iff.mp h)

end CountableUltrapower

/-- Under CH every infinite countable structure admits an elementary extension
of size aleph one realizing all countable finitely satisfiable partial types.
The extension is explicitly the nonprincipal ultrapower on the naturals. -/
theorem exists_countablySaturated_elementary_extension_aleph_one
    [Countable M] [Infinite M]
    (hCH : Cardinal.continuum.{w} = Cardinal.aleph 1) :
    ∃ (N : Type w) (s : L.Structure N),
      @CountablySaturated L N s ∧
      Nonempty (@FirstOrder.Language.ElementaryEmbedding L M N inferInstance s) ∧
      Cardinal.mk N = Cardinal.aleph 1 := by
  refine ⟨CountableUltrapower M, inferInstance, CountableUltrapower.countablySaturated,
    ⟨CountableUltrapower.diagonal⟩, ?_⟩
  exact CountableUltrapower.cardinal_eq_aleph_one (L := L) hCH

end

end Scotts.ModelTheory
end Mod_Scotts_ModelTheory_SaturatedExistence

section Mod_Scotts_ModelTheory_SaturationTransport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countable partial-type saturation is invariant under actual first-order isomorphisms. -/

open FirstOrder

namespace Scotts.ModelTheory

universe u v w w'

variable {L : Language.{u, v}} {M : Type w} {N : Type w'}
variable [L.Structure M] [L.Structure N]

theorem realizesWithParameters_relabel_equiv (e : M ≃[L] N)
    (φ : L.Formula (N ⊕ Unit)) (m : M) :
    RealizesWithParameters m (φ.relabel (Sum.map e.symm id)) ↔
      RealizesWithParameters (e m) φ := by
  rw [RealizesWithParameters, Language.Formula.realize_relabel]
  have hv : (Sum.elim id (fun _ : Unit => m)) ∘ Sum.map e.symm id =
      Sum.elim e.symm (fun _ => m) := by
    funext z
    cases z <;> rfl
  have hw : e ∘ Sum.elim e.symm (fun _ : Unit => m) =
      Sum.elim id (fun _ => e m) := by
    funext z
    cases z with
    | inl a => exact e.apply_symm_apply a
    | inr z => rfl
  rw [hv]
  exact (Language.StrongHomClass.realize_formula e φ
    (v := Sum.elim e.symm (fun _ => m))).symm.trans
    (by rw [hw]; rfl)

/-- Transport saturation along a genuine first-order isomorphism, allowing
different carrier universes (as needed for actual set presentations). -/
theorem CountablySaturated.of_equiv (hM : CountablySaturated L M) (e : M ≃[L] N) :
    CountablySaturated L N := by
  classical
  intro p hp hfin
  by_cases hne : p.Nonempty
  · obtain ⟨φ, rfl⟩ := hp.exists_eq_range hne
    let ψ (n : ℕ) := (φ n).relabel (Sum.map e.symm id)
    have hf : ∀ s : Finset ℕ, ∃ m : M, ∀ n ∈ s, RealizesWithParameters m (ψ n) := by
      intro s
      obtain ⟨a, ha⟩ := hfin (s.image φ) (by
        intro χ hχ
        obtain ⟨n, _, rfl⟩ := Finset.mem_image.mp hχ
        exact ⟨n, rfl⟩)
      refine ⟨e.symm a, fun n hn => ?_⟩
      apply (realizesWithParameters_relabel_equiv e (φ n) (e.symm a)).mpr
      simpa only [e.apply_symm_apply] using
        ha (φ n) (Finset.mem_image.mpr ⟨n, hn, rfl⟩)
    obtain ⟨m, hm⟩ := hM.realize_sequence ψ hf
    refine ⟨e m, ?_⟩
    rintro χ ⟨n, rfl⟩
    exact (realizesWithParameters_relabel_equiv e (φ n) m).mp (hm n)
  · obtain ⟨a, _⟩ := hfin ∅ (by simp)
    exact ⟨a, fun φ hφ => (hne ⟨φ, hφ⟩).elim⟩

end Scotts.ModelTheory
end Mod_Scotts_ModelTheory_SaturationTransport

section Mod_Scotts_SetTheory_Reflection
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# External rank reflection in `ZFSet`

All satisfaction in this module is Mathlib's actual first-order semantics in Lean's metatheory.
No internally definable truth predicate is assumed. Smallness of the members of each `ZFSet`
bounds the ranks of chosen witnesses, and an omega-length closure sequence collects the witnesses
needed by the Tarski--Vaught test. This external argument may close under all formulas at once;
it does not assert that ZFC internally proves a uniform reflection statement for its own truth.
-/

universe u

open FirstOrder FirstOrder.Language
open scoped FirstOrder

namespace Scotts.SetTheory

/-- The actual membership structure on Mathlib's universe of sets. -/
instance zfSetMembershipStructure : membershipLanguage.Structure ZFSet.{u} where
  funMap := fun f => Empty.elim f
  RelMap := fun r xs => match r with
    | .mem => xs 0 ∈ xs 1

/-- The inclusion of a rank segment preserves exactly the atomic membership structure. -/
def rankSegmentEmbedding (θ : Ordinal.{u}) :
    RankSegment θ ↪[membershipLanguage] ZFSet.{u} where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_fun' := fun f => Empty.elim f
  map_rel' := fun r _ => by cases r; rfl

namespace Reflection

/-- A formula asking for one witness after a finite tuple of parameters in `V_ θ`. -/
abbrev WitnessRequest (θ : Ordinal.{u}) :=
  Σ n : ℕ, membershipLanguage.BoundedFormula Empty (n + 1) × (Fin n → RankSegment θ)

/-- A selected witness; if there is no witness, its value is irrelevant. -/
noncomputable def witness {θ : Ordinal.{u}} (r : WitnessRequest θ) : ZFSet.{u} :=
  Classical.epsilon fun x => r.2.1.Realize default (Fin.snoc (fun i => (r.2.2 i).val) x)

theorem witness_spec {θ : Ordinal.{u}} (r : WitnessRequest θ)
    (h : ∃ x : ZFSet.{u},
      r.2.1.Realize default (Fin.snoc (fun i => (r.2.2 i).val) x)) :
    r.2.1.Realize default (Fin.snoc (fun i => (r.2.2 i).val) (witness r)) :=
  Classical.epsilon_spec h

/-- A bound strictly above the previous height and the ranks of all selected witnesses. -/
noncomputable def witnessBound (θ : Ordinal.{u}) : Ordinal.{u} :=
  max (θ + 1) (⨆ r : WitnessRequest θ, (witness r).rank + 1)

theorem lt_witnessBound (θ : Ordinal.{u}) : θ < witnessBound θ :=
  (by simp : θ < θ + 1).trans_le (le_max_left _ _)

theorem witness_rank_lt {θ : Ordinal.{u}} (r : WitnessRequest θ) :
    (witness r).rank < witnessBound θ := by
  have h : (witness r).rank + 1 ≤ ⨆ s : WitnessRequest θ, (witness s).rank + 1 :=
    Ordinal.le_iSup _ r
  exact (by simp : (witness r).rank < (witness r).rank + 1).trans_le
    (h.trans (le_max_right _ _))

/-- Repeatedly add all witnesses for the previous rank segment. -/
noncomputable def sequence (base : Ordinal.{u}) : ℕ → Ordinal.{u}
  | 0 => base + 1
  | n + 1 => witnessBound (sequence base n)

theorem sequence_strictMono (base : Ordinal.{u}) : StrictMono (sequence base) :=
  strictMono_nat_of_lt_succ fun n => lt_witnessBound (sequence base n)

/-- The limit of the witness-closure construction. -/
noncomputable def height (base : Ordinal.{u}) : Ordinal.{u} :=
  ⨆ n : ℕ, sequence base n

theorem base_lt_height (base : Ordinal.{u}) : base < height base := by
  have h : sequence base 0 ≤ height base := Ordinal.le_iSup _ 0
  exact (by simp [sequence] : base < sequence base 0).trans_le h

/-- A finite tuple in the limit rank segment already occurs in one stage. -/
theorem parameters_captured (base : Ordinal.{u}) {n : ℕ}
    (v : Fin n → RankSegment (height base)) :
    ∃ k : ℕ, ∀ i, (v i).val ∈ ZFSet.vonNeumann (sequence base k) := by
  classical
  have hi : ∀ i, ∃ k : ℕ, (v i).val ∈ ZFSet.vonNeumann (sequence base k) := by
    intro i
    have h := ZFSet.mem_vonNeumann.mp (v i).property
    obtain ⟨k, hk⟩ := (Ordinal.lt_iSup_iff).mp h
    exact ⟨k, ZFSet.mem_vonNeumann.mpr hk⟩
  choose k hk using hi
  refine ⟨Finset.univ.sup k, fun i => ?_⟩
  exact ZFSet.vonNeumann_subset_of_le
    ((sequence_strictMono base).monotone (Finset.le_sup (Finset.mem_univ i))) (hk i)

/-- Every true existential request with parameters in the final segment has a witness there. -/
theorem witness_in_height (base : Ordinal.{u}) (n : ℕ)
    (φ : membershipLanguage.BoundedFormula Empty (n + 1))
    (v : Fin n → RankSegment (height base)) (a : ZFSet.{u})
    (ha : φ.Realize default (Fin.snoc (fun i => (v i).val) a)) :
    ∃ b : RankSegment (height base),
      φ.Realize default (Fin.snoc (fun i => (v i).val) b.val) := by
  obtain ⟨k, hk⟩ := parameters_captured base v
  let v' : Fin n → RankSegment (sequence base k) := fun i => ⟨(v i).val, hk i⟩
  let r : WitnessRequest (sequence base k) := ⟨n, φ, v'⟩
  have hw : (witness r).rank < height base :=
    (witness_rank_lt r).trans_le (Ordinal.le_iSup (sequence base) (k + 1))
  refine ⟨⟨witness r, ZFSet.mem_vonNeumann.mpr hw⟩, ?_⟩
  exact witness_spec r ⟨a, ha⟩

end Reflection

/-- The constructed rank segment is elementary for actual external first-order satisfaction. -/
theorem reflection_height_elementary (base : Ordinal.{u}) {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n))
    (v : Fin n → RankSegment (Reflection.height base)) :
    φ.Realize (fun i => (v i).val) ↔ φ.Realize v := by
  apply (rankSegmentEmbedding (Reflection.height base)).isElementary_of_exists
  intro n ψ v a ha
  have ha' : ψ.Realize (default : Empty → ZFSet.{u})
      (Fin.snoc (fun i => (v i).val) a) := by
    convert ha using 1
    rfl
  obtain ⟨b, hb⟩ := Reflection.witness_in_height base n ψ v a ha'
  refine ⟨b, ?_⟩
  convert hb using 1
  rfl

/-- Above every bound is a rank segment reflecting any prescribed finite list of formulas.

The quantification over formulas and the satisfaction predicates here are external, in Lean's
metatheory. Internal coding and internal reflection are separate later obligations.
-/
theorem exists_rank_reflecting (base : Ordinal.{u}) (n : ℕ)
    (formulas : List (membershipLanguage.Formula (Fin n))) :
    ∃ θ : Ordinal.{u}, base < θ ∧
      ∀ φ ∈ formulas, ∀ v : Fin n → RankSegment θ,
        φ.Realize (fun i => (v i).val) ↔ φ.Realize v := by
  exact ⟨Reflection.height base, Reflection.base_lt_height base,
    fun φ _ v => reflection_height_elementary base φ v⟩

end Scotts.SetTheory
end Mod_Scotts_SetTheory_Reflection

section Mod_Scotts_SetTheory_SatisfactionCodes
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Set-sized satisfaction with genuine syntax and assignment codes

The natural-number syntax encoding below is obtained from Mathlib's explicit formula list
encoding and decoder, not from an arbitrary enumeration. Assignments are finite set-theoretic
graphs. For every actual set `A`, `satisfactionSet A` is an actual `ZFSet`; membership of a coded
entry is proved equivalent to actual first-order satisfaction in `(A, ∈)`.

This is a semantic set construction in Lean's metatheory. It does not yet prove that its
construction is uniformly first-order definable inside set theory. The constructor equations at
the end provide the recursion specification needed for that further theorem.
-/

universe u

open FirstOrder FirstOrder.Language

namespace Scotts.SetTheory.SatisfactionCodes

instance emptyFunctionSymbols : IsEmpty (Σ n, membershipLanguage.Functions n) :=
  ⟨fun f => Empty.elim f.2⟩

/-- The pure membership language has exactly one relation symbol. -/
def relationSymbolsEquivUnit : (Σ n, membershipLanguage.Relations n) ≃ Unit where
  toFun := fun _ => ()
  invFun := fun _ => ⟨2, MembershipRelation.mem⟩
  left_inv := fun ⟨_, r⟩ => by cases r; rfl
  right_inv := fun x => by cases x; rfl

instance relationSymbolsEncodable : Encodable (Σ n, membershipLanguage.Relations n) :=
  Encodable.ofEquiv Unit relationSymbolsEquivUnit

/-- A formula together with the length of its finite variable context. -/
abbrev Syntax := Σ n : ℕ, membershipLanguage.BoundedFormula Empty n

private abbrev Alphabet :=
  (Σ k, membershipLanguage.Term (Empty ⊕ Fin k)) ⊕
    ((Σ n, membershipLanguage.Relations n) ⊕ ℕ)

/-- Explicit coding inherited from Mathlib's verified list parser. -/
instance syntaxEncodable : Encodable Syntax :=
  let e : Computability.Encoding Syntax Alphabet := BoundedFormula.encoding
  Encodable.ofLeftInjection e.encode e.decode e.decode_encode

def encodeSyntax (φ : Syntax) : ℕ := Encodable.encode φ

def decodeSyntax (n : ℕ) : Option Syntax := Encodable.decode n

@[simp] theorem decode_encodeSyntax (φ : Syntax) : decodeSyntax (encodeSyntax φ) = some φ :=
  Encodable.encodek φ

theorem encodeSyntax_injective : Function.Injective encodeSyntax :=
  Encodable.encode_injective

/-- Free finite variables can be expressed in the coded bounded-variable syntax. -/
def formulaSyntax {n : ℕ} (φ : membershipLanguage.Formula (Fin n)) : Syntax :=
  ⟨n, BoundedFormula.relabel Sum.inr φ⟩

/-- The von Neumann natural used to represent an index or syntax code. -/
noncomputable def natSet (n : ℕ) : ZFSet.{u} := (n : Ordinal.{u}).toZFSet

theorem natSet_injective : Function.Injective (natSet : ℕ → ZFSet.{u}) := by
  intro m n h
  exact_mod_cast (Ordinal.toZFSet_injective h)

/-- A finite assignment is represented by its graph, with von Neumann natural indices. -/
noncomputable def assignmentGraph {n : ℕ} (v : Fin n → ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun i => ZFSet.pair (natSet i.val) (v i)

theorem assignmentGraph_injective {n : ℕ} :
    Function.Injective (assignmentGraph : (Fin n → ZFSet.{u}) → ZFSet.{u}) := by
  intro v w h
  funext i
  have hi : ZFSet.pair (natSet i.val) (v i) ∈ assignmentGraph w := by
    rw [← h]
    exact ZFSet.mem_range_self (f := fun j : Fin n => ZFSet.pair (natSet j.val) (v j)) i
  obtain ⟨j, hj⟩ := ZFSet.mem_range.mp hi
  obtain ⟨hij, hval⟩ := ZFSet.pair_inj.mp hj
  have hji : j = i := Fin.ext (natSet_injective hij)
  subst j
  exact hval.symm

/-- The actual pure-membership structure with domain the members of `A`. -/
instance setStructure (A : ZFSet.{u}) : membershipLanguage.Structure A where
  funMap := fun f => Empty.elim f
  RelMap := fun r xs => match r with
    | .mem => (xs 0).val ∈ (xs 1).val

/-- A syntax object and an assignment of all its variables to members of `A`. -/
abbrev Entry (A : ZFSet.{u}) := Σ φ : Syntax, Fin φ.1 → A

/-- Set code of a formula/assignment entry. The syntax code already includes its arity. -/
noncomputable def entryCode {A : ZFSet.{u}} (e : Entry A) : ZFSet.{u} :=
  ZFSet.pair (natSet (encodeSyntax e.1)) (assignmentGraph fun i => (e.2 i).val)

theorem entryCode_injective (A : ZFSet.{u}) :
    Function.Injective (entryCode : Entry A → ZFSet.{u}) := by
  rintro ⟨φ, v⟩ ⟨ψ, w⟩ h
  obtain ⟨hsyntax, hgraph⟩ := ZFSet.pair_inj.mp h
  have hφ : φ = ψ := encodeSyntax_injective (natSet_injective hsyntax)
  subst ψ
  have hvw : v = w := by
    have hvals := assignmentGraph_injective hgraph
    funext i
    exact Subtype.ext (congrFun hvals i)
  subst w
  rfl

/-- Actual first-order satisfaction of an entry, with no free variables left unassigned. -/
def Entry.True {A : ZFSet.{u}} (e : Entry A) : Prop :=
  e.1.2.Realize default e.2

/-- The actual set of all codes of true entries in `(A, ∈)`. -/
noncomputable def satisfactionSet (A : ZFSet.{u}) : ZFSet.{u} :=
  ZFSet.range fun e : {e : Entry A // e.True} => entryCode e.val

/-- Faithfulness: set membership is exactly actual first-order satisfaction. -/
@[simp] theorem entryCode_mem_satisfactionSet_iff {A : ZFSet.{u}} (e : Entry A) :
    entryCode e ∈ satisfactionSet A ↔ e.True := by
  constructor
  · intro h
    obtain ⟨f, hf⟩ := ZFSet.mem_range.mp h
    have he : f.val = e := entryCode_injective A hf
    exact he ▸ f.property
  · intro h
    exact ZFSet.mem_range_self (⟨e, h⟩ : {e : Entry A // e.True})

theorem formula_entry_mem_iff {A : ZFSet.{u}} {n : ℕ}
    (φ : membershipLanguage.Formula (Fin n)) (v : Fin n → A) :
    entryCode ⟨formulaSyntax φ, v⟩ ∈ satisfactionSet A ↔ φ.Realize v := by
  rw [entryCode_mem_satisfactionSet_iff]
  exact Formula.realize_relabel_sumInr φ

/-- Falsity has no satisfying assignment. -/
@[simp] theorem falsum_entry_not_mem {A : ZFSet.{u}} {n : ℕ} (v : Fin n → A) :
    entryCode ⟨⟨n, .falsum⟩, v⟩ ∉ satisfactionSet A := by
  rw [entryCode_mem_satisfactionSet_iff]
  exact id

/-- The equality clause of the satisfaction recursion. -/
theorem equal_entry_mem_iff {A : ZFSet.{u}} {n : ℕ}
    (t₁ t₂ : membershipLanguage.Term (Empty ⊕ Fin n)) (v : Fin n → A) :
    entryCode ⟨⟨n, .equal t₁ t₂⟩, v⟩ ∈ satisfactionSet A ↔
      t₁.realize (Sum.elim default v) = t₂.realize (Sum.elim default v) := by
  rw [entryCode_mem_satisfactionSet_iff]
  rfl

/-- The sole non-equality atomic clause is actual membership between the interpreted terms. -/
theorem mem_entry_mem_iff {A : ZFSet.{u}} {n : ℕ}
    (t₁ t₂ : membershipLanguage.Term (Empty ⊕ Fin n)) (v : Fin n → A) :
    entryCode ⟨⟨n, .rel MembershipRelation.mem ![t₁, t₂]⟩, v⟩ ∈ satisfactionSet A ↔
      (t₁.realize (Sum.elim default v)).val ∈
        (t₂.realize (Sum.elim default v)).val := by
  rw [entryCode_mem_satisfactionSet_iff]
  rfl

/-- The implication clause of the satisfaction recursion. -/
theorem imp_entry_mem_iff {A : ZFSet.{u}} {n : ℕ}
    (φ ψ : membershipLanguage.BoundedFormula Empty n) (v : Fin n → A) :
    entryCode ⟨⟨n, φ.imp ψ⟩, v⟩ ∈ satisfactionSet A ↔
      (entryCode ⟨⟨n, φ⟩, v⟩ ∈ satisfactionSet A →
        entryCode ⟨⟨n, ψ⟩, v⟩ ∈ satisfactionSet A) := by
  simp only [entryCode_mem_satisfactionSet_iff]
  rfl

/-- The universal-quantifier clause, with the assignment extended by its final variable. -/
theorem all_entry_mem_iff {A : ZFSet.{u}} {n : ℕ}
    (φ : membershipLanguage.BoundedFormula Empty (n + 1)) (v : Fin n → A) :
    entryCode ⟨⟨n, φ.all⟩, v⟩ ∈ satisfactionSet A ↔
      ∀ x : A, entryCode ⟨⟨n + 1, φ⟩, Fin.snoc v x⟩ ∈ satisfactionSet A := by
  simp only [entryCode_mem_satisfactionSet_iff]
  rfl

/-- Membership of a specific syntactic entry in a proposed satisfaction set. -/
def Holds {A : ZFSet.{u}} (S : ZFSet.{u}) {n : ℕ}
    (φ : membershipLanguage.BoundedFormula Empty n) (v : Fin n → A) : Prop :=
  entryCode ⟨⟨n, φ⟩, v⟩ ∈ S

/-- An external recursion specification using the actual syntax constructors and set codes.

The only semantic primitives in its atomic clauses are interpretation of terms and membership.
There is no occurrence of formula satisfaction in the specification.
-/
structure RecursionSpec (A S : ZFSet.{u}) : Prop where
  noJunk : ∀ z ∈ S, ∃ e : Entry A, entryCode e = z
  falsum_clause : ∀ {n} (v : Fin n → A), ¬Holds S .falsum v
  equal_clause : ∀ {n} (t₁ t₂ : membershipLanguage.Term (Empty ⊕ Fin n)) (v : Fin n → A),
    Holds S (.equal t₁ t₂) v ↔
      t₁.realize (Sum.elim default v) = t₂.realize (Sum.elim default v)
  rel_clause : ∀ {n k} (r : membershipLanguage.Relations k)
    (ts : Fin k → membershipLanguage.Term (Empty ⊕ Fin n)) (v : Fin n → A),
    Holds S (.rel r ts) v ↔
      FirstOrder.Language.Structure.RelMap r (fun i => (ts i).realize (Sum.elim default v))
  imp_clause : ∀ {n} (φ ψ : membershipLanguage.BoundedFormula Empty n) (v : Fin n → A),
    Holds S (φ.imp ψ) v ↔ (Holds S φ v → Holds S ψ v)
  all_clause : ∀ {n} (φ : membershipLanguage.BoundedFormula Empty (n + 1)) (v : Fin n → A),
    Holds S φ.all v ↔ ∀ x : A, Holds S φ (Fin.snoc v x)

/-- The actual satisfaction set satisfies the syntactic recursion specification. -/
theorem satisfactionSet_recursionSpec (A : ZFSet.{u}) :
    RecursionSpec A (satisfactionSet A) where
  noJunk := by
    intro z hz
    obtain ⟨e, he⟩ := ZFSet.mem_range.mp hz
    exact ⟨e.val, he⟩
  falsum_clause := falsum_entry_not_mem
  equal_clause := equal_entry_mem_iff
  rel_clause := by
    intro n k r ts v
    rw [Holds, entryCode_mem_satisfactionSet_iff]
    rfl
  imp_clause := imp_entry_mem_iff
  all_clause := all_entry_mem_iff

/-- Structural induction proves that any solution of the recursion has the correct truth values. -/
theorem RecursionSpec.holds_iff_realize {A S : ZFSet.{u}} (h : RecursionSpec A S)
    {n : ℕ} (φ : membershipLanguage.BoundedFormula Empty n) (v : Fin n → A) :
    Holds S φ v ↔ φ.Realize default v := by
  induction φ with
  | falsum => exact iff_false_intro (h.falsum_clause v)
  | equal t₁ t₂ => exact h.equal_clause t₁ t₂ v
  | rel r ts => exact h.rel_clause r ts v
  | imp φ ψ ihφ ihψ =>
    exact (h.imp_clause φ ψ v).trans (imp_congr (ihφ v) (ihψ v))
  | all φ ih =>
    exact (h.all_clause φ v).trans (forall_congr' fun x => ih (Fin.snoc v x))

/-- The recursion clauses, together with exclusion of malformed entries, characterize the set
uniquely. This is an external uniqueness theorem, not yet a first-order definition of `Sat`. -/
theorem RecursionSpec.eq_satisfactionSet {A S : ZFSet.{u}} (h : RecursionSpec A S) :
    S = satisfactionSet A := by
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    obtain ⟨e, he⟩ := h.noJunk z hz
    rw [← he]
    apply (entryCode_mem_satisfactionSet_iff e).mpr
    apply (h.holds_iff_realize e.1.2 e.2).mp
    change entryCode e ∈ S
    rw [he]
    exact hz
  · intro hz
    obtain ⟨e, he⟩ := ZFSet.mem_range.mp hz
    rw [← he]
    exact (h.holds_iff_realize e.val.1.2 e.val.2).mpr e.property

theorem recursionSpec_iff_eq (A S : ZFSet.{u}) :
    RecursionSpec A S ↔ S = satisfactionSet A := by
  constructor
  · exact RecursionSpec.eq_satisfactionSet
  · rintro rfl
    exact satisfactionSet_recursionSpec A

end Scotts.SetTheory.SatisfactionCodes
end Mod_Scotts_SetTheory_SatisfactionCodes

section Mod_Scotts_Category_FlipCover
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The finite-flip cover

The category coinitiality argument needs only finite initial flips and the
single infinite flip. We define final segments by initial agreement itself,
so no least-disagreement function or minimization theorem is required.

All regularity hypotheses concern the displayed sets and maps. In particular
this file does not assume regularity for every ambient subset of a space.
-/

namespace Scotts.Category

universe u v

structure FlipData (X : Type u) (M : Type v) where
  bit : X → M → Bool
  finiteFlip : ℕ → X → X
  infiniteFlip : X → X
  tail : ℕ → X → X
  tail_comp : ∀ n x, infiniteFlip (tail n x) = finiteFlip n x

namespace FlipData

variable {X : Type u} {M : Type v} [LinearOrder M]

def agreesBelow (D : FlipData X M) (positions : Set M) (cutoff : ℕ → M)
    (n : ℕ) (x : X) (b : M) : Prop :=
  ∀ m ∈ positions, cutoff n < m → m < b → D.bit (D.finiteFlip n x) m = D.bit x m

def finalSegment (D : FlipData X M) (I : NullIdeal X)
    (A positions : Set M) (cutoff : ℕ → M) (n : ℕ) (U : Set X) : Set M :=
  {b | b ∈ A ∧ I.null {x | x ∈ U ∧ D.agreesBelow positions cutoff n x b}}

theorem finalSegment_final (D : FlipData X M) (I : NullIdeal X)
    (A positions : Set M) (cutoff : ℕ → M) (n : ℕ) (U : Set X)
    {a b : M} (ha : a ∈ D.finalSegment I A positions cutoff n U)
    (hb : b ∈ A) (hab : a ≤ b) :
    b ∈ D.finalSegment I A positions cutoff n U := by
  refine ⟨hb, I.mono ?_ ha.2⟩
  intro x hx
  exact ⟨hx.1, fun m hm hcut hma => hx.2 m hm hcut (hma.trans_le hab)⟩

/-- The local finite-flip agreement bound makes every final segment proper. -/
theorem finalSegment_proper (D : FlipData X M) (I : NullIdeal X)
    (A positions : Set M) (cutoff : ℕ → M) (n : ℕ) (U : Set X)
    (basic : Set (Set X))
    (hpositive : ∀ W ∈ basic, ¬ I.null W)
    (hlocal : ∃ H ∈ A, ∃ W ∈ basic, W ⊆ U ∧
      I.null {x | x ∈ W ∧ ¬ D.agreesBelow positions cutoff n x H}) :
    ∃ H ∈ A, H ∉ D.finalSegment I A positions cutoff n U := by
  obtain ⟨H, hH, W, hW, hWU, hbad⟩ := hlocal
  refine ⟨H, hH, fun h => ?_⟩
  exact positive_of_local_conull I (fun x => D.agreesBelow positions cutoff n x H)
    hWU (hpositive W hW) hbad h.2

/-- The infinite flip and an eventually cylinder-preserving tail force
every nonstandard bound into one of the final segments. -/
theorem finalSegment_cover (D : FlipData X M) (I : NullIdeal X)
    (A positions : Set M) (cutoff : ℕ → M) (basic : Set (Set X))
    (hAP : A ⊆ positions)
    (hcut : ∀ n m, m ∈ A → cutoff n < m)
    (hbelow : ∀ d ∈ A, ∀ H ∈ A, ∃ m ∈ A, m < d ∧ m < H)
    (htail : ∀ W ∈ basic, ∃ n, ∀ x ∈ W, D.tail n x ∈ W)
    (hnull : ∀ n E, I.null E → I.null (D.tail n ⁻¹' E))
    (hinfinite : ∃ H ∈ A, ∃ U ∈ basic,
      I.null {x | x ∈ U ∧ ¬ ∀ m ∈ A, m < H →
        D.bit (D.infiniteFlip x) m ≠ D.bit x m})
    (hdecision : ∀ U ∈ basic, ∀ m ∈ A, ∃ W ∈ basic, W ⊆ U ∧
      ∃ c : Bool, I.null {x | x ∈ W ∧ D.bit (D.infiniteFlip x) m ≠ c}) :
    ∀ d ∈ A, ∃ n, ∃ W ∈ basic, d ∈ D.finalSegment I A positions cutoff n W := by
  classical
  intro d hd
  obtain ⟨H, hH, U, hU, hbad⟩ := hinfinite
  obtain ⟨m, hm, hmd, hmH⟩ := hbelow d hd H hH
  obtain ⟨W, hW, hWU, c, hconst⟩ := hdecision U hU m hm
  obtain ⟨n, hn⟩ := htail W hW
  refine ⟨n, W, hW, hd, ?_⟩
  let E : Set X := {x | x ∈ W ∧ D.bit (D.infiniteFlip x) m ≠ c}
  let B : Set X := {x | x ∈ U ∧ ¬ ∀ m ∈ A, m < H →
    D.bit (D.infiniteFlip x) m ≠ D.bit x m}
  apply I.mono (t := (E ∪ D.tail n ⁻¹' E) ∪ B)
  · intro x hx
    by_cases hxE : x ∈ E
    · exact Or.inl (Or.inl hxE)
    by_cases hxtE : D.tail n x ∈ E
    · exact Or.inl (Or.inr hxtE)
    by_cases hxB : x ∈ B
    · exact Or.inr hxB
    have hc₁ : D.bit (D.infiniteFlip x) m = c := by
      by_contra he
      exact hxE ⟨hx.1, he⟩
    have hc₂ : D.bit (D.infiniteFlip (D.tail n x)) m = c := by
      by_contra he
      exact hxtE ⟨hn x hx.1, he⟩
    have hne : D.bit (D.infiniteFlip x) m ≠ D.bit x m := by
      intro he
      exact hxB ⟨hWU hx.1, fun hall => hall m hm hmH he⟩
    have heq : D.bit (D.finiteFlip n x) m = D.bit (D.infiniteFlip x) m := by
      rw [← D.tail_comp n x]
      exact hc₂.trans hc₁.symm
    exact (hne (heq.symm.trans (hx.2 m (hAP hm) (hcut n m hm) hmd))).elim
  · exact I.union (I.union hconst (hnull n E hconst)) hbad

/-- The complete abstract coinitiality conclusion. The local bounds and
regularity instances are explicit; verifying them in the Cohen inner model
is a separate theorem, not an assumption about all ambient sets. -/
theorem exists_countable_coinitial (D : FlipData X M) (I : NullIdeal X)
    (A positions : Set M) (cutoff : ℕ → M) (basic : Set (Set X))
    (hcountable : basic.Countable)
    (hpositive : ∀ W ∈ basic, ¬ I.null W)
    (hAP : A ⊆ positions)
    (hcut : ∀ n m, m ∈ A → cutoff n < m)
    (hbelow : ∀ d ∈ A, ∀ H ∈ A, ∃ m ∈ A, m < d ∧ m < H)
    (htail : ∀ W ∈ basic, ∃ n, ∀ x ∈ W, D.tail n x ∈ W)
    (hnull : ∀ n E, I.null E → I.null (D.tail n ⁻¹' E))
    (hfinite : ∀ n, ∀ U ∈ basic, ∃ H ∈ A, ∃ W ∈ basic, W ⊆ U ∧
      I.null {x | x ∈ W ∧ ¬ D.agreesBelow positions cutoff n x H})
    (hinfinite : ∃ H ∈ A, ∃ U ∈ basic,
      I.null {x | x ∈ U ∧ ¬ ∀ m ∈ A, m < H →
        D.bit (D.infiniteFlip x) m ≠ D.bit x m})
    (hdecision : ∀ U ∈ basic, ∀ m ∈ A, ∃ W ∈ basic, W ⊆ U ∧
      ∃ c : Bool, I.null {x | x ∈ W ∧ D.bit (D.infiniteFlip x) m ≠ c}) :
    ∃ C : Set M, C.Countable ∧ C ⊆ A ∧ ∀ d ∈ A, ∃ c ∈ C, c < d := by
  let : Countable basic := hcountable.to_subtype
  apply countable_coinitial_of_proper_final_cover A
    (fun k : ℕ × basic => D.finalSegment I A positions cutoff k.1 k.2.val)
  · intro k a ha b hb hab
    exact D.finalSegment_final I A positions cutoff k.1 k.2.val ha hb hab
  · intro k
    exact D.finalSegment_proper I A positions cutoff k.1 k.2.val basic hpositive
      (hfinite k.1 k.2.val k.2.property)
  · intro d hd
    obtain ⟨n, W, hW, hdW⟩ := D.finalSegment_cover I A positions cutoff basic
      hAP hcut hbelow htail hnull hinfinite hdecision d hd
    exact ⟨⟨n, W, hW⟩, hdW⟩

end FlipData

end Scotts.Category
end Mod_Scotts_Category_FlipCover


