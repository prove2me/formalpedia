-- Prove2me | Definitions.hex_16.hex_0e.Def_definable_saturated_scotts_30
-- name    : definable_saturated_scotts_30
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:09:09.150652+00:00
-- url     : https://prove2.me/theorems/160e8ef1-b723-5256-a179-7bfba574bfd4
-- title:
--   Definable saturated arithmetic: forcing and category library (part 30)
-- statement:
--   Part 30 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.HereditarySequences, Scotts.Cohen.CollapsedPartialAutoActions, Scotts.Cohen.SparseGenericConstruction, Scotts.Forcing.CollapseKernelRecursion, Scotts.Forcing.ArithmeticFormulaConstruction, Scotts.Forcing.BooleanArithmeticCongruence, Scotts.Forcing.BooleanArithmeticFormulaSoundness, Scotts.Forcing.InternalUltrafilterLogic, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_e6.hex_75.Def_definable_saturated_scotts_29
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Small.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Dirac
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
import Mathlib.ModelTheory.Arithmetic.Presburger.Basic
import Mathlib.ModelTheory.Definability
import Mathlib.ModelTheory.ElementaryMaps
import Mathlib.ModelTheory.Encoding
import Mathlib.ModelTheory.Satisfiability
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Ultraproducts
import Mathlib.Order.CompleteBooleanAlgebra
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Order.FixedPoints
import Mathlib.Order.GaloisConnection.Basic
import Mathlib.Order.Hom.BoundedLattice
import Mathlib.Order.Hom.CompleteLattice
import Mathlib.Order.PFilter
import Mathlib.Order.WellFounded
import Mathlib.Order.WithBot
import Mathlib.Order.Zorn
import Mathlib.Probability.ProductMeasure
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

section Mod_Scotts_Cohen_HereditarySequences
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual set and function graphs of countable hereditary families. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundRealHereditary

variable {I : Type}

theorem definable_insert1 (x y : bSet (Algebra I)) {Γ : Algebra I}
    (hx : Γ ≤ definable x) (hy : Γ ≤ definable y) :
    Γ ≤ definable (bSet.insert1 x y) := by
  let e : Bool → bSet (Algebra I) := fun b => if b then x else y
  have he : ∀ j, Γ ≤ definable (e j) := by
    intro j
    cases j
    · exact hy
    · exact hx
  apply definable_of_countable_parameters e (bSet.insert1 x y) he
  intro σ _ he
  rw [Expanded.mapName_insert1]
  exact bv_trans (subst_congr_insert1_left' (he true)) (subst_congr_insert1_right' (he false))

theorem hereditary_insert1 (x y : bSet (Algebra I)) {Γ : Algebra I}
    (hx : Γ ≤ hereditary x) (hy : Γ ≤ hereditary y) :
    Γ ≤ hereditary (bSet.insert1 x y) := by
  rw [hereditary_recursion]
  refine le_inf (definable_insert1 x y (hx.trans (hereditary_le_definable x))
    (hy.trans (hereditary_le_definable y))) ?_
  apply le_iInf; intro z; rw [← _root_.deduction]
  rw [show z ∈ᴮ bSet.insert1 x y = (z =ᴮ x) ⊔ (z ∈ᴮ y) from mem_insert1, inf_sup_left]
  apply sup_le
  · exact (le_inf (inf_le_right.trans_eq bv_eq_symm) (inf_le_left.trans hx)).trans (hereditary_ext x z)
  · exact (le_inf (inf_le_left.trans hy) inf_le_right).trans (hereditary_transitive y z)

theorem hereditary_empty : (⊤ : Algebra I) ≤ hereditary (∅ : bSet (Algebra I)) :=
  by simpa only [check_empty_eq_empty] using (check_hereditary (β := Algebra I) (∅ : PSet)).ge

theorem hereditary_pair (x y : bSet (Algebra I)) {Γ : Algebra I}
    (hx : Γ ≤ hereditary x) (hy : Γ ≤ hereditary y) : Γ ≤ hereditary (pair x y) := by
  have h0 : Γ ≤ hereditary (∅ : bSet (Algebra I)) := le_top.trans hereditary_empty
  have hy0 := hereditary_insert1 y ∅ hy h0
  have hxy := hereditary_insert1 x (bSet.insert1 y ∅) hx hy0
  have hx0 := hereditary_insert1 x ∅ hx h0
  have hxy0 := hereditary_insert1 (bSet.insert1 x (bSet.insert1 y ∅)) ∅ hxy h0
  exact hereditary_insert1 (bSet.insert1 x ∅)
    (bSet.insert1 (bSet.insert1 x (bSet.insert1 y ∅)) ∅) hx0 hxy0

theorem hereditary_sequence_graph (e : ℕ → bSet (Algebra I)) {Γ : Algebra I}
    (he : ∀ n, Γ ≤ hereditary (e n)) :
    Γ ≤ hereditary (familyName (fun n => pair (of_nat n) (e n))) := by
  apply hereditary_family
  intro n
  exact hereditary_pair _ _ (le_top.trans_eq (check_hereditary (PSet.ofNat n)).symm) (he n)

/-- Every actual internally asserted function on a countable checked domain,
with hereditary values, belongs to the hereditary class. -/
theorem hereditary_countable_function (a : PSet) [Countable a.Type]
    (A f : bSet (Algebra I)) {Γ : Algebra I}
    (hf : Γ ≤ is_function (check a) A f)
    (hA : Γ ≤ HereditaryPredicates.allValue hereditary A) : Γ ≤ hereditary f := by
  let e := Enumeration.checkEnumeration a A f hf
  have he : ∀ i : a.Type, Γ ≤ hereditary (e i) := fun i =>
    HereditaryPredicates.allValue_member hA (Enumeration.checkEnumeration_mem a A f hf i)
  have hgraph : Γ ≤ hereditary (familyName (fun i : a.Type => pair (check (a.Func i)) (e i))) := by
    apply hereditary_family
    intro i
    have hc : Γ ≤ hereditary (check (a.Func i) : bSet (Algebra I)) :=
      le_top.trans (check_hereditary (β := Algebra I) (a.Func i)).ge
    exact hereditary_pair (I := I) (Γ := Γ) (check (a.Func i)) (e i) hc (he i)
  exact (le_inf (bv_symm (Enumeration.checkEnumeration_graph a A f hf)) hgraph).trans
    (hereditary_ext _ f)

theorem hereditary_omega_function (A f : bSet (Algebra I)) {Γ : Algebra I}
    (hf : Γ ≤ is_function omega A f)
    (hA : Γ ≤ HereditaryPredicates.allValue hereditary A) : Γ ≤ hereditary f := by
  have : Countable PSet.omega.Type := (inferInstance : Countable (ULift ℕ))
  exact hereditary_countable_function PSet.omega A f hf hA

theorem hereditary_omega_function_into_class (A f : bSet (Algebra I)) {Γ : Algebra I}
    (hf : Γ ≤ is_function omega A f) (hA : Γ ≤ hereditary A) : Γ ≤ hereditary f := by
  apply hereditary_omega_function A f hf
  apply le_iInf; intro z; rw [← _root_.deduction]
  exact (le_inf (inf_le_left.trans hA) inf_le_right).trans (hereditary_transitive A z)

end Scotts.Cohen
end Mod_Scotts_Cohen_HereditarySequences

section Mod_Scotts_Cohen_CollapsedPartialAutoActions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual relative automorphisms associated with collapsed partial-map labels.
The action glues ground completions over the label partition. On a native
label branch it agrees with that completion on the full product algebra and
on arbitrary-rank product names. Coherent labels agree on their shared factor;
no completion of an uncountable sequence of stages is claimed here. -/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedPartialAutoActions

open Scotts.Forcing ProductRelativeAutomorphisms CollapsedRequirementSchedule

variable {I : Type} [Uncountable I]

noncomputable abbrev RelativeGroup (I : Type) := fixer (CollapseCohen.collapseEmbedding I)

noncomputable def label (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0}) (p : CoordinatePartialAuto I) : 𝔹_collapse.{0} :=
  x =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) p)

theorem labels_disjoint (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0}) :
    Pairwise (fun p q : CoordinatePartialAuto I => Disjoint (label hI x p) (label hI x q)) := by
  intro p q hpq
  apply disjoint_iff.mpr
  apply bot_unique
  have he : label hI x p ⊓ label hI x q ≤
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) p) =ᴮ
        check (code (coordinatePartialAuto_cardinal_le_continuum hI) q) :=
    bv_trans (bv_symm inf_le_left) inf_le_right
  exact he.trans_eq (check_code_distinct _ hpq)

theorem labels_cover (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI))) :
    (⨆ p, label hI x p) = ⊤ := by
  apply top_unique
  simpa only [label, catalogue, mem_unfold, check, bSet.bval, bSet.func,
    bSet.type, top_inf_eq] using hx

noncomputable def liftedCompletion (p : CoordinatePartialAuto I) : RelativeGroup I :=
  ⟨CollapseCohen.cohenAuto p.complete, CollapseCohen.cohenAuto_collapse p.complete⟩

noncomputable def action (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI))) : RelativeGroup I :=
  glue (CollapseCohen.collapseEmbedding I) (label hI x)
    (labels_disjoint hI x) (labels_cover hI x hx) liftedCompletion

theorem action_cut (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (p : CoordinatePartialAuto I) (b : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I (label hI x p) ⊓ (action hI x hx).val b =
      CollapseCohen.collapseEmbedding I (label hI x p) ⊓
        CollapseCohen.cohenAuto p.complete b :=
  glue_cut _ _ _ _ _ p b

theorem action_cut_below (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (p : CoordinatePartialAuto I) {a : 𝔹_collapse.{0}} (ha : a ≤ label hI x p)
    (b : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I a ⊓ (action hI x hx).val b =
      CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenAuto p.complete b := by
  have he := congrArg (fun c => CollapseCohen.collapseEmbedding I a ⊓ c) (action_cut hI x hx p b)
  have hle := OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) ha
  simpa only [← inf_assoc, inf_eq_left.mpr hle] using he

theorem action_cohen_cut (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (p : CoordinatePartialAuto I) {a : 𝔹_collapse.{0}} (ha : a ≤ label hI x p)
    (b : Algebra I) :
    CollapseCohen.collapseEmbedding I a ⊓ (action hI x hx).val (CollapseCohen.cohenEmbedding I b) =
      CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I (p.complete b) := by
  rw [action_cut_below hI x hx p ha, CollapseCohen.cohenAuto_cohen]

theorem action_factor_cut (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (p : CoordinatePartialAuto I) {a : 𝔹_collapse.{0}} (ha : a ≤ label hI x p)
    (b : coordinateFactor p.coordinates) :
    CollapseCohen.collapseEmbedding I a ⊓ (action hI x hx).val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val := by
  rw [action_cohen_cut hI x hx p ha, CoordinatePartialAuto.complete_apply]

/-- Branch agreement on arbitrary-rank names over the entire product algebra. -/
theorem action_name_below (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (p : CoordinatePartialAuto I) {a : 𝔹_collapse.{0}} (ha : a ≤ label hI x p)
    (z : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.collapseEmbedding I a ≤
      mapName (action hI x hx).val z =ᴮ mapName (CollapseCohen.cohenAuto p.complete) z :=
  mapName_eq_of_local_agreement _ _ _ (action_cut_below hI x hx p ha) z

/-- Completions of coherent partial labels need only agree on the earlier
factor. They are not asserted to be the same full automorphism. -/
theorem actions_coherent_below (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x y : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (hy : (⊤ : 𝔹_collapse.{0}) ≤
      y ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (p q : CoordinatePartialAuto I) {a : 𝔹_collapse.{0}}
    (hp : a ≤ label hI x p) (hq : a ≤ label hI y q) (hext : q.Extends p)
    (b : coordinateFactor p.coordinates) :
    CollapseCohen.collapseEmbedding I a ⊓ (action hI x hx).val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I a ⊓ (action hI y hy).val (CollapseCohen.cohenEmbedding I b.val) := by
  rw [action_cohen_cut hI x hx p hp, action_cohen_cut hI y hy q hq,
    CoordinatePartialAuto.complete_extends p q hext b]

/-- Coherence also holds on arbitrary-rank names over the earlier factor. -/
theorem actions_coherent_factor_names (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (x y : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤
      x ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (hy : (⊤ : 𝔹_collapse.{0}) ≤
      y ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
    (p q : CoordinatePartialAuto I) {a : 𝔹_collapse.{0}}
    (hp : a ≤ label hI x p) (hq : a ≤ label hI y q) (hext : q.Extends p)
    (z : bSet (Algebra p.coordinates)) :
    CollapseCohen.collapseEmbedding I a ≤
      mapName (action hI x hx).val
        (homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom p.coordinates)) z) =ᴮ
      mapName (action hI y hy).val
        (homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom p.coordinates)) z) := by
  rw [mapName_homName, mapName_homName]
  apply homName_eq_of_local_agreement
  intro b
  exact actions_coherent_below hI x y hx hy p q hp hq hext
    ⟨coordinateHom p.coordinates b, coordinateProjection_preimage_supported p.coordinates b.val⟩

section Rows

variable {R : Type}

abbrev stateBound (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I) :
    Cardinal.mk (CountableRowStates.State p₀) ≤ Cardinal.continuum :=
  CountableRowStates.cardinal_le_continuum p₀ hR
    (coordinatePartialAuto_cardinal_le_continuum hI)

noncomputable def rowName (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue (stateBound hI hR p₀)))
    (r : R) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map (stateBound hI hR p₀)
    (coordinatePartialAuto_cardinal_le_continuum hI)
    (fun p : CountableRowStates.State p₀ => p.val r) x hx

theorem rowName_mem (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue (stateBound hI hR p₀)))
    (r : R) : (⊤ : 𝔹_collapse.{0}) ≤ rowName hI hR p₀ x hx r ∈ᴮ
      check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

theorem rowName_computes (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue (stateBound hI hR p₀)))
    (p : CountableRowStates.State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R) :
    a ≤ label hI (rowName hI hR p₀ x hx r) (p.val r) :=
  CollapseCatalogueMaps.map_computes _ _ _ _ _ p hp

noncomputable def rowAction (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue (stateBound hI hR p₀)))
    (r : R) : RelativeGroup I :=
  action hI (rowName hI hR p₀ x hx r) (rowName_mem hI hR p₀ x hx r)

theorem rowAction_factor_cut (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
    (x : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue (stateBound hI hR p₀)))
    (p : CountableRowStates.State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p)) (r : R)
    (b : coordinateFactor (p.val r).coordinates) :
    CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I ((p.val r).iso b).val :=
  action_factor_cut hI _ _ (p.val r) (rowName_computes hI hR p₀ x hx p hp r) b

theorem rowActions_coherent_below (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
    (x y : bSet 𝔹_collapse.{0})
    (hx : (⊤ : 𝔹_collapse.{0}) ≤ x ∈ᴮ check (catalogue (stateBound hI hR p₀)))
    (hy : (⊤ : 𝔹_collapse.{0}) ≤ y ∈ᴮ check (catalogue (stateBound hI hR p₀)))
    (p q : CountableRowStates.State p₀) {a : 𝔹_collapse.{0}}
    (hp : a ≤ x =ᴮ check (code (stateBound hI hR p₀) p))
    (hq : a ≤ y =ᴮ check (code (stateBound hI hR p₀) q))
    (hext : CountableRowStates.Extends q p) (r : R)
    (b : coordinateFactor (p.val r).coordinates) :
    CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ x hx r).val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ y hy r).val (CollapseCohen.cohenEmbedding I b.val) :=
  actions_coherent_below hI _ _ _ _ (p.val r) (q.val r)
    (rowName_computes hI hR p₀ x hx p hp r)
    (rowName_computes hI hR p₀ y hy q hq r) (hext r) b

end Rows

end Scotts.Cohen.CollapsedPartialAutoActions
end Mod_Scotts_Cohen_CollapsedPartialAutoActions

section Mod_Scotts_Cohen_SparseGenericConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Tagged native steps for the collapse-valued generic construction

Requirements and countably supported partial families share one ground
alphabet. The total step always returns a state tag. Along a native schedule
of requirement tags, well-founded induction proves that the fallback branch
is never used: each state extends the base and every predecessor, and resolves
the current requirement. This is a native operation for the collapse recursion;
it does not assert a native decoding of an uncountable Boolean schedule.
-/

namespace Scotts.Cohen.SparseGenericConstruction

open CountableRowStates

variable {I R L ι : Type}

abbrev Alphabet (p₀ : R → CoordinatePartialAuto I) :=
  GenericRequirement I R L ⊕ State p₀

/-- Requirement tags have no partial-state content and extract to the base. -/
def stateOf (p₀ : R → CoordinatePartialAuto I) : Alphabet (L := L) p₀ → State p₀ :=
  Sum.elim (fun _ => base p₀) id

@[simp] theorem stateOf_inl (p₀ : R → CoordinatePartialAuto I)
    (d : GenericRequirement I R L) : stateOf p₀ (Sum.inl d) = base p₀ := rfl

@[simp] theorem stateOf_inr (p₀ : R → CoordinatePartialAuto I) (p : State p₀) :
    stateOf (L := L) p₀ (Sum.inr p) = p := rfl

section Steps

variable [Uncountable I] [LinearOrder ι]
  [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : R → CoordinatePartialAuto I) (q : R → L → Algebra I ≃o Algebra I)

/-- The exact hypotheses needed to form a supported predecessor union. -/
def InitialGood (i : ι) (prev : Set.Iio i → Alphabet (L := L) p₀) : Prop :=
  (∀ j, Extends (stateOf p₀ (prev j)) (base p₀)) ∧
    ∀ j k, j ≤ k → Extends (stateOf p₀ (prev k)) (stateOf p₀ (prev j))

/-- A total native operation on the tagged alphabet. It always returns a
state tag, and only the good requirement-input branch changes the base. -/
noncomputable def step (i : ι) (input : Alphabet (L := L) p₀)
    (prev : Set.Iio i → Alphabet (L := L) p₀) : Alphabet (L := L) p₀ := by
  classical
  exact Sum.inr (match input with
    | Sum.inl d => if hg : InitialGood p₀ i prev then
        let p := unionWithBase p₀ (fun j => stateOf p₀ (prev j)) hg.1
          (fun {j k} h => hg.2 j k h)
        (CountableRowStates.exists_resolving_extension d q p).choose
      else base p₀
    | Sum.inr _ => base p₀)

theorem step_eq_inr (i : ι) (input : Alphabet (L := L) p₀)
    (prev : Set.Iio i → Alphabet (L := L) p₀) :
    step p₀ q i input prev = Sum.inr (stateOf p₀ (step p₀ q i input prev)) := rfl

@[simp] theorem step_state_input (i : ι) (p : State p₀)
    (prev : Set.Iio i → Alphabet (L := L) p₀) :
    step p₀ q i (Sum.inr p) prev = Sum.inr (base p₀) := rfl

theorem step_spec (i : ι) (d : GenericRequirement I R L)
    (prev : Set.Iio i → Alphabet (L := L) p₀) (hg : InitialGood p₀ i prev) :
    let p := stateOf p₀ (step p₀ q i (Sum.inl d) prev)
    Extends p (base p₀) ∧ d.Resolved q p.val ∧
      ∀ j, Extends p (stateOf p₀ (prev j)) := by
  classical
  let p := unionWithBase p₀ (fun j => stateOf p₀ (prev j)) hg.1
    (fun {j k} h => hg.2 j k h)
  have hs := (CountableRowStates.exists_resolving_extension d q p).choose_spec
  dsimp only [step, stateOf, Sum.elim]
  rw [dif_pos hg]
  refine ⟨hs.1.trans (unionWithBase_extends_base _ _ _ _), hs.2, ?_⟩
  intro j
  exact hs.1.trans (unionWithBase_extends _ _ _ _ j)

end Steps

section Recursion

variable [Uncountable I] [LinearOrder ι] [WellFoundedLT ι]
  [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : R → CoordinatePartialAuto I) (q : R → L → Algebra I ≃o Algebra I)
variable (tasks : ι → GenericRequirement I R L)

/-- Extract the actual state from the common native comparison recursion. -/
noncomputable def nativeState (i : ι) : State p₀ :=
  stateOf p₀ (Scotts.Forcing.CollapseCountableRecursion.nativeStage
    (step p₀ q) (fun j => Sum.inl (tasks j)) i)

theorem nativeStage_eq_inr (i : ι) :
    Scotts.Forcing.CollapseCountableRecursion.nativeStage
      (step p₀ q) (fun j => Sum.inl (tasks j)) i =
        Sum.inr (nativeState p₀ q tasks i) := by
  unfold nativeState
  rw [Scotts.Forcing.CollapseCountableRecursion.nativeStage_eq]
  exact step_eq_inr p₀ q i _ _

theorem nativeState_eq (i : ι) : nativeState p₀ q tasks i =
    stateOf p₀ (step p₀ q i (Sum.inl (tasks i))
      (fun j => Scotts.Forcing.CollapseCountableRecursion.nativeStage
        (step p₀ q) (fun k => Sum.inl (tasks k)) j.val)) := by
  unfold nativeState
  rw [Scotts.Forcing.CollapseCountableRecursion.nativeStage_eq]

/-- The good-step condition holds at every actual native stage, including the
first stage, whose predecessor type may be empty. -/
theorem nativeState_properties (i : ι) :
    Extends (nativeState p₀ q tasks i) (base p₀) ∧
      (tasks i).Resolved q (nativeState p₀ q tasks i).val ∧
        ∀ j, j < i → Extends (nativeState p₀ q tasks i) (nativeState p₀ q tasks j) := by
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    have hg : InitialGood p₀ i
        (fun j => Scotts.Forcing.CollapseCountableRecursion.nativeStage
          (step p₀ q) (fun k => Sum.inl (tasks k)) j.val) := by
      refine ⟨fun j => (ih j.val j.property).1, ?_⟩
      intro j k hjk
      rcases lt_or_eq_of_le hjk with hjk | hjk
      · exact (ih k.val k.property).2.2 j.val hjk
      · subst k
        exact extends_refl _
    have hs := step_spec p₀ q i (tasks i) _ hg
    rw [nativeState_eq p₀ q tasks i]
    exact ⟨hs.1, hs.2.1, fun j hj => hs.2.2 ⟨j, hj⟩⟩

theorem nativeState_monotone {i j : ι} (hij : i ≤ j) :
    Extends (nativeState p₀ q tasks j) (nativeState p₀ q tasks i) := by
  rcases lt_or_eq_of_le hij with hij | hij
  · exact (nativeState_properties p₀ q tasks j).2.2 i hij
  · subst j
    exact extends_refl _

end Recursion

end Scotts.Cohen.SparseGenericConstruction
end Mod_Scotts_Cohen_SparseGenericConstruction

section Mod_Scotts_Forcing_CollapseKernelRecursion
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable-predecessor recursion with name-valued steps

The native data read at a stage select a total catalogue name. That name can
still depend on the collapse, so this recursion accommodates relative local
constructions whose witnesses vary with the left condition. Only the stage's
input and predecessor values are grounded; the output need not be ground.
-/

open bSet Lattice collapse_algebra
open scoped Flypitch

namespace Scotts.Forcing.CollapseKernelRecursion

open Scotts.Cohen.CollapsedRequirementSchedule
open CollapseCountableRecursion (TotalName)

universe v
variable {α : Type} {ι : Type v}

section Steps

variable [LinearOrder ι] [∀ i : ι, Countable (Set.Iio i)]
variable (hα : Cardinal.mk α ≤ Cardinal.continuum)
variable (u : ι → bSet 𝔹_collapse.{0})
  (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
variable (F : ∀ i : ι, α → (Set.Iio i → α) → TotalName hα)

noncomputable def step (i : ι) (prev : ∀ j, j < i → TotalName hα) : TotalName hα := by
  let e : Option (Set.Iio i) → bSet 𝔹_collapse.{0} :=
    fun o => o.elim (u i) (fun j => (prev j.val j.property).val)
  have he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα) := by
    intro j
    cases j with
    | none => exact hu i
    | some j => exact (prev j.val j.property).property
  let op : (Option (Set.Iio i) → α) → bSet 𝔹_collapse.{0} :=
    fun a => (F i (a none) (fun j => a (some j))).val
  exact ⟨CollapseCountableKernels.resultName hα op e he,
    CollapseCountableKernels.resultName_mem hα hα op (fun a =>
      (F i (a none) (fun j => a (some j))).property) e he⟩

theorem step_computes (i : ι) (prev : ∀ j, j < i → TotalName hα)
    (a : α) (b : Set.Iio i → α) {Γ : 𝔹_collapse.{0}}
    (ha : Γ ≤ u i =ᴮ check (code hα a))
    (hb : ∀ j : Set.Iio i, Γ ≤ (prev j.val j.property).val =ᴮ check (code hα (b j))) :
    Γ ≤ (step hα u hu F i prev).val =ᴮ (F i a b).val := by
  let e : Option (Set.Iio i) → bSet 𝔹_collapse.{0} :=
    fun o => o.elim (u i) (fun j => (prev j.val j.property).val)
  have he : ∀ j, (⊤ : 𝔹_collapse.{0}) ≤ e j ∈ᴮ check (catalogue hα) := by
    intro j
    cases j with
    | none => exact hu i
    | some j => exact (prev j.val j.property).property
  let op : (Option (Set.Iio i) → α) → bSet 𝔹_collapse.{0} :=
    fun c => (F i (c none) (fun j => c (some j))).val
  exact CollapseCountableKernels.resultName_computes hα op e he
    (fun o => o.elim a b) (by
      intro j
      cases j with
      | none => exact ha
      | some j => exact hb j)

end Steps

section Recursion

variable [LinearOrder ι] [WellFoundedLT ι] [∀ i : ι, Countable (Set.Iio i)]
variable (hα : Cardinal.mk α ≤ Cardinal.continuum)
variable (u : ι → bSet 𝔹_collapse.{0})
  (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hα))
variable (F : ∀ i : ι, α → (Set.Iio i → α) → TotalName hα)

noncomputable def stage : ι → TotalName hα := wellFounded_lt.fix (step hα u hu F)

theorem stage_eq (i : ι) : stage hα u hu F i =
    step hα u hu F i (fun j _ => stage hα u hu F j) :=
  WellFounded.fix_eq _ _ _

theorem stage_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    (stage hα u hu F i).val ∈ᴮ check (catalogue hα) :=
  (stage hα u hu F i).property

theorem stage_computes (i : ι) (a : α) (b : Set.Iio i → α) {Γ : 𝔹_collapse.{0}}
    (ha : Γ ≤ u i =ᴮ check (code hα a))
    (hb : ∀ j : Set.Iio i, Γ ≤ (stage hα u hu F j.val).val =ᴮ check (code hα (b j))) :
    Γ ≤ (stage hα u hu F i).val =ᴮ (F i a b).val := by
  rw [stage_eq]
  exact step_computes hα u hu F i _ a b ha hb

/-- The actual stage agrees with one kernel value on a stronger positive
condition after reading only its current input and predecessor outputs. -/
theorem exists_local_computation (i : ι) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ) :
    ∃ (a : α) (b : Set.Iio i → α) (Δ : 𝔹_collapse.{0}),
      ⊥ < Δ ∧ Δ ≤ Γ ∧
      (Δ ≤ u i =ᴮ check (code hα a)) ∧
      (∀ j : Set.Iio i, Δ ≤ (stage hα u hu F j.val).val =ᴮ check (code hα (b j))) ∧
      Δ ≤ (stage hα u hu F i).val =ᴮ (F i a b).val := by
  let e : Option (Set.Iio i) → bSet 𝔹_collapse.{0} :=
    fun o => o.elim (u i) (fun j => (stage hα u hu F j.val).val)
  have he : ∀ j, Γ ≤ e j ∈ᴮ check (catalogue hα) := by
    intro j
    cases j with
    | none => exact le_top.trans (hu i)
    | some j => exact le_top.trans (stage_mem hα u hu F j.val)
  obtain ⟨c, Δ, hΔ, hΔΓ, hc⟩ :=
    Scotts.Cohen.CollapsedRequirementPrefixes.exists_local_decode_countable hα e hΓ he
  exact ⟨c none, (fun j => c (some j)), Δ, hΔ, hΔΓ, hc none,
    (fun j => hc (some j)), stage_computes hα u hu F i _ _ (hc none)
      (fun j => hc (some j))⟩

end Recursion

end Scotts.Forcing.CollapseKernelRecursion
end Mod_Scotts_Forcing_CollapseKernelRecursion

section Mod_Scotts_Forcing_ArithmeticFormulaConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Concrete arithmetic truth certificates satisfy the actual Boolean recursion.
Together with soundness, this proves the literal satisfaction formula correct. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticFormulaConstruction

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open ArithmeticTermConstruction ArithmeticSatisfaction ArithmeticFormulaValues ArithmeticFormulaCertificates
open ArithmeticFormulaSoundness AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck SatisfactionClauses
open TreeCertificateTruth FullTreeCertificateTruth Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

set_option maxHeartbeats 2000000 in
theorem clauses_ext_graph (D E F S N : bSet β) : B_ext (fun g => formulaClauses D E F S N g) := by
  simp only [formulaClauses, equalClause, value, holdsValue, successorValue, appendValue, _root_.biimp]
  repeat' first
  | exact B_ext_const
  | exact B_ext_mem_left
  | exact B_ext_mem_right
  | exact B_ext_bv_eq_left
  | exact B_ext_bv_eq_right
  | apply B_ext_inf
  | apply B_ext_imp
  | apply B_ext_sup
  | apply B_ext_neg
  | apply B_ext_iInf
  | apply B_ext_iSup
  | apply B_ext_pair_left
  | apply B_ext_pair_right
  | intro i
  all_goals first
    | exact subst_congr_mem_left'
        (pair_congr bv_refl (pair_congr bv_refl (pair_congr inf_le_left bv_refl))) inf_le_right
    | exact subst_congr_mem_left' (pair_congr bv_refl (pair_congr bv_refl inf_le_left)) inf_le_right

set_option maxHeartbeats 2000000 in
theorem clauses_ext_length (D E F S g : bSet β) : B_ext (fun N => formulaClauses D E F S N g) := by
  simp only [formulaClauses, equalClause, value, holdsValue, successorValue, appendValue, _root_.biimp]
  repeat' first
  | exact B_ext_const
  | exact B_ext_mem_left
  | exact B_ext_mem_right
  | exact B_ext_bv_eq_left
  | exact B_ext_bv_eq_right
  | apply B_ext_inf
  | apply B_ext_imp
  | apply B_ext_sup
  | apply B_ext_neg
  | apply B_ext_iInf
  | apply B_ext_iSup
  | apply B_ext_pair_left
  | apply B_ext_pair_right
  | intro i
  all_goals
    exact subst_congr_mem_left' (pair_congr bv_refl (pair_congr inf_le_left bv_refl)) inf_le_right

theorem equalClause_ext_left (D E s N g : bSet β) : B_ext (fun t => equalClause D E t s N g) := by
  unfold equalClause value
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left B_ext_const))

theorem equalClause_ext_right (D E t N g : bSet β) : B_ext (fun s => equalClause D E t s N g) := by
  unfold equalClause value
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const (B_ext_inf B_ext_const B_ext_pair_mem_left))

theorem equal_candidate (c : Scotts.Arithmetic.SetCodes.Code.{0}) (t s : TermTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ⊓ equalClause (name c.domain) (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
      (termName t) (termName s) (check (domainP n)) (tupleGraph v) = Γ ⊓ formulaTruth c (.equal t s) v := by
  apply bounded_exists_restricted; intro z
  exact restricted_and
    (candidate_value c t v z (fun i => inf_le_left.trans (hv i)) inf_le_right)
    (candidate_value c s v z (fun i => inf_le_left.trans (hv i)) inf_le_right)

private theorem equal_clause (c : Scotts.Arithmetic.SetCodes.Code.{0})
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ≤ ⨅ t : bSet β, ⨅ s : bSet β,
      imp (binaryB 6 t s ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
        (_root_.biimp (holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
          (check (domainP n)) (binaryB 6 t s) (tupleGraph v))
          (equalClause (name c.domain) (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
            t s (check (domainP n)) (tupleGraph v))) := by
  apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, q, Θ, hΘ, hΘΔ, hp, hq⟩ := ArithmeticFormulaCertificates.exists_local_equal t s hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have he := holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (n := check (domainP n)) (g := tupleGraph v)
    (p := binaryB 6 t s) (q := formulaName (.equal p q)) bv_refl
    (pair_congr bv_refl (pair_congr hp hq)) bv_refl
  have he' := he.trans (candidate_holds c (.equal p q) v hvΘ)
  have hb := (restricted_extensional (equalClause_ext_left (name c.domain)
    (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) s (check (domainP n)) (tupleGraph v)) hp).trans
    (restricted_extensional (equalClause_ext_right (name c.domain)
      (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) (termName p) (check (domainP n)) (tupleGraph v)) hq)
  exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans ((hb.trans (equal_candidate c p q v hvΘ)).symm))⟩

private theorem imp_clause (c : Scotts.Arithmetic.SetCodes.Code.{0})
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ≤ ⨅ t : bSet β, ⨅ s : bSet β,
      imp (binaryB 7 t s ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
        (_root_.biimp (holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
          (check (domainP n)) (binaryB 7 t s) (tupleGraph v))
          (imp (holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c)) (check (domainP n)) t (tupleGraph v))
            (holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c)) (check (domainP n)) s (tupleGraph v)))) := by
  apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, q, Θ, hΘ, hΘΔ, hp, hq⟩ := ArithmeticFormulaCertificates.exists_local_imp t s hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have he := holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (n := check (domainP n)) (g := tupleGraph v)
    (p := binaryB 7 t s) (q := formulaName (.imp p q)) bv_refl
    (pair_congr bv_refl (pair_congr hp hq)) bv_refl
  have he' := he.trans (candidate_holds c (.imp p q) v hvΘ)
  have ht := (holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (n := check (domainP n)) (g := tupleGraph v) bv_refl hp bv_refl).trans (candidate_holds c p v hvΘ)
  have hs := (holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (n := check (domainP n)) (g := tupleGraph v) bv_refl hq bv_refl).trans (candidate_holds c q v hvΘ)
  exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans (restricted_imp ht hs).symm)⟩

private theorem all_clause (c : Scotts.Arithmetic.SetCodes.Code.{0})
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ≤ ⨅ t : bSet β, imp (allCode t ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
      (_root_.biimp (holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
        (check (domainP n)) (allCode t) (tupleGraph v))
        (⨅ x : bSet β, imp (x ∈ᴮ name c.domain) (⨆ m : bSet β, ⨆ w : bSet β,
          successorValue (check (domainP n)) m ⊓ (appendValue (check (domainP n)) (tupleGraph v) x w ⊓
            holdsValue (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c)) m t w)))) := by
  apply le_iInf; intro t; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, Θ, hΘ, hΘΔ, hp⟩ := ArithmeticFormulaCertificates.exists_local_all t hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have he := holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (n := check (domainP n)) (g := tupleGraph v) (p := allCode t) (q := formulaName (.all p))
    bv_refl (pair_congr bv_refl hp) bv_refl
  have he' := he.trans (candidate_holds c (.all p) v hvΘ)
  refine ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans ?_)⟩
  symm
  simp_rw [successor_append_holds]
  apply bounded_forall_restricted; intro x
  have hvx : ∀ i, Θ ⊓ (x ∈ᴮ name c.domain) ≤ (Fin.snoc v x : Fin (n + 1) → bSet β) i ∈ᴮ name c.domain := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (show Θ ⊓ (x ∈ᴮ name c.domain) ≤ x ∈ᴮ name c.domain from inf_le_right)
    · simpa only [Fin.snoc_castSucc] using inf_le_left.trans (hvΘ j)
  exact (holds_restricted_congr (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
    (le_top.trans (successor_domainP n)) (inf_le_left.trans hp) (le_top.trans (append_tupleGraph v x))).trans
      (candidate_holds c p (Fin.snoc v x) hvx)

theorem canonical_clauses (c : Scotts.Arithmetic.SetCodes.Code.{0})
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ≤ formulaClauses (name c.domain) (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
      (name Scotts.Arithmetic.Satisfaction.allFormulaCodes) (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
      (check (domainP n)) (tupleGraph v) := by
  apply le_inf
  · apply le_sup_of_le_right
    apply le_compl_iff_disjoint_left.mpr
    apply disjoint_iff_inf_le.mpr
    have he := candidate_holds c .falsum v hv
    simpa only [formulaTruth, formulaName, inf_bot_eq, inf_comm] using he.le
  · exact le_inf (equal_clause c v hv) (le_inf (imp_clause c v hv) (all_clause c v hv))

/-- Both certificate names are explicitly given checked ground sets; the recursion
is verified over every internally finite assignment graph. -/
theorem certificate_recursion (c : Scotts.Arithmetic.SetCodes.Code.{0}) :
    (⊤ : β) ≤ formulaRecursion (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul)
      (name Scotts.Arithmetic.TermEvaluation.allTermCodes) (name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
      (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c)) (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c)) := by
  apply le_inf (ArithmeticTermConstruction.certificate_recursion c)
  apply le_inf catalogue_formulaClosed
  apply le_iInf; intro N; rw [← deduction]
  apply le_iInf; intro g; rw [← deduction]
  apply le_of_locally_le; intro Γ hΓ hle
  obtain ⟨k, Δ, hΔ, hΔΓ, hk⟩ := eq_check_of_mem_check hΓ
    (hle.trans (inf_le_left.trans inf_le_right))
  let n : ℕ := k.down
  have hN : Δ ≤ N =ᴮ check (domainP n) := bv_trans hk (le_top.trans (bv_symm (domainP_check_ofNat n)))
  have hf : Δ ≤ is_function (check (domainP n)) (name c.domain) g :=
    (le_inf hN ((hΔΓ.trans (hle.trans inf_le_right)).trans
      (assignmentValue_le_is_function N (name c.domain) g))).trans (B_ext_is_function_left _ _)
  let v := tupleValues n (name c.domain) g hf
  have hg : Δ ≤ g =ᴮ tupleGraph v := tupleValues_graph n (name c.domain) g hf
  have hc := canonical_clauses c v (tupleValues_mem n (name c.domain) g hf)
  have hc' := bv_rw' hg (h_congr := clauses_ext_graph _ _ _ _ _) (H_new := hc)
  exact ⟨Δ, hΔ, hΔΓ, bv_rw' hN (h_congr := clauses_ext_length _ _ _ _ _) (H_new := hc')⟩

theorem satisfaction_sound (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ⊓ satisfaction (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul)
      (formulaName p) (check (domainP n)) (tupleGraph v) ≤ formulaTruth c p v := by
  rw [satisfaction, inf_iSup_eq]
  apply iSup_le; intro T; rw [inf_iSup_eq]
  apply iSup_le; intro F; rw [inf_iSup_eq]
  apply iSup_le; intro E; rw [inf_iSup_eq]
  apply iSup_le; intro S
  have he := recursion_formulaTruth c p T F E S v
    (Γ ⊓ (formulaRecursion (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul) T F E S ⊓
      ((formulaName p ∈ᴮ F) ⊓ holdsValue S (check (domainP n)) (formulaName p) (tupleGraph v))))
    (inf_le_right.trans inf_le_left) (fun i => inf_le_left.trans (hv i))
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
  exact ((le_inf le_rfl (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq he).trans inf_le_right

theorem satisfaction_complete (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ⊓ formulaTruth c p v ≤ satisfaction (name c.domain) (name c.zero) (name c.one)
      (name c.add) (name c.mul) (formulaName p) (check (domainP n)) (tupleGraph v) := by
  apply le_iSup_of_le (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
  apply le_iSup_of_le (name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
  apply le_iSup_of_le (name (Scotts.Arithmetic.TermEvaluation.evaluationSet c))
  apply le_iSup_of_le (name (Scotts.Arithmetic.Satisfaction.satisfactionSet c))
  apply le_inf (le_top.trans (certificate_recursion c))
  apply le_inf (le_top.trans (formulaName_mem_catalogue p))
  exact (candidate_holds c p v hv).ge.trans inf_le_right

theorem satisfaction_eq_formulaTruth (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ⊓ satisfaction (name c.domain) (name c.zero) (name c.one) (name c.add) (name c.mul)
      (formulaName p) (check (domainP n)) (tupleGraph v) = Γ ⊓ formulaTruth c p v :=
  le_antisymm (le_inf inf_le_left (satisfaction_sound c p v hv))
    (le_inf inf_le_left (satisfaction_complete c p v hv))

theorem satisfaction_ext_code (D z₀ z₁ plus times N g : bSet β) :
    B_ext (fun p => satisfaction D z₀ z₁ plus times p N g) := by
  unfold satisfaction holdsValue
  exact B_ext_iSup (h := fun T => B_ext_iSup (h := fun F => B_ext_iSup (h := fun E =>
    B_ext_iSup (h := fun S => B_ext_inf B_ext_const
      (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)))))

/-- The original literal set-theoretic satisfaction formula computes the full
Boolean arithmetic semantics, including quantifiers over mixed names. -/
theorem satisfactionFormula_eq_formulaTruth (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (name p.code)
        (.cons (name c.mul) (.cons (name c.add) (.cons (name c.one) (.cons (name c.zero)
          (.cons (name c.domain) .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
      Γ ⊓ formulaTruth c p v := by
  rw [ArithmeticFormulaValues.satisfactionFormula_realize]
  exact (restricted_extensional (satisfaction_ext_code _ _ _ _ _ _ _)
    (le_top.trans (bv_symm (formulaName_code p)))).trans (satisfaction_eq_formulaTruth c p v hv)

/-- On a checked ground arithmetic structure and assignment, the actual literal
satisfaction formula has exactly the classical arithmetic truth value. -/
theorem satisfactionFormula_ground (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → c.domain) :
    Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph (fun i => name (v i).val)) (.cons (check (domainP n)) (.cons (name p.code)
        (.cons (name c.mul) (.cons (name c.add) (.cons (name c.one) (.cons (name c.zero)
          (.cons (name c.domain) .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
      truth (p.Realize c v) := by
  have h := satisfactionFormula_eq_formulaTruth (β := β) c p (fun i => name (v i).val)
    (Γ := ⊤) (fun i => name_mem_of_mem (v i).property)
  simpa only [top_inf_eq, formulaTruth_check] using h

attribute [local instance] Scotts.Arithmetic.SetCodes.Code.decodedStructure

/-- The code translation is verified against Mathlib's genuine arithmetic
formulas, so the result is not restricted to an unconnected auxiliary syntax. -/
theorem satisfactionFormula_native (c : Scotts.Arithmetic.SetCodes.Code.{0}) {n : ℕ}
    (φ : Scotts.Arithmetic.language.Formula (Fin n)) (v : Fin n → c.domain) :
    Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph (fun i => name (v i).val)) (.cons (check (domainP n))
        (.cons (name (ofFormula (FirstOrder.Language.BoundedFormula.relabel Sum.inr φ)).code)
          (.cons (name c.mul) (.cons (name c.add) (.cons (name c.one) (.cons (name c.zero)
            (.cons (name c.domain) .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
      truth (φ.Realize v) :=
  (satisfactionFormula_ground c _ v).trans (truth_iff (formula_tree_realize_iff φ v))

/-- Every internally given finite tuple has a common positive refinement on
which the literal satisfaction predicate is evaluated at an actual ground tuple. -/
theorem exists_local_satisfactionFormula (c : Scotts.Arithmetic.SetCodes.Code.{0}) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hΓ : ⊥ < Γ)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ name c.domain) :
    ∃ (w : Fin n → c.domain) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧
      (∀ i, Δ ≤ v i =ᴮ name (w i).val) ∧
      Δ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
        (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (name p.code)
          (.cons (name c.mul) (.cons (name c.add) (.cons (name c.one) (.cons (name c.zero)
            (.cons (name c.domain) .nil))))))))
        (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
        Δ ⊓ truth (p.Realize c w) := by
  obtain ⟨w, Δ, hΔ, hΔΓ, hw, he⟩ := exists_local_formulaTruth c p v hΓ hv
  exact ⟨w, Δ, hΔ, hΔΓ, hw,
    (satisfactionFormula_eq_formulaTruth c p v (fun i => hΔΓ.trans (hv i))).trans he⟩

end Scotts.Forcing.ArithmeticFormulaConstruction
end Mod_Scotts_Forcing_ArithmeticFormulaConstruction

section Mod_Scotts_Forcing_BooleanArithmeticCongruence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Equality substitution for arbitrary Boolean arithmetic assignments. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticCongruence

open BooleanArithmeticTruth ArithmeticTermSoundness ArithmeticFormulaSoundness
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem term_congr_le (C : Code β) (t : TermTree) {n : ℕ} (v w : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i =ᴮ w i) (z : bSet β) : Γ ⊓ termValue C t v z ≤ termValue C t w z := by
  induction t generalizing z with
  | var i =>
    simp only [termValue]
    split
    · exact bv_trans inf_le_right (inf_le_left.trans (hv _))
    · exact inf_le_right
  | zero => exact inf_le_right
  | one => exact inf_le_right
  | add t s iht ihs =>
    rw [termValue, inf_iSup_eq]
    apply iSup_le; intro a
    rw [← inf_assoc, inf_iSup_eq]
    apply iSup_le; intro b
    apply le_iSup_of_le a; apply le_inf (inf_le_left.trans inf_le_right)
    apply le_iSup_of_le b; apply le_inf (inf_le_right.trans inf_le_left)
    apply le_inf
    · exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (iht a)
    · exact le_inf
        ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))).trans (ihs b))
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))
  | mul t s iht ihs =>
    rw [termValue, inf_iSup_eq]
    apply iSup_le; intro a
    rw [← inf_assoc, inf_iSup_eq]
    apply iSup_le; intro b
    apply le_iSup_of_le a; apply le_inf (inf_le_left.trans inf_le_right)
    apply le_iSup_of_le b; apply le_inf (inf_le_right.trans inf_le_left)
    apply le_inf
    · exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_left))).trans (iht a)
    · exact le_inf
        ((le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left)))).trans (ihs b))
        (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right)))

theorem term_congr (C : Code β) (t : TermTree) {n : ℕ} (v w : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i =ᴮ w i) (z : bSet β) :
    Γ ⊓ termValue C t v z = Γ ⊓ termValue C t w z :=
  le_antisymm (le_inf inf_le_left (term_congr_le C t v w hv z))
    (le_inf inf_le_left (term_congr_le C t w v (fun i => bv_symm (hv i)) z))

theorem formula_congr (C : Code β) (p : FormulaTree) : ∀ {n : ℕ} (v w : Fin n → bSet β) {Γ : β},
    (∀ i, Γ ≤ v i =ᴮ w i) → Γ ⊓ formulaTruth C p v = Γ ⊓ formulaTruth C p w := by
  induction p with
  | falsum => intros; rfl
  | equal t s =>
    intro n v w Γ hv
    apply bounded_exists_restricted; intro z
    exact restricted_and (term_congr C t v w (fun i => inf_le_left.trans (hv i)) z)
      (term_congr C s v w (fun i => inf_le_left.trans (hv i)) z)
  | imp p q ihp ihq =>
    intro n v w Γ hv
    exact restricted_imp (ihp v w hv) (ihq v w hv)
  | all p ih =>
    intro n v w Γ hv
    apply bounded_forall_restricted; intro x
    apply ih
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (show Γ ⊓ (x ∈ᴮ C.domain) ≤ x =ᴮ x from bv_refl)
    · simpa only [Fin.snoc_castSucc] using inf_le_left.trans (hv j)

theorem formula_last_ext (C : Code β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    B_ext (fun x => formulaTruth C p (Fin.snoc v x)) := by
  intro x y
  have he := formula_congr C p (Fin.snoc v x) (Fin.snoc v y) (Γ := x =ᴮ y) (by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp only [Fin.snoc_last]; exact le_rfl
    · simp only [Fin.snoc_castSucc]; exact bv_refl)
  exact he.le.trans inf_le_right

end Scotts.Forcing.BooleanArithmeticCongruence
end Mod_Scotts_Forcing_BooleanArithmeticCongruence

section Mod_Scotts_Forcing_BooleanArithmeticFormulaSoundness
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Structural soundness of actual arithmetic satisfaction certificates over
arbitrary Boolean arithmetic codes, including all quantifiers. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticFormulaSoundness

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open ArithmeticTermConstruction ArithmeticFormulaValues ArithmeticFormulaCertificates ArithmeticFormulaSoundness
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck SatisfactionClauses
open TreeCertificateTruth FullTreeCertificateTruth Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
theorem recursion_formulaTruth (C : BooleanArithmeticTruth.Code β) (p : FormulaTree)
    (T F E S : bSet β) : ∀ {n : ℕ} (v : Fin n → bSet β) (Γ : β),
      Γ ≤ formulaRecursion C.domain C.zero C.one C.add C.mul T F E S →
      (∀ i, Γ ≤ v i ∈ᴮ C.domain) → Γ ≤ formulaName p ∈ᴮ F →
      Γ ⊓ holdsValue S (check (domainP n)) (formulaName p) (tupleGraph v) = Γ ⊓ BooleanArithmeticTruth.formulaTruth C p v := by
  induction p with
  | falsum =>
    intro n v Γ hr hv hp
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have hn := (le_inf (hc.trans inf_le_left) hp).trans bv_imp_elim
    change _ = Γ ⊓ ⊥
    rw [inf_bot_eq]
    exact le_antisymm (bv_absurd _ inf_le_right (inf_le_left.trans hn)) bot_le
  | equal t s =>
    intro n v Γ hr hv hp
    have hs := (le_inf (hr.trans (inf_le_right.trans (inf_le_left.trans
      (inf_le_left.trans ((iInf_le _ (termName t)).trans (iInf_le _ (termName s))))))) hp).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_left.trans
      ((iInf_le _ (termName t)).trans (iInf_le _ (termName s)))))) hp).trans bv_imp_elim)
    apply he.trans
    apply bounded_exists_restricted; intro z
    apply restricted_and
    · exact BooleanArithmeticTermSoundness.recursion_termValue C t v T E _ (inf_le_left.trans (hr.trans inf_le_left))
        (fun i => inf_le_left.trans (hv i)) (inf_le_left.trans (hs.trans inf_le_left)) z inf_le_right
    · exact BooleanArithmeticTermSoundness.recursion_termValue C s v T E _ (inf_le_left.trans (hr.trans inf_le_left))
        (fun i => inf_le_left.trans (hv i)) (inf_le_left.trans (hs.trans inf_le_right)) z inf_le_right
  | imp p q ihp ihq =>
    intro n v Γ hr hv hp
    have hs := (le_inf (hr.trans (inf_le_right.trans (inf_le_left.trans (inf_le_right.trans
      (inf_le_left.trans ((iInf_le _ (formulaName p)).trans (iInf_le _ (formulaName q)))))))) hp).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_left.trans ((iInf_le _ (formulaName p)).trans (iInf_le _ (formulaName q))))))) hp).trans bv_imp_elim)
    exact he.trans (restricted_imp (ihp v Γ hr hv (hs.trans inf_le_left)) (ihq v Γ hr hv (hs.trans inf_le_right)))
  | all p ih =>
    intro n v Γ hr hv hp
    have hs := (le_inf (hr.trans (inf_le_right.trans (inf_le_left.trans
      (inf_le_right.trans (inf_le_right.trans (iInf_le _ (formulaName p))))))) hp).trans bv_imp_elim
    have hc := clauses_of_recursion hr (le_top.trans (domainP_mem_omega n)) (tupleGraph_assignment _ v hv)
    have he := restricted_of_biimp ((le_inf (hc.trans (inf_le_right.trans (inf_le_right.trans
      (inf_le_right.trans (iInf_le _ (formulaName p)))))) hp).trans bv_imp_elim)
    apply he.trans
    simp_rw [successor_append_holds]
    apply bounded_forall_restricted; intro x
    have hvx : ∀ i, Γ ⊓ (x ∈ᴮ C.domain) ≤ (Fin.snoc v x : Fin (n + 1) → bSet β) i ∈ᴮ C.domain := by
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using (show Γ ⊓ (x ∈ᴮ C.domain) ≤ x ∈ᴮ C.domain from inf_le_right)
      · simpa only [Fin.snoc_castSucc] using inf_le_left.trans (hv j)
    exact (holds_restricted_congr S (le_top.trans (successor_domainP n))
      (p := formulaName p) bv_refl (le_top.trans (append_tupleGraph v x))).trans
      (ih (Fin.snoc v x) _ (inf_le_left.trans hr) hvx (inf_le_left.trans hs))

end Scotts.Forcing.BooleanArithmeticFormulaSoundness
end Mod_Scotts_Forcing_BooleanArithmeticFormulaSoundness

section Mod_Scotts_Forcing_InternalUltrafilterLogic
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Boolean-connective laws for membership in the actual internal ultrafilter. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrafilterLogic

open InternalFreeFilters InternalUltrafilter ArithmeticFormulaSoundness
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem restricted_mem_congr {U A B : bSet β} {Γ : β} (he : Γ ≤ A =ᴮ B) :
    Γ ⊓ (A ∈ᴮ U) = Γ ⊓ (B ∈ᴮ U) := by
  apply le_antisymm
  · exact le_inf inf_le_left (subst_congr_mem_left' (inf_le_left.trans he) inf_le_right)
  · exact le_inf inf_le_left (subst_congr_mem_left' (bv_symm (inf_le_left.trans he)) inf_le_right)

theorem inter_complement_empty (A : bSet β) : (⊤ : β) ≤ A ∩ᴮ complement A =ᴮ ∅ := by
  apply subset_ext
  · rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
    obtain ⟨ha, hc⟩ := mem_binary_inter_iff.mp
      (show (⊤ : β) ⊓ (x ∈ᴮ A ∩ᴮ complement A) ≤ x ∈ᴮ A ∩ᴮ complement A from inf_le_right)
    rw [mem_complement] at hc
    exact (bv_absurd _ ha (hc.trans inf_le_right)).trans bot_le
  · exact empty_subset

theorem disjoint_members {U A B : bSet β} {Γ : β} (hU : Γ ≤ value U)
    (ha : Γ ≤ A ∈ᴮ U) (hb : Γ ≤ B ∈ᴮ U) (he : Γ ≤ A ∩ᴮ B =ᴮ ∅) : Γ ≤ ⊥ :=
  bv_absurd _ (subst_congr_mem_left' he (intersection_of_free (hU.trans inf_le_left) ha hb)) (empty_not_mem hU)

theorem intersection_value {U A B : bSet β} {Γ : β} (hU : Γ ≤ value U)
    (hA : Γ ≤ A ⊆ᴮ omega) (hB : Γ ≤ B ⊆ᴮ omega) :
    Γ ⊓ (A ∩ᴮ B ∈ᴮ U) = Γ ⊓ ((A ∈ᴮ U) ⊓ (B ∈ᴮ U)) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    exact le_inf
      (upward_of_free (inf_le_left.trans (hU.trans inf_le_left)) inf_le_right (inf_le_left.trans hA) binary_inter_subset_left)
      (upward_of_free (inf_le_left.trans (hU.trans inf_le_left)) inf_le_right (inf_le_left.trans hB) binary_inter_subset_right)
  · exact le_inf inf_le_left (intersection_of_free (inf_le_left.trans (hU.trans inf_le_left))
      (inf_le_right.trans inf_le_left) (inf_le_right.trans inf_le_right))

theorem complement_value {U A : bSet β} {Γ : β} (hU : Γ ≤ value U) (hA : Γ ≤ A ⊆ᴮ omega) :
    Γ ⊓ (complement A ∈ᴮ U) = Γ ⊓ (A ∈ᴮ U)ᶜ := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_compl_iff_disjoint_left.mpr
    apply disjoint_iff_inf_le.mpr
    exact disjoint_members (inf_le_right.trans (inf_le_left.trans hU)) inf_le_left
      (inf_le_right.trans inf_le_right) (le_top.trans (inter_complement_empty A))
  · have hd := decides_of_value hU hA
    apply le_inf inf_le_left
    apply (le_inf (inf_le_left.trans hd) inf_le_right).trans
    rw [inf_sup_right]
    exact sup_le ((bv_absurd _ inf_le_left inf_le_right).trans bot_le) inf_le_left

noncomputable def implicationSet (A B : bSet β) : bSet β := complement (A ∩ᴮ complement B)

theorem implication_value {U A B : bSet β} {Γ : β} (hU : Γ ≤ value U)
    (hA : Γ ≤ A ⊆ᴮ omega) (hB : Γ ≤ B ⊆ᴮ omega) :
    Γ ⊓ (implicationSet A B ∈ᴮ U) = Γ ⊓ imp (A ∈ᴮ U) (B ∈ᴮ U) := by
  have hi := intersection_value hU hA (le_top.trans (complement_subset B))
  have hc := complement_value hU hB
  have hi' : Γ ⊓ (A ∩ᴮ complement B ∈ᴮ U) = Γ ⊓ ((A ∈ᴮ U) ⊓ (B ∈ᴮ U)ᶜ) :=
    hi.trans (ArithmeticTermSoundness.restricted_and rfl hc)
  have hn := restricted_imp hi' (show Γ ⊓ (⊥ : β) = Γ ⊓ ⊥ from rfl)
  have houter := complement_value hU
    (subset_trans' binary_inter_subset_left hA : Γ ≤ A ∩ᴮ complement B ⊆ᴮ omega)
  change Γ ⊓ (complement (A ∩ᴮ complement B) ∈ᴮ U) = _
  apply houter.trans
  simpa only [imp, sup_bot_eq, compl_inf, compl_compl] using hn

noncomputable def truthSet (P : bSet β → β) : bSet β := comprehend P omega

theorem mem_truthSet (P : bSet β → β) (hP : B_ext P) (x : bSet β) :
    x ∈ᴮ truthSet P = (x ∈ᴮ omega) ⊓ P x :=
  BooleanRelations.mem_comprehend_eq P hP omega x

theorem truthSet_subset (P : bSet β → β) : (⊤ : β) ≤ truthSet P ⊆ᴮ omega :=
  @comprehend_subset β _ P omega ⊤

theorem truthSet_bottom : (⊤ : β) ≤ truthSet (fun _ : bSet β => (⊥ : β)) =ᴮ ∅ := by
  apply subset_ext
  · rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction, mem_truthSet _ B_ext_const]
    simp only [inf_bot_eq, bot_le]
  · exact empty_subset

theorem truthSet_implication (P Q : bSet β → β) (hP : B_ext P) (hQ : B_ext Q) :
    (⊤ : β) ≤ truthSet (fun x => imp (P x) (Q x)) =ᴮ implicationSet (truthSet P) (truthSet Q) := by
  have negCongr {a b c : β} (h : a ⊓ b = a ⊓ c) : a ⊓ bᶜ = a ⊓ cᶜ := by
    simpa only [imp, sup_bot_eq] using restricted_imp h (show a ⊓ (⊥ : β) = a ⊓ ⊥ from rfl)
  have halgebra (a p q : β) : a ⊓ imp p q = a ⊓ ((a ⊓ p) ⊓ (a ⊓ (a ⊓ q)ᶜ))ᶜ := by
    have hq := negCongr (show a ⊓ (a ⊓ q) = a ⊓ q by rw [← inf_assoc, inf_idem])
    have hq' : a ⊓ (a ⊓ (a ⊓ q)ᶜ) = a ⊓ qᶜ := by rw [← inf_assoc, inf_idem]; exact hq
    have hi := ArithmeticTermSoundness.restricted_and
      (show a ⊓ (a ⊓ p) = a ⊓ p by rw [← inf_assoc, inf_idem]) hq'
    simpa only [compl_inf, compl_compl, imp] using (negCongr hi).symm
  have hmem (x : bSet β) : x ∈ᴮ truthSet (fun y => imp (P y) (Q y)) =
      x ∈ᴮ implicationSet (truthSet P) (truthSet Q) := by
    have hinter : x ∈ᴮ truthSet P ∩ᴮ complement (truthSet Q) =
        (x ∈ᴮ truthSet P) ⊓ (x ∈ᴮ complement (truthSet Q)) :=
      le_antisymm (le_inf (mem_binary_inter_iff.mp le_rfl).1 (mem_binary_inter_iff.mp le_rfl).2)
        (mem_binary_inter_iff.mpr ⟨inf_le_left, inf_le_right⟩)
    rw [mem_truthSet _ (B_ext_imp (h₁ := hP) (h₂ := hQ)), implicationSet, mem_complement,
      hinter, mem_truthSet _ hP, mem_complement, mem_truthSet _ hQ]
    exact halgebra _ _ _
  apply mem_ext
  · apply le_iInf; intro x; rw [← deduction, hmem]; exact inf_le_right
  · apply le_iInf; intro x; rw [← deduction, hmem]; exact inf_le_right

end Scotts.Forcing.InternalUltrafilterLogic
end Mod_Scotts_Forcing_InternalUltrafilterLogic

section Mod_Scotts_Forcing_HereditaryRelativization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Literal relativization of genuine membership-only formulas to the
hereditary class. Native ambient powerset terms are deliberately absent from
the source syntax: the class's powerset was constructed separately. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryRelativization

open PureBooleanSyntax GroundStructure GroundRealHereditary

def relativize : ∀ {n}, Formula n → bounded_formula language n
  | _, .falsum => .bd_falsum
  | _, .equal i j => .bd_equal (.bd_var i) (.bd_var j)
  | _, .mem i j => memFormula (.bd_var i) (.bd_var j)
  | _, .imp p q => .bd_imp (relativize p) (relativize q)
  | _, .all p => .bd_all (.bd_imp
      (NativeRenaming.formula HereditaryStructure.hereditaryFormula ![0]) (relativize p))

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def value : ∀ {n}, Formula n → (Fin n → bSet β) → β
  | _, .falsum, _ => ⊥
  | _, .equal i j, v => v i =ᴮ v j
  | _, .mem i j, v => v i ∈ᴮ v j
  | _, .imp p q, v => imp (value p v) (value q v)
  | _, .all p, v => ⨅ x, imp (hereditary x) (value p (Fin.cons x v))

theorem relativize_realize : ∀ {n} (p : Formula n) (v : DVec (bSet β) n),
    realize (relativize p) v = value p (fun i => v.nth i.val i.isLt)
  | _, .falsum, _ => rfl
  | _, .equal _ _, _ => rfl
  | _, .mem _ _, _ => rfl
  | _, .imp p q, v => by
      change imp (realize (relativize p) v) (realize (relativize q) v) = _
      rw [relativize_realize, relativize_realize]
      rfl
  | _, .all p, v => by
      unfold relativize realize
      change (⨅ x : bSet β, imp
        (boolean_realize_bounded_formula (S := model β) (.cons x v)
          (NativeRenaming.formula HereditaryStructure.hereditaryFormula ![0]) .nil)
        (boolean_realize_bounded_formula (S := model β) (.cons x v) (relativize p) .nil)) = _
      apply iInf_congr
      intro x
      have hH := NativeRenaming.formula_realize (S := model β)
        HereditaryStructure.hereditaryFormula ![0] (.cons x v) (.cons x .nil) .nil
        (fun i => by fin_cases i; rfl)
      have hHH := HereditaryStructure.hereditaryFormula_realize (β := β) x
      unfold realize at hHH
      erw [hH, hHH]
      have hp := relativize_realize p (.cons x v)
      unfold realize at hp
      erw [hp]
      change imp (hereditary x) (value p (fun i => (DVec.cons x v).nth i.val i.isLt)) =
        imp (hereditary x) (value p (Fin.cons x (fun i => v.nth i.val i.isLt)))
      congr 2
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      rfl

noncomputable def relationValue {n} (p : Formula (n + 2)) (v : DVec (bSet β) n)
    (x y : bSet β) : β := realize (relativize p) (.cons y (.cons x v))

theorem relationValue_left_ext {n} (p : Formula (n + 2)) (v : DVec (bSet β) n)
    (y : bSet β) : B_ext (fun x => relationValue p v x y) :=
  realize_second_ext (relativize p) v y

theorem relationValue_right_ext {n} (p : Formula (n + 2)) (v : DVec (bSet β) n)
    (x : bSet β) : B_ext (relationValue p v x) :=
  realize_first_ext (relativize p) (.cons x v)

/-- The collection scheme for the actual membership-formula interpretation in
the hereditary class. Parameters are retained exactly; no external formula is
silently substituted for the class's satisfaction relation. -/
theorem collection {n} (p : Formula (n + 2)) (v : DVec (bSet β) n) (a : bSet β) :
    hereditary a ⊓ (⨅ x : bSet β, imp (hereditary x ⊓ (x ∈ᴮ a))
      (⨆ y : bSet β, hereditary y ⊓ relationValue p v x y)) ≤
      ⨆ b : bSet β, hereditary b ⊓
        ⨅ x : bSet β, imp (x ∈ᴮ a)
          (⨆ y : bSet β, (y ∈ᴮ b) ⊓ (hereditary y ⊓ relationValue p v x y)) := by
  apply le_trans (b := ⨅ x : bSet β, imp (x ∈ᴮ a)
    (⨆ y : bSet β, hereditary y ⊓ relationValue p v x y))
  · apply le_iInf; intro x
    rw [← _root_.deduction]
    apply le_trans (b :=
      imp (hereditary x ⊓ (x ∈ᴮ a)) (⨆ y : bSet β, hereditary y ⊓ relationValue p v x y) ⊓
        (hereditary x ⊓ (x ∈ᴮ a)))
    swap
    · exact bv_imp_elim
    refine le_inf (inf_le_left.trans (inf_le_right.trans (iInf_le _ x))) ?_
    exact le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans
      (hereditary_transitive a x)) inf_le_right
  · exact HereditaryRankStages.collect_hereditary_values (relationValue p v)
      (relationValue_left_ext p v) (relationValue_right_ext p v) a

end Scotts.Forcing.HereditaryRelativization
end Mod_Scotts_Forcing_HereditaryRelativization

section Mod_Scotts_Cohen_RelativeOpenReadingBelow
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Relative all-generic open reading below arbitrary forcing conditions.
The base-genericity value explicitly quantifies over actual names of dense
families in the base Boolean universe. A complementary real is proved to
satisfy it, so mixing discharges the top-only restriction without an extra
generic-existence premise. -/

namespace Scotts.Cohen

open Set bSet Fol Lattice Scotts.Forcing Scotts.Forcing.GroundStructure OpenReading
open scoped Flypitch

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

noncomputable def baseGenericValue (j : CompleteLatticeHom α β) (r : bSet β) : β :=
  ⨅ D : bSet α, imp (j (densityValue (check refinementTable) D)) (openValue (homName j D) r)

theorem baseGenericValue_top_iff (j : CompleteLatticeHom α β) (r : bSet β) :
    (⊤ : β) ≤ baseGenericValue j r ↔ MeetsBaseDenseNames j r := by
  constructor
  · intro h D
    have hd := h.trans (iInf_le _ D)
    exact (top_inf_eq _).symm.le.trans (_root_.deduction.mpr hd)
  · intro h
    apply le_iInf
    intro D
    apply _root_.deduction.mp
    simpa only [top_inf_eq] using h D

theorem baseGenericValue_ext (j : CompleteLatticeHom α β) : B_ext (baseGenericValue j) :=
  B_ext_iInf (h := fun D => B_ext_imp (h₁ := B_ext_const) (h₂ := openValue_ext_real (homName j D)))

variable {I : Type} [Uncountable I]

/-- One actual base open-code name works for every input and every Boolean
condition forcing realhood and genericity over the actual base. -/
theorem exists_relative_all_generic_open_reading_below (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    {n : ℕ} (φ : bounded_formula language (n + 1)) (w : DVec (bSet (Algebra I)) n)
    (hw : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ i : Fin n, (⊤ : Algebra I) ≤ mapName σ (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt) :
    ∃ O : bSet (Algebra s), ∀ (r : bSet (Algebra I)) (Γ : Algebra I),
      Γ ≤ r ⊆ᴮ omega →
      Γ ≤ baseGenericValue ((coordinateHom T).comp (coordinateHom s)) r →
      Γ ⊓ realize φ (.cons r w) =
        Γ ⊓ openValue (homName ((coordinateHom T).comp (coordinateHom s)) O) r := by
  obtain ⟨O, hO⟩ := exists_relative_all_generic_open_reading T hT s ρ φ w hw
  let j := (coordinateHom T).comp (coordinateHom s)
  let c := realName (fun n => coordinateHom T (complementCohenHom s ρ (coordinateBit n)))
  have hcr : (⊤ : Algebra I) ≤ c ⊆ᴮ omega := realName_subset_omega _
  have hcg : (⊤ : Algebra I) ≤ baseGenericValue j c :=
    (baseGenericValue_top_iff j c).mpr
      (product_real_meets_base_dense_names (coordinateHom s) (complementCohenHom s ρ)
        (cohenRectanglePresentation s ρ) (coordinateHom T))
  refine ⟨O, fun r Γ hr hg => ?_⟩
  let r' := two_term_mixture Γ Γᶜ inf_compl_eq_bot r c
  have hmix := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot r c
  have hr' : (⊤ : Algebra I) ≤ r' ⊆ᴮ omega := by
    rw [← sup_compl_eq_top (x := Γ)]
    exact sup_le
      ((le_inf (bv_symm hmix.1) hr).trans (B_ext_subset_left r r'))
      ((le_inf (bv_symm hmix.2) (le_top.trans hcr)).trans (B_ext_subset_left c r'))
  have hg' : MeetsBaseDenseNames j r' := by
    apply (baseGenericValue_top_iff j r').mp
    rw [← sup_compl_eq_top (x := Γ)]
    exact sup_le
      ((le_inf (bv_symm hmix.1) hg).trans (baseGenericValue_ext j r r'))
      ((le_inf (bv_symm hmix.2) (le_top.trans hcg)).trans (baseGenericValue_ext j c r'))
  have hreading := hO r' hr' hg'
  have htruth := ext_inf_eq_of_eq (realize_first_ext φ w) r' r Γ hmix.1
  have hopen := ext_inf_eq_of_eq (openValue_ext_real (homName j O)) r' r Γ hmix.1
  exact htruth.symm.trans ((congrArg (fun b => Γ ⊓ b) hreading).trans hopen)

end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeOpenReadingBelow

section Mod_Scotts_Cohen_RelativeConjugacyKernels
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Total guarded kernels for relative conjugacy

A native partial map need not intertwine the relative tuples on every collapse
condition. Its validity value is the join of cuts carrying actual local
readings. The kernel chooses an intertwining extension on that value and an
ordinary extension on its complement. Extension and coordinate capture are
unconditional; local intertwining is retained only on valid input cuts.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeConjugacyKernels

open Scotts.Forcing ProductRelativeAutomorphisms CollapsedRequirementSchedule

universe v
variable {I : Type} {J : Type v}

local instance collapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable abbrev RelativeGroup (I : Type) := fixer (CollapseCohen.collapseEmbedding I)

/-- Actual native readings certify a partial intertwiner on a retained cut. -/
def Good (g h : J → RelativeGroup I) (p : CoordinatePartialAuto I)
    (a : 𝔹_collapse.{0}) : Prop :=
  ∃ q : RelativeCoordinateIntertwiner g h a, q.toCoordinatePartialAuto = p

theorem Good.restrict {g h : J → RelativeGroup I} {p : CoordinatePartialAuto I}
    {a d : 𝔹_collapse.{0}} (hp : Good g h p a) (hda : d ≤ a) : Good g h p d := by
  obtain ⟨q, hq⟩ := hp
  exact ⟨q.restrict hda, hq⟩

/-- Local validity, without asserting one common ground reading on its join. -/
noncomputable def validityValue (g h : J → RelativeGroup I)
    (p : CoordinatePartialAuto I) : 𝔹_collapse.{0} :=
  CatalogueWitnessKernels.localValue (fun a p => Good g h p a) p

theorem Good.le_validity {g h : J → RelativeGroup I} {p : CoordinatePartialAuto I}
    {a : 𝔹_collapse.{0}} (hp : Good g h p a) : a ≤ validityValue g h p :=
  le_iSup_of_le ⟨a, hp⟩ le_rfl

theorem refine_validity (g h : J → RelativeGroup I) (p : CoordinatePartialAuto I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a) (hle : a ≤ validityValue g h p) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ Good g h p d :=
  CatalogueWitnessKernels.localValue_refine (fun a p => Good g h p a)
    (fun _ _ _ hda _ hp => hp.restrict hda) p ha hle

theorem le_validity_of_dense (g h : J → RelativeGroup I)
    (p : CoordinatePartialAuto I) (a : 𝔹_collapse.{0})
    (hdense : ∀ d : 𝔹_collapse.{0}, ⊥ < d → d ≤ a →
      ∃ e : 𝔹_collapse.{0}, ⊥ < e ∧ e ≤ d ∧ Good g h p e) :
    a ≤ validityValue g h p := by
  apply FiniteCheck.le_of_locally_le
  intro d hd hda
  obtain ⟨e, he, hed, hgood⟩ := hdense d hd hda
  exact ⟨e, he, hed, hgood.le_validity⟩

def Resolution (g h : J → RelativeGroup I) (p : CoordinatePartialAuto I)
    (x : I) (a : 𝔹_collapse.{0}) (q : CoordinatePartialAuto I) : Prop :=
  q.Extends p ∧ x ∈ q.coordinates ∧ (a ≤ (validityValue g h p)ᶜ ∨ Good g h q a)

theorem Resolution.restrict {g h : J → RelativeGroup I} {p q : CoordinatePartialAuto I}
    {x : I} {a d : 𝔹_collapse.{0}} (hr : Resolution g h p x a q) (hda : d ≤ a) :
    Resolution g h p x d q :=
  ⟨hr.1, hr.2.1, hr.2.2.elim (fun hc => Or.inl (hda.trans hc))
    (fun hgood => Or.inr (hgood.restrict hda))⟩

variable [Uncountable I] [Countable J]

/-- The guarded relation has witnesses below every positive condition,
including conditions where the input map has no local intertwining reading. -/
theorem exists_local_resolution (g h : J → RelativeGroup I)
    (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
    (p : CoordinatePartialAuto I) (x : I) (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ (q : CoordinatePartialAuto I) (d : 𝔹_collapse.{0}),
      ⊥ < d ∧ d ≤ a ∧ Resolution g h p x d q := by
  classical
  by_cases hp : ⊥ < a ⊓ validityValue g h p
  · obtain ⟨c, hc, hca, pc, hpc⟩ := refine_validity g h p hp inf_le_right
    obtain ⟨d, _hdD, hd, hdc, q, hqp, hxq⟩ := pc.exists_extension_covering
      Flypitch.principalOpens_denseOmegaClosed hc hg hh {x} (Set.countable_singleton x)
    refine ⟨q.toCoordinatePartialAuto, d, hd, hdc.trans (hca.trans inf_le_left),
      ?_, hxq (Set.mem_singleton x), Or.inr ⟨q, rfl⟩⟩
    rw [← hpc]
    exact hqp
  · have hzero : a ⊓ validityValue g h p = ⊥ := not_bot_lt_iff.mp hp
    have hcomp : a ≤ (validityValue g h p)ᶜ :=
      (disjoint_iff.mpr hzero).le_compl_right
    obtain ⟨q, hqp, hxq⟩ := p.exists_extension_covering {x} (Set.countable_singleton x)
    exact ⟨q, a, ha, le_rfl, hqp, hxq (Set.mem_singleton x), Or.inl hcomp⟩

variable (hI : Cardinal.mk I ≤ Cardinal.continuum)
  (g h : J → RelativeGroup I) (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
  (p : CoordinatePartialAuto I) (x : I)

noncomputable def kernel : bSet 𝔹_collapse.{0} :=
  CatalogueWitnessKernels.localWitnessName (coordinatePartialAuto_cardinal_le_continuum hI)
    (Resolution g h p x) (exists_local_resolution g h hg hh p x)

theorem kernel_mem : (⊤ : 𝔹_collapse.{0}) ≤ kernel hI g h hg hh p x ∈ᴮ
    check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)) :=
  CatalogueWitnessKernels.localWitnessName_mem _ _ _

theorem kernel_local_certificate (q : CoordinatePartialAuto I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hq : a ≤ kernel hI g h hg hh p x =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) q)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ Resolution g h p x d q :=
  CatalogueWitnessKernels.localWitnessName_refine _ _ _
    (fun _ _ _ hda _ hr => hr.restrict hda) q ha hq

/-- Every positive native output label extends the input and captures the
requested coordinate, regardless of the input's semantic validity. -/
theorem kernel_properties (q : CoordinatePartialAuto I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hq : a ≤ kernel hI g h hg hh p x =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) q)) :
    q.Extends p ∧ x ∈ q.coordinates := by
  obtain ⟨_, _, _, hr⟩ := kernel_local_certificate hI g h hg hh p x q ha hq
  exact ⟨hr.1, hr.2.1⟩

theorem kernel_invariant_cover : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ q : {q : CoordinatePartialAuto I // q.Extends p ∧ x ∈ q.coordinates},
      kernel hI g h hg hh p x =ᴮ
        check (code (coordinatePartialAuto_cardinal_le_continuum hI) q.val) :=
  CatalogueWitnessKernels.localWitnessName_property _ _ _ _
    (fun _ _ hr => ⟨hr.1, hr.2.1⟩)

/-- A positive output label on a valid input region refines to an actual
intertwining certificate for that same output map. -/
theorem kernel_local_good (q : CoordinatePartialAuto I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hq : a ≤ kernel hI g h hg hh p x =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) q))
    (hvalid : a ≤ validityValue g h p) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ Good g h q d := by
  obtain ⟨d, hd, hda, hr⟩ := kernel_local_certificate hI g h hg hh p x q ha hq
  rcases hr.2.2 with hcomp | hgood
  · have hz : d ≤ (⊥ : 𝔹_collapse.{0}) := by
      have hle := le_inf (hda.trans hvalid) hcomp
      simpa only [inf_compl_eq_bot] using hle
    exact False.elim ((not_lt_of_ge hz) hd)
  · exact ⟨d, hd, hda, hgood⟩

/-- The output label preserves the input's Boolean validity value. This
records dense local validity, not one global reading on the entire label. -/
theorem kernel_label_validity (q : CoordinatePartialAuto I) :
    validityValue g h p ⊓ (kernel hI g h hg hh p x =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) q)) ≤
        validityValue g h q := by
  apply FiniteCheck.le_of_locally_le
  intro a ha hle
  obtain ⟨d, hd, hda, hgood⟩ := kernel_local_good hI g h hg hh p x q ha
    (hle.trans inf_le_right) (hle.trans inf_le_left)
  exact ⟨d, hd, hda, hgood.le_validity⟩

end Scotts.Cohen.RelativeConjugacyKernels
end Mod_Scotts_Cohen_RelativeConjugacyKernels


