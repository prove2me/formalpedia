-- Prove2me | Definitions.hex_ed.hex_32.Def_definable_saturated_scotts_33
-- name    : definable_saturated_scotts_33
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:17:28.444833+00:00
-- url     : https://prove2.me/theorems/ed325d36-babd-5052-b571-d2af452ad33e
-- title:
--   Definable saturated arithmetic: forcing and category library (part 33)
-- statement:
--   Part 33 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.RelativeBranchLocality, Scotts.Cohen.RelativeTailCapture, Scotts.Cohen.RelativeConjugacyStep, Scotts.Cohen.RelativeIntertwinerTailUnions, Scotts.Cohen.CollapsedPartialAutoLimits, Scotts.Cohen.RelativeGenericConstruction, Scotts.Forcing.BooleanPartialElementarity, Scotts.Forcing.BooleanArithmeticFormulaConstruction, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_02.hex_9c.Def_definable_saturated_scotts_32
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
import Mathlib.Tactic.DeriveCountable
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

section Mod_Scotts_Cohen_RelativeBranchLocality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Locality of completed relative branch actions

Completed relative automorphisms agree wherever their partial-map labels
match and those labels capture every coordinate. The argument uses complete
coordinate factors and the actual product algebra, and then passes to
arbitrary-rank names. No genericity or global reading of a branch is needed.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeBranchLocality

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductRelativeAutomorphisms ProductRelativeOrbit
open RelativeConjugacyKernels CollapsedRequirementSchedule

universe v
variable {I : Type} {K : Type v}

local instance branchLocalityCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

private theorem cut_eq_of_cover {T : Type*} (a : 𝔹_collapse.{0})
    (w : T → 𝔹_collapse.{0}) (hcover : a ≤ ⨆ k, w k)
    (b c : CollapseCohen.Algebra I)
    (h : ∀ k, CollapseCohen.collapseEmbedding I (a ⊓ w k) ⊓ b =
      CollapseCohen.collapseEmbedding I (a ⊓ w k) ⊓ c) :
    CollapseCohen.collapseEmbedding I a ⊓ b =
      CollapseCohen.collapseEmbedding I a ⊓ c := by
  have hdecomp : CollapseCohen.collapseEmbedding I a =
      ⨆ k, CollapseCohen.collapseEmbedding I (a ⊓ w k) := by
    rw [← map_iSup, ← inf_iSup_eq, inf_eq_left.mpr hcover]
  rw [hdecomp, iSup_inf_eq, iSup_inf_eq]
  exact iSup_congr h

section Labels

variable (Φ Ψ : RelativeGroup I) (Γ : 𝔹_collapse.{0})
  (w v : K → CoordinatePartialAuto I → 𝔹_collapse.{0})
  (hΦ : ∀ k p (b : coordinateFactor p.coordinates),
    CollapseCohen.collapseEmbedding I (w k p) ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I (w k p) ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
  (hΨ : ∀ k p (b : coordinateFactor p.coordinates),
    CollapseCohen.collapseEmbedding I (v k p) ⊓ Ψ.val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I (v k p) ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
  (hmatch : ∀ k p, Γ ⊓ w k p ≤ v k p)
  (hcapture : ∀ x : I,
    Γ ≤ ⨆ k, ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k p.val)

include hΦ hΨ hmatch hcapture

theorem bit_cut_eq_of_matching_labels (x : I) :
    CollapseCohen.collapseEmbedding I Γ ⊓ Φ.val (CollapseCohen.cohenEmbedding I (coordinateBit x)) =
      CollapseCohen.collapseEmbedding I Γ ⊓ Ψ.val (CollapseCohen.cohenEmbedding I (coordinateBit x)) := by
  let T := Σ _k : K, {p : CoordinatePartialAuto I // x ∈ p.coordinates}
  have hcover : Γ ≤ ⨆ t : T, w t.1 t.2.val := by
    simpa only [T, iSup_sigma] using hcapture x
  apply cut_eq_of_cover Γ (fun t : T => w t.1 t.2.val) hcover
  intro t
  let b : coordinateFactor t.2.val.coordinates :=
    ⟨coordinateBit x, coordinateBit_supported t.2.property⟩
  exact (GenericRequirement.restrict_relative_cut inf_le_right (hΦ t.1 t.2.val b)).trans
    (GenericRequirement.restrict_relative_cut (hmatch t.1 t.2.val) (hΨ t.1 t.2.val b)).symm

theorem cohen_cut_eq_of_matching_labels (b : Algebra I) :
    CollapseCohen.collapseEmbedding I Γ ⊓ Φ.val (CollapseCohen.cohenEmbedding I b) =
      CollapseCohen.collapseEmbedding I Γ ⊓ Ψ.val (CollapseCohen.cohenEmbedding I b) := by
  let f := (CompleteLatticeHom.OrderIso.toCompleteLatticeHom Φ.val).comp
    (CollapseCohen.cohenEmbedding I)
  let e := (CompleteLatticeHom.OrderIso.toCompleteLatticeHom Ψ.val).comp
    (CollapseCohen.cohenEmbedding I)
  apply RelativeCoordinateLimits.cut_eq_on_coordinateFactor_of_bits f e
    (CollapseCohen.collapseEmbedding I Γ) Set.univ
    (fun x _ => bit_cut_eq_of_matching_labels Φ Ψ Γ w v hΦ hΨ hmatch hcapture x)
    ⟨b, ?_⟩
  exact fun x y hxy => by
    have heq : x = y := Set.ext (fun i => hxy i (Set.mem_univ i))
    subst y
    rfl

theorem cut_eq_of_matching_labels (z : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I Γ ⊓ Φ.val z =
      CollapseCohen.collapseEmbedding I Γ ⊓ Ψ.val z := by
  conv_lhs => rw [ProductAlgebra.eq_iSup_rectangles z]
  conv_rhs => rw [ProductAlgebra.eq_iSup_rectangles z]
  simp only [map_iSup, inf_iSup_eq]
  apply iSup_congr
  intro p
  change CollapseCohen.collapseEmbedding I Γ ⊓
      Φ.val (CollapseCohen.collapseEmbedding I p.val.1 ⊓ CollapseCohen.cohenEmbedding I p.val.2) =
    CollapseCohen.collapseEmbedding I Γ ⊓
      Ψ.val (CollapseCohen.collapseEmbedding I p.val.1 ⊓ CollapseCohen.cohenEmbedding I p.val.2)
  rw [map_inf, map_inf, Φ.property, Ψ.property]
  have heq := cohen_cut_eq_of_matching_labels Φ Ψ Γ w v hΦ hΨ hmatch hcapture p.val.2
  simpa only [inf_left_comm] using
    congrArg (fun b => CollapseCohen.collapseEmbedding I p.val.1 ⊓ b) heq

theorem name_eq_of_matching_labels (n : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.collapseEmbedding I Γ ≤ mapName Φ.val n =ᴮ mapName Ψ.val n :=
  mapName_eq_of_local_agreement _ _ _
    (cut_eq_of_matching_labels Φ Ψ Γ w v hΦ hΨ hmatch hcapture) n

theorem orbitEq_of_matching_labels (n : bSet (CollapseCohen.Algebra I)) :
    Γ ≤ orbitEq (CollapseCohen.collapseEmbedding I) n Φ Ψ :=
  (le_orbitEq_iff _ _ _ _ _).mpr
    (name_eq_of_matching_labels Φ Ψ Γ w v hΦ hΨ hmatch hcapture n)

end Labels

/-- Local equality of the actual catalogue names transfers every label;
total membership in the catalogue is not required for this implication. -/
theorem label_le_of_name_eq
    (hP : Cardinal.mk (CoordinatePartialAuto I) ≤ Cardinal.continuum)
    (x y : K → bSet 𝔹_collapse.{0}) {Γ : 𝔹_collapse.{0}}
    (heq : ∀ k, Γ ≤ x k =ᴮ y k) (k : K) (p : CoordinatePartialAuto I) :
    Γ ⊓ (x k =ᴮ check (code hP p)) ≤ y k =ᴮ check (code hP p) :=
  bv_trans (bv_symm (inf_le_left.trans (heq k))) inf_le_right

theorem cut_eq_of_name_eq
    (hP : Cardinal.mk (CoordinatePartialAuto I) ≤ Cardinal.continuum)
    (Φ Ψ : RelativeGroup I) (Γ : 𝔹_collapse.{0})
    (x y : K → bSet 𝔹_collapse.{0})
    (hΦ : ∀ k p (b : coordinateFactor p.coordinates),
      CollapseCohen.collapseEmbedding I (x k =ᴮ check (code hP p)) ⊓
          Φ.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I (x k =ᴮ check (code hP p)) ⊓
          CollapseCohen.cohenEmbedding I (p.iso b).val)
    (hΨ : ∀ k p (b : coordinateFactor p.coordinates),
      CollapseCohen.collapseEmbedding I (y k =ᴮ check (code hP p)) ⊓
          Ψ.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I (y k =ᴮ check (code hP p)) ⊓
          CollapseCohen.cohenEmbedding I (p.iso b).val)
    (heq : ∀ k, Γ ≤ x k =ᴮ y k)
    (hcapture : ∀ a : I, Γ ≤ ⨆ k,
      ⨆ p : {p : CoordinatePartialAuto I // a ∈ p.coordinates}, x k =ᴮ check (code hP p.val))
    (z : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I Γ ⊓ Φ.val z =
      CollapseCohen.collapseEmbedding I Γ ⊓ Ψ.val z :=
  cut_eq_of_matching_labels Φ Ψ Γ _ _ hΦ hΨ
    (label_le_of_name_eq hP x y heq) hcapture z

end Scotts.Cohen.RelativeBranchLocality
end Mod_Scotts_Cohen_RelativeBranchLocality

section Mod_Scotts_Cohen_RelativeTailCapture
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Boolean coordinate capture on cofinal tails

Coherent native partial-map labels move every previously captured coordinate
to a common later stage. Thus a row whose intertwining invariant starts only
at its insertion stage still intertwines the completed full product actions.
No native task enumeration or ambient cardinal arithmetic is assumed.
-/

namespace Scotts.Cohen.RelativeTailCapture

open Scotts.Forcing

section BooleanCapture

universe u v w
variable {I : Type u} {K : Type v} {α : Type w} [CompleteBooleanAlgebra α]

/-- Top coverage of each stage and absence of incoherent positive overlaps
give a cover of every earlier label by later labels extending it. -/
theorem extension_cover_of_zero_overlap [Preorder K]
    (w : K → CoordinatePartialAuto I → α)
    (hcover : ∀ k, (⊤ : α) ≤ ⨆ p, w k p)
    (hcoh : ∀ i j, i ≤ j → ∀ p q, ¬ q.Extends p → w i p ⊓ w j q = ⊥)
    (i j : K) (hij : i ≤ j) (p : CoordinatePartialAuto I) :
    w i p ≤ ⨆ q : {q : CoordinatePartialAuto I // q.Extends p}, w j q.val := by
  classical
  calc
    w i p ≤ w i p ⊓ ⨆ q, w j q := le_inf le_rfl (le_top.trans (hcover j))
    _ = ⨆ q, w i p ⊓ w j q := inf_iSup_eq _ _
    _ ≤ _ := by
      apply iSup_le
      intro q
      by_cases hqp : q.Extends p
      · exact le_iSup_of_le ⟨q, hqp⟩ inf_le_right
      · rw [hcoh i j hij p q hqp]
        exact bot_le

/-- The alternative top-valued coherent-pair cover gives the same extension
cover when distinct native labels at one stage are disjoint. -/
theorem extension_cover_of_coherent_cover [Preorder K]
    (w : K → CoordinatePartialAuto I → α)
    (hdisj : ∀ i, Pairwise (fun p q => Disjoint (w i p) (w i q)))
    (hcoh : ∀ i j, i ≤ j → (⊤ : α) ≤
      ⨆ p : CoordinatePartialAuto I,
        ⨆ q : {q : CoordinatePartialAuto I // q.Extends p}, w i p ⊓ w j q.val)
    (i j : K) (hij : i ≤ j) (p : CoordinatePartialAuto I) :
    w i p ≤ ⨆ q : {q : CoordinatePartialAuto I // q.Extends p}, w j q.val := by
  classical
  apply (le_inf le_rfl (le_top.trans (hcoh i j hij))).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro r
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  by_cases hpr : p = r
  · subst r
    exact le_iSup_of_le q (inf_le_right.trans inf_le_right)
  · have hzero : w i p ⊓ (w i r ⊓ w j q.val) = ⊥ := by
      rw [← inf_assoc, disjoint_iff.mp (hdisj i hpr), bot_inf_eq]
    rw [hzero]
    exact bot_le

/-- Every cofinal tail still captures each coordinate. The old label is
advanced to the common upper stage `k ⊔ k₀`; no choice of a native schedule
or a single globally decoded map is involved. -/
theorem tail_capture [SemilatticeSup K]
    (Γ : α) (w : K → CoordinatePartialAuto I → α)
    (hforward : ∀ i j, i ≤ j → ∀ p : CoordinatePartialAuto I,
      w i p ≤ ⨆ q : {q : CoordinatePartialAuto I // q.Extends p}, w j q.val)
    (k₀ : K) (x : I)
    (hcapture : Γ ≤ ⨆ k, ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k p.val) :
    Γ ≤ ⨆ k : Set.Ici k₀,
      ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k.val p.val := by
  apply hcapture.trans
  apply iSup_le
  intro k
  apply iSup_le
  intro p
  apply (hforward k (k ⊔ k₀) le_sup_left p.val).trans
  apply iSup_le
  intro q
  exact le_iSup_of_le ⟨k ⊔ k₀, le_sup_right⟩
    (le_iSup_of_le ⟨q.val, q.property.coordinates p.property⟩ le_rfl)

end BooleanCapture

open collapse_algebra
open RelativeConjugacyKernels

universe v w
variable {I : Type} {J : Type v} {K : Type w} [SemilatticeSup K]

local instance :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- A completed relative action intertwines on the full product when the
local validity invariant holds only from a specified insertion stage onward. -/
theorem intertwines_of_tail_validity
    (g h : J → RelativeGroup I) (Φ : RelativeGroup I) (Γ : 𝔹_collapse.{0})
    (w : K → CoordinatePartialAuto I → 𝔹_collapse.{0})
    (hforward : ∀ i j, i ≤ j → ∀ p : CoordinatePartialAuto I,
      w i p ≤ ⨆ q : {q : CoordinatePartialAuto I // q.Extends p}, w j q.val)
    (hagree : ∀ k p (b : coordinateFactor p.coordinates),
      CollapseCohen.collapseEmbedding I (w k p) ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I (w k p) ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
    (k₀ : K)
    (hvalid : ∀ k, k₀ ≤ k → ∀ p, Γ ⊓ w k p ≤ validityValue g h p)
    (hcapture : ∀ x : I,
      Γ ≤ ⨆ k, ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k p.val)
    (j : J) (z : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I Γ ⊓ Φ.val ((g j).val z) =
      CollapseCohen.collapseEmbedding I Γ ⊓ (h j).val (Φ.val z) :=
  RelativeConjugacyCompletion.intertwines_of_capture g h Φ Γ
    (fun k : Set.Ici k₀ => w k.val) (fun k => hagree k.val)
    (fun k => hvalid k.val k.property)
    (fun x => tail_capture Γ w hforward k₀ x (hcapture x)) j z

/-- Top-valued tail validity gives genuine group conjugacy of the completed
relative automorphisms. -/
theorem conjugates_of_tail_validity
    (g h : J → RelativeGroup I) (Φ : RelativeGroup I)
    (w : K → CoordinatePartialAuto I → 𝔹_collapse.{0})
    (hforward : ∀ i j, i ≤ j → ∀ p : CoordinatePartialAuto I,
      w i p ≤ ⨆ q : {q : CoordinatePartialAuto I // q.Extends p}, w j q.val)
    (hagree : ∀ k p (b : coordinateFactor p.coordinates),
      CollapseCohen.collapseEmbedding I (w k p) ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I (w k p) ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
    (k₀ : K)
    (hvalid : ∀ k, k₀ ≤ k → ∀ p, w k p ≤ validityValue g h p)
    (hcapture : ∀ x : I,
      (⊤ : 𝔹_collapse.{0}) ≤ ⨆ k,
        ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k p.val)
    (j : J) : Φ * g j * Φ⁻¹ = h j :=
  RelativeConjugacyCompletion.conjugates_of_capture g h Φ
    (fun k : Set.Ici k₀ => w k.val) (fun k => hagree k.val)
    (fun k => hvalid k.val k.property)
    (fun x => tail_capture ⊤ w hforward k₀ x (hcapture x)) j

end Scotts.Cohen.RelativeTailCapture
end Mod_Scotts_Cohen_RelativeTailCapture

section Mod_Scotts_Cohen_RelativeConjugacyStep
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Total catalogue steps for relative conjugacy

The alphabet contains coordinate tasks and native partial automorphisms.
Coherent predecessor histories are completed before applying the guarded
extension kernel. A state input retains that union; a bad history returns
the base. Local semantic validity is kept separate from native coherence.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeConjugacyStep

open Scotts.Forcing CollapsedRequirementSchedule RelativeConjugacyKernels
open CollapseCountableRecursion (TotalName)

variable {I : Type} {J : Type*}

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

abbrev Alphabet (I : Type) := I ⊕ CoordinatePartialAuto I

/-- Task tags extract to the retained base map. -/
def stateOf (p₀ : CoordinatePartialAuto I) : Alphabet I → CoordinatePartialAuto I :=
  Sum.elim (fun _ => p₀) id

@[simp] theorem stateOf_inl (p₀ : CoordinatePartialAuto I) (x : I) :
    stateOf p₀ (Sum.inl x) = p₀ := rfl

@[simp] theorem stateOf_inr (p₀ p : CoordinatePartialAuto I) :
    stateOf p₀ (Sum.inr p) = p := rfl

variable [Uncountable I]

theorem alphabetBound (hI : Cardinal.mk I ≤ Cardinal.continuum) :
    Cardinal.mk (Alphabet I) ≤ Cardinal.continuum := by
  rw [Cardinal.mk_sum, Cardinal.lift_id, Cardinal.lift_id]
  exact (add_le_add hI (coordinatePartialAuto_cardinal_le_continuum hI)).trans_eq
    Cardinal.continuum_add_self

variable (hI : Cardinal.mk I ≤ Cardinal.continuum)

noncomputable def checked (z : Alphabet I) : TotalName (alphabetBound hI) :=
  ⟨check (code (alphabetBound hI) z), check_code_mem _ z⟩

theorem checked_label {z t : Alphabet I} {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (ht : Γ ≤ (checked hI z).val =ᴮ check (code (alphabetBound hI) t)) : t = z :=
  local_decode_unique (alphabetBound hI) _ hΓ ht bv_refl

section Kernels

variable [Countable J]
variable (g h : J → RelativeGroup I) (hg : IsLocallyGenericFamily g)
  (hh : IsLocallyGenericFamily h)

/-- Retag the actual guarded conjugacy kernel in the common alphabet. -/
noncomputable def taggedKernel (p : CoordinatePartialAuto I) (x : I) :
    TotalName (alphabetBound hI) :=
  ⟨CollapseCatalogueMaps.map (coordinatePartialAuto_cardinal_le_continuum hI)
      (alphabetBound hI) Sum.inr (kernel hI g h hg hh p x)
      (kernel_mem hI g h hg hh p x),
    CollapseCatalogueMaps.map_mem _ _ _ _ _⟩

/-- Reading the tagged output locally identifies the same native kernel
output. This does not ground the kernel on the whole starting condition. -/
theorem taggedKernel_local_label (p : CoordinatePartialAuto I) (x : I) (z : Alphabet I)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (taggedKernel hI g h hg hh p x).val =ᴮ
      check (code (alphabetBound hI) z)) :
    ∃ (q : CoordinatePartialAuto I) (Δ : 𝔹_collapse.{0}),
      ⊥ < Δ ∧ Δ ≤ Γ ∧ z = Sum.inr q ∧
        Δ ≤ kernel hI g h hg hh p x =ᴮ
          check (code (coordinatePartialAuto_cardinal_le_continuum hI) q) := by
  obtain ⟨q, Δ, hΔ, hΔΓ, hq⟩ := exists_local_decode
    (coordinatePartialAuto_cardinal_le_continuum hI) (kernel hI g h hg hh p x) hΓ
    (le_top.trans (kernel_mem hI g h hg hh p x))
  have hm := CollapseCatalogueMaps.map_computes
    (coordinatePartialAuto_cardinal_le_continuum hI) (alphabetBound hI) Sum.inr
    (kernel hI g h hg hh p x) (kernel_mem hI g h hg hh p x) q hq
  have heq : z = Sum.inr q := local_decode_unique (alphabetBound hI)
    (taggedKernel hI g h hg hh p x).val hΔ (hΔΓ.trans hz) hm
  exact ⟨q, Δ, hΔ, hΔΓ, heq, hq⟩

theorem taggedKernel_properties (p₀ p : CoordinatePartialAuto I) (x : I) (z : Alphabet I)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (taggedKernel hI g h hg hh p x).val =ᴮ
      check (code (alphabetBound hI) z)) :
    (stateOf p₀ z).Extends p ∧ x ∈ (stateOf p₀ z).coordinates := by
  obtain ⟨q, Δ, hΔ, _, rfl, hq⟩ := taggedKernel_local_label hI g h hg hh p x z hΓ hz
  exact kernel_properties hI g h hg hh p x q hΔ hq

theorem taggedKernel_local_good (p₀ p : CoordinatePartialAuto I) (x : I) (z : Alphabet I)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hvalid : Γ ≤ validityValue g h p)
    (hz : Γ ≤ (taggedKernel hI g h hg hh p x).val =ᴮ
      check (code (alphabetBound hI) z)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧ Good g h (stateOf p₀ z) d := by
  obtain ⟨q, Δ, hΔ, hΔΓ, rfl, hq⟩ := taggedKernel_local_label hI g h hg hh p x z hΓ hz
  obtain ⟨d, hd, hdΔ, hgood⟩ := kernel_local_good hI g h hg hh p x q hΔ hq
    (hΔΓ.trans hvalid)
  exact ⟨d, hd, hdΔ.trans hΔΓ, hgood⟩

end Kernels

section Steps

variable {ι : Type*} [LinearOrder ι] [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : CoordinatePartialAuto I)

/-- Exactly the native hypotheses needed for the completed predecessor union. -/
def InitialGood (i : ι) (prev : Set.Iio i → Alphabet I) : Prop :=
  (∀ j, (stateOf p₀ (prev j)).Extends p₀) ∧
    ∀ j k, j ≤ k → (stateOf p₀ (prev k)).Extends (stateOf p₀ (prev j))

noncomputable def predecessorUnion (i : ι) (prev : Set.Iio i → Alphabet I)
    (hp : InitialGood p₀ i prev) : CoordinatePartialAuto I :=
  CoordinatePartialAuto.unionWithBase p₀ (fun j => stateOf p₀ (prev j)) hp.1
    (fun {j k} hjk => hp.2 j k hjk)

variable [Countable J]
variable (g h : J → RelativeGroup I) (hg : IsLocallyGenericFamily g)
  (hh : IsLocallyGenericFamily h)

/-- Every branch is a total catalogue name. On a coherent history, a state
input returns its union, preserving native extension for every input tag. -/
noncomputable def step (i : ι) (input : Alphabet I) (prev : Set.Iio i → Alphabet I) :
    TotalName (alphabetBound hI) := by
  classical
  exact if hp : InitialGood p₀ i prev then
    let p := predecessorUnion p₀ i prev hp
    match input with
    | Sum.inl x => taggedKernel hI g h hg hh p x
    | Sum.inr _ => checked hI (Sum.inr p)
  else checked hI (Sum.inr p₀)

/-- A positive output label extends the base and all predecessors of a
coherent history. No semantic validity assumption enters this conclusion. -/
theorem step_spec (i : ι) (input : Alphabet I) (prev : Set.Iio i → Alphabet I)
    (hp : InitialGood p₀ i prev) (z : Alphabet I)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (step hI p₀ g h hg hh i input prev).val =ᴮ
      check (code (alphabetBound hI) z)) :
    (stateOf p₀ z).Extends p₀ ∧
      ∀ j, (stateOf p₀ z).Extends (stateOf p₀ (prev j)) := by
  classical
  have hext : (stateOf p₀ z).Extends (predecessorUnion p₀ i prev hp) := by
    cases input with
    | inl x =>
      apply (taggedKernel_properties hI g h hg hh p₀ _ x z hΓ ?_).1
      simpa only [step, dif_pos hp] using hz
    | inr p =>
      have heq : z = Sum.inr (predecessorUnion p₀ i prev hp) :=
        checked_label hI hΓ (by simpa only [step, dif_pos hp] using hz)
      rw [heq, stateOf_inr]
      exact CoordinatePartialAuto.extends_refl _
  exact ⟨hext.trans (CoordinatePartialAuto.unionWithBase_extends_base _ _ _ _),
    fun j => hext.trans (CoordinatePartialAuto.unionWithBase_extends _ _ _ _ j)⟩

/-- A coordinate-task label is captured by every positive output label of
a coherent step, regardless of the predecessor union's semantic validity. -/
theorem step_capture (i : ι) (x : I) (prev : Set.Iio i → Alphabet I)
    (hp : InitialGood p₀ i prev) (z : Alphabet I)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (step hI p₀ g h hg hh i (Sum.inl x) prev).val =ᴮ
      check (code (alphabetBound hI) z)) : x ∈ (stateOf p₀ z).coordinates := by
  classical
  apply (taggedKernel_properties hI g h hg hh p₀ (predecessorUnion p₀ i prev hp) x z hΓ ?_).2
  simpa only [step, dif_pos hp] using hz

/-- Local semantic validity propagates through every branch. The base is
valid on the retained region; predecessors need only have dense certificates
there. No common certificate on a full Boolean label is assumed. -/
theorem step_local_good (i : ι) (input : Alphabet I) (prev : Set.Iio i → Alphabet I)
    (z : Alphabet I) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hbase : Γ ≤ validityValue g h p₀)
    (hprev : ∀ j (a : 𝔹_collapse.{0}), ⊥ < a → a ≤ Γ →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ Good g h (stateOf p₀ (prev j)) d)
    (hz : Γ ≤ (step hI p₀ g h hg hh i input prev).val =ᴮ
      check (code (alphabetBound hI) z)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧ Good g h (stateOf p₀ z) d := by
  classical
  by_cases hp : InitialGood p₀ i prev
  · have hu : Γ ≤ validityValue g h (predecessorUnion p₀ i prev hp) :=
      RelativeConjugacyValidity.validity_unionWithBase g h p₀
        (fun j => stateOf p₀ (prev j)) hp.1 (fun {j k} hjk => hp.2 j k hjk) Γ hbase
        (fun j => le_validity_of_dense g h (stateOf p₀ (prev j)) Γ (hprev j))
    cases input with
    | inl x =>
      apply taggedKernel_local_good hI g h hg hh p₀ (predecessorUnion p₀ i prev hp) x z hΓ hu
      simpa only [step, dif_pos hp] using hz
    | inr p =>
      have heq : z = Sum.inr (predecessorUnion p₀ i prev hp) :=
        checked_label hI hΓ (by simpa only [step, dif_pos hp] using hz)
      rw [heq, stateOf_inr]
      exact refine_validity g h (predecessorUnion p₀ i prev hp) hΓ hu
  · have heq : z = Sum.inr p₀ :=
      checked_label hI hΓ (by simpa only [step, dif_neg hp] using hz)
    rw [heq, stateOf_inr]
    exact refine_validity g h p₀ hΓ hbase

/-- Boolean validity of the base and each decoded predecessor implies
validity of a positively weighted output, without requiring one reading on
the whole output label. -/
theorem step_label_validity (i : ι) (input : Alphabet I) (prev : Set.Iio i → Alphabet I)
    (z : Alphabet I) (Γ : 𝔹_collapse.{0})
    (hbase : Γ ≤ validityValue g h p₀)
    (hprev : ∀ j, Γ ≤ validityValue g h (stateOf p₀ (prev j)))
    (hz : Γ ≤ (step hI p₀ g h hg hh i input prev).val =ᴮ
      check (code (alphabetBound hI) z)) : Γ ≤ validityValue g h (stateOf p₀ z) := by
  apply FiniteCheck.le_of_locally_le
  intro a ha haΓ
  obtain ⟨d, hd, hda, hgood⟩ := step_local_good hI p₀ g h hg hh i input prev z ha
    (haΓ.trans hbase) (fun j b hb hba => refine_validity g h (stateOf p₀ (prev j)) hb
      ((hba.trans haΓ).trans (hprev j))) (haΓ.trans hz)
  exact ⟨d, hd, hda, hgood.le_validity⟩

end Steps

end Scotts.Cohen.RelativeConjugacyStep
end Mod_Scotts_Cohen_RelativeConjugacyStep

section Mod_Scotts_Cohen_RelativeIntertwinerTailUnions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local intertwining inherited from a cofinal tail

A row inserted partway through a coherent chain need only be intertwined by
the stages at or after its insertion. The tail has the same coordinate union
as the full chain with its base; the full completed map extends each tail map.
Thus local readings on a common positive condition, or Boolean validity
throughout a region, pass from the tail to the original completed union.
-/

open Flypitch collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeIntertwinerTailUnions

open Scotts.Forcing ProductRelativeAutomorphisms RelativeConjugacyKernels

section Coordinates

variable {I K : Type*} [LinearOrder K] [Countable K]

/-- Every nonempty tail has exactly the coordinates of the full completed
union with its base. No semantic condition on earlier stages is used. -/
theorem unionWithBase_coordinates_tail (p₀ : CoordinatePartialAuto I)
    (p : K → CoordinatePartialAuto I) (hbase : ∀ k, (p k).Extends p₀)
    (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i)) (k₀ : K) :
    (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono).coordinates =
      ⋃ k : Set.Ici k₀, (p k.val).coordinates := by
  ext x
  constructor
  · intro hx
    change x ∈ ⋃ k, (CoordinatePartialAuto.familyWithBase p₀ p k).coordinates at hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    cases k using WithBot.recBotCoe with
    | bot =>
      exact Set.mem_iUnion.mpr ⟨⟨k₀, le_rfl⟩, (hbase k₀).coordinates hxk⟩
    | coe k =>
      exact Set.mem_iUnion.mpr ⟨⟨max k k₀, le_max_right _ _⟩,
        (hmono (le_max_left k k₀)).coordinates hxk⟩
  · intro hx
    obtain ⟨k, hxk⟩ := Set.mem_iUnion.mp hx
    exact (CoordinatePartialAuto.unionWithBase_extends p₀ p hbase hmono k.val).coordinates hxk

end Coordinates

variable {I : Type} {J K : Type*} [LinearOrder K] [Countable K]

local instance :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable (g h : J → fixer (CollapseCohen.collapseEmbedding I))
  (p₀ : CoordinatePartialAuto I) (p : K → CoordinatePartialAuto I)
  (hbase : ∀ k, (p k).Extends p₀)
  (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i)) (k₀ : K)

/-- Actual certificates on a cofinal tail suffice for the exact full union.
The base and the earlier stages need not have local intertwining readings. -/
theorem good_unionWithBase_tail {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hgood : ∀ k, k₀ ≤ k → Good g h (p k) a) :
    Good g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) a := by
  classical
  let : Nonempty (Set.Ici k₀) := ⟨⟨k₀, le_rfl⟩⟩
  choose q hq using fun k : Set.Ici k₀ => hgood k.val k.property
  let U := CoordinatePartialAuto.unionWithBase p₀ p hbase hmono
  have hqmono : ∀ ⦃i j : Set.Ici k₀⦄, i ≤ j →
      (q j).toCoordinatePartialAuto.Extends (q i).toCoordinatePartialAuto := by
    intro i j hij
    rw [hq j, hq i]
    exact hmono hij
  have hext (k : Set.Ici k₀) : U.Extends (q k).toCoordinatePartialAuto := by
    rw [hq k]
    exact CoordinatePartialAuto.unionWithBase_extends p₀ p hbase hmono k.val
  have hcoords : U.coordinates = ⋃ k, (q k).coordinates := by
    rw [unionWithBase_coordinates_tail p₀ p hbase hmono k₀]
    apply Set.iUnion_congr
    intro k
    exact (congrArg CoordinatePartialAuto.coordinates (hq k)).symm
  exact ⟨RelativeCoordinateIntertwiner.of_completed_union ha q hqmono U hext hcoords, rfl⟩

/-- Dense certificates for each tail stage fuse on one positive condition
and give a certificate for the full completed chain. -/
theorem exists_good_union_tail_refinement (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
    (hgood : ∀ k, k₀ ≤ k → ∀ a : 𝔹_collapse.{0}, ⊥ < a → a ≤ Γ →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ Good g h (p k) d) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧
      Good g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) d := by
  let P : Set.Ici k₀ → 𝔹_collapse.{0} → Prop := fun k d => Good g h (p k.val) d
  obtain ⟨d, _, hd, hdΓ, hPd⟩ := LocalCertificateFusion.exists_common_refinement
    Flypitch.principalOpens_denseOmegaClosed P Γ hΓ
    (fun _ _ _ hda _ hp => hp.restrict hda)
    (fun k a ha haΓ => hgood k.val k.property a ha haΓ)
  exact ⟨d, hd, hdΓ, good_unionWithBase_tail g h p₀ p hbase hmono k₀ hd
    (fun k hk => hPd ⟨k, hk⟩)⟩

theorem refine_union_tail_validity (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
    (hvalid : ∀ k, k₀ ≤ k → Γ ≤ validityValue g h (p k)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧
      Good g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) d := by
  apply exists_good_union_tail_refinement g h p₀ p hbase hmono k₀ Γ hΓ
  intro k hk a ha haΓ
  exact refine_validity g h (p k) ha (haΓ.trans (hvalid k hk))

/-- Boolean validity on a cofinal tail implies validity of the full union;
no validity is required of the original base or pre-insertion stages. -/
theorem validity_unionWithBase_tail (Γ : 𝔹_collapse.{0})
    (hvalid : ∀ k, k₀ ≤ k → Γ ≤ validityValue g h (p k)) :
    Γ ≤ validityValue g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) := by
  apply le_validity_of_dense
  intro a ha haΓ
  exact refine_union_tail_validity g h p₀ p hbase hmono k₀ a ha
    (fun k hk => haΓ.trans (hvalid k hk))

end Scotts.Cohen.RelativeIntertwinerTailUnions
end Mod_Scotts_Cohen_RelativeIntertwinerTailUnions

section Mod_Scotts_Cohen_CollapsedPartialAutoLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Completion of collapse-valued single partial-map chains

Relabelling a partial map as a one-row state lets the full relative limit
construction apply directly. Coherence is Boolean coverage by compatible
ground labels; no common ground chain or coordinate-capture premise is used.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedPartialAutoLimits

open Scotts.Forcing CollapsedRequirementSchedule CollapsedPartialAutoActions

variable {I : Type} {K : Type*} [Uncountable I]

variable (hI : Cardinal.mk I ≤ Cardinal.continuum) (p₀ : CoordinatePartialAuto I)
variable (v : K → bSet 𝔹_collapse.{0})

section Completion

variable [SemilatticeSup K] [Nonempty K]
variable (hv : ∀ k, (⊤ : 𝔹_collapse.{0}) ≤
  v k ∈ᴮ check (catalogue (coordinatePartialAuto_cardinal_le_continuum hI)))
variable (hcoh : ∀ k l, k ≤ l → (⊤ : 𝔹_collapse.{0}) ≤
  ⨆ p : CoordinatePartialAuto I, ⨆ q : {q : CoordinatePartialAuto I // q.Extends p},
    (v k =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) p)) ⊓
    (v l =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) q.val)))

include p₀ hv hcoh in
/-- Complete an actual directed family of catalogue-valued partial-map
names, retaining the full factor action on every Boolean label branch. -/
theorem exists_completion :
    ∃ Φ : RelativeGroup I, ∀ (k : K) (p : CoordinatePartialAuto I) (a : 𝔹_collapse.{0}),
      a ≤ v k =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) p) →
      ∀ b : coordinateFactor p.coordinates,
        CollapseCohen.collapseEmbedding I a ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val := by
  classical
  let hUnit : Cardinal.mk Unit ≤ Cardinal.continuum :=
    Cardinal.mk_le_aleph0.trans Cardinal.aleph0_le_continuum
  let base : Unit → CoordinatePartialAuto I := fun _ => p₀
  let lift : CoordinatePartialAuto I → CountableRowStates.State base :=
    fun p => ⟨fun _ => p, Set.to_countable _⟩
  let hP := coordinatePartialAuto_cardinal_le_continuum hI
  let hS := stateBound hI hUnit base
  let w : K → bSet 𝔹_collapse.{0} :=
    fun k => CollapseCatalogueMaps.map hP hS lift (v k) (hv k)
  have hw : ∀ k, (⊤ : 𝔹_collapse.{0}) ≤ w k ∈ᴮ check (catalogue hS) :=
    fun k => CollapseCatalogueMaps.map_mem hP hS lift (v k) (hv k)
  have hmap (k : K) (p : CoordinatePartialAuto I) {a : 𝔹_collapse.{0}}
      (hp : a ≤ v k =ᴮ check (code hP p)) :
      a ≤ w k =ᴮ check (code hS (lift p)) :=
    CollapseCatalogueMaps.map_computes hP hS lift (v k) (hv k) p hp
  have hwcoh : ∀ k l, k ≤ l → (⊤ : 𝔹_collapse.{0}) ≤
      ⨆ p : CountableRowStates.State base,
        ⨆ q : {q : CountableRowStates.State base // CountableRowStates.Extends q p},
          (w k =ᴮ check (code hS p)) ⊓ (w l =ᴮ check (code hS q.val)) := by
    intro k l hkl
    apply (hcoh k l hkl).trans
    apply iSup_le
    intro p
    apply iSup_le
    intro q
    exact le_iSup_of_le (lift p) (le_iSup_of_le ⟨lift q.val, fun _ => q.property⟩
      (le_inf (hmap k p inf_le_left) (hmap l q.val inf_le_right)))
  obtain ⟨Φ, hΦ⟩ := CollapsedStateLimits.exists_row_completion hI hUnit base w hw hwcoh ()
  exact ⟨Φ, fun k p a hp b => hΦ k (lift p) a (hmap k p hp) b⟩

end Completion

/-- A top-valued cover by labels extending a fixed base turns the local
completion equations into exact preservation of that base factor. -/
theorem preserves_base_of_cover (Φ : RelativeGroup I)
    (hΦ : ∀ (k : K) (p : CoordinatePartialAuto I) (a : 𝔹_collapse.{0}),
      a ≤ v k =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) p) →
      ∀ b : coordinateFactor p.coordinates,
        CollapseCohen.collapseEmbedding I a ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
    (k : K) (hbase : (⊤ : 𝔹_collapse.{0}) ≤
      ⨆ p : {p : CoordinatePartialAuto I // p.Extends p₀},
        v k =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) p.val))
    (b : coordinateFactor p₀.coordinates) :
    Φ.val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.cohenEmbedding I (p₀.iso b).val := by
  have he : CollapseCohen.collapseEmbedding I ⊤ ⊓
        Φ.val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I ⊤ ⊓ CollapseCohen.cohenEmbedding I (p₀.iso b).val := by
    apply CollapsedStateCoherence.cut_eq_of_cover ⊤
      (fun p : {p : CoordinatePartialAuto I // p.Extends p₀} =>
        v k =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) p.val)) hbase
    intro p
    let b' : coordinateFactor p.val.coordinates :=
      includeCoordinateFactor p.property.coordinates b
    have hmap := hΦ k p.val
      (⊤ ⊓ (v k =ᴮ check (code (coordinatePartialAuto_cardinal_le_continuum hI) p.val)))
      inf_le_right b'
    have hb : (p.val.iso b').val = (p₀.iso b).val := p.property.apply b b'.property
    rw [hb] at hmap
    simpa only [b', includeCoordinateFactor] using hmap
  simpa only [map_top, top_inf_eq] using he

end Scotts.Cohen.CollapsedPartialAutoLimits
end Mod_Scotts_Cohen_CollapsedPartialAutoLimits

section Mod_Scotts_Cohen_RelativeGenericConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Coherent collapse-valued recursion for a full relative matrix

The actual scheduled inputs are requirement-catalogue names. The state steps
use the locally resolving kernels for the full relative matrix. Well-founded
invariants give coherence; each positive occurrence of a requirement refines
to a permanent certificate for the state name at that stage.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeGenericConstruction

open Scotts.Forcing CollapsedRequirementSchedule CountableRowStates
open SparseGenericConstruction CollapsedPartialAutoActions

variable {I R L ι : Type} [Uncountable I]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

abbrev taskBound (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum) (hL : Cardinal.mk L ≤ Cardinal.continuum) :=
  genericRequirement_cardinal_le_continuum hI hR hL

def relation (p₀ : R → CoordinatePartialAuto I) (x y : Alphabet (L := L) p₀) : Prop :=
  Extends (stateOf p₀ x) (stateOf p₀ y)

section Recursion

variable [LinearOrder ι] [WellFoundedLT ι] [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : R → CoordinatePartialAuto I)
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hR : Cardinal.mk R ≤ Cardinal.continuum)
  (hL : Cardinal.mk L ≤ Cardinal.continuum) (Q : R → L → RelativeGroup I)
variable (u : ι → bSet 𝔹_collapse.{0})
  (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue (taskBound hI hR hL)))

noncomputable def taggedInput (i : ι) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map (taskBound hI hR hL) (RelativeSparseStep.alphabetBound p₀ hI hR hL)
    Sum.inl (u i) (hu i)

omit [LinearOrder ι] [WellFoundedLT ι] [∀ i : ι, Countable (Set.Iio i)] in
theorem taggedInput_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    taggedInput p₀ hI hR hL u hu i ∈ᴮ check (catalogue (RelativeSparseStep.alphabetBound p₀ hI hR hL)) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

noncomputable def taggedState (i : ι) : bSet 𝔹_collapse.{0} :=
  (CollapseKernelRecursion.stage (RelativeSparseStep.alphabetBound p₀ hI hR hL)
    (taggedInput p₀ hI hR hL u hu) (taggedInput_mem p₀ hI hR hL u hu)
    (RelativeSparseStep.step p₀ hI hR hL Q) i).val

theorem taggedState_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    taggedState p₀ hI hR hL Q u hu i ∈ᴮ check (catalogue (RelativeSparseStep.alphabetBound p₀ hI hR hL)) :=
  (CollapseKernelRecursion.stage _ _ _ _ i).property

noncomputable def stateName (i : ι) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map (RelativeSparseStep.alphabetBound p₀ hI hR hL)
    (stateBound hI hR p₀) (stateOf p₀) (taggedState p₀ hI hR hL Q u hu i)
    (taggedState_mem p₀ hI hR hL Q u hu i)

theorem stateName_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    stateName p₀ hI hR hL Q u hu i ∈ᴮ check (catalogue (stateBound hI hR p₀)) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

omit [WellFoundedLT ι] in
theorem kernel_preserves (i : ι) (input : Alphabet (L := L) p₀)
    (prev : Set.Iio i → Alphabet (L := L) p₀)
    (hg : CollapseKernelInvariants.Good (relation p₀) (Sum.inr (base p₀)) prev)
    (z : Alphabet (L := L) p₀) (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (RelativeSparseStep.step p₀ hI hR hL Q i input prev).val =ᴮ
      check (code (RelativeSparseStep.alphabetBound p₀ hI hR hL) z)) :
    relation p₀ z (Sum.inr (base p₀)) ∧ ∀ j, relation p₀ z (prev j) :=
  RelativeSparseStep.step_spec p₀ hI hR hL Q i input prev hg z hΓ hz

theorem taggedState_label_base (i : ι) (z : Alphabet (L := L) p₀)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ taggedState p₀ hI hR hL Q u hu i =ᴮ
      check (code (RelativeSparseStep.alphabetBound p₀ hI hR hL) z)) :
    Extends (stateOf p₀ z) (base p₀) :=
  CollapseKernelInvariants.stage_label_base _ _ _ _ (relation p₀) (Sum.inr (base p₀))
    (fun z => extends_refl (stateOf p₀ z)) (kernel_preserves p₀ hI hR hL Q) i z hΓ hz

theorem taggedState_labels_related {i j : ι} (hij : i ≤ j)
    (z w : Alphabet (L := L) p₀) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ taggedState p₀ hI hR hL Q u hu i =ᴮ
      check (code (RelativeSparseStep.alphabetBound p₀ hI hR hL) z))
    (hw : Γ ≤ taggedState p₀ hI hR hL Q u hu j =ᴮ
      check (code (RelativeSparseStep.alphabetBound p₀ hI hR hL) w)) :
    Extends (stateOf p₀ w) (stateOf p₀ z) :=
  CollapseKernelInvariants.stage_labels_related _ _ _ _ (relation p₀) (Sum.inr (base p₀))
    (fun z => extends_refl (stateOf p₀ z)) (kernel_preserves p₀ hI hR hL Q) hij z w hΓ hz hw

theorem predecessor_good (i : ι) (prev : Set.Iio i → Alphabet (L := L) p₀)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hp : ∀ j, Γ ≤ taggedState p₀ hI hR hL Q u hu j.val =ᴮ
      check (code (RelativeSparseStep.alphabetBound p₀ hI hR hL) (prev j))) :
    InitialGood p₀ i prev :=
  CollapseKernelInvariants.predecessor_reading_good _ _ _ _ (relation p₀) (Sum.inr (base p₀))
    (fun z => extends_refl (stateOf p₀ z)) (kernel_preserves p₀ hI hR hL Q) i prev hΓ hp

theorem state_extends_base (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : {p : State p₀ // Extends p (base p₀)},
      stateName p₀ hI hR hL Q u hu i =ᴮ check (code (stateBound hI hR p₀) p.val) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨z, Δ, hΔ, hΔΓ, hz⟩ := exists_local_decode _ _ hΓ
    (le_top.trans (taggedState_mem p₀ hI hR hL Q u hu i))
  have hp := taggedState_label_base p₀ hI hR hL Q u hu i z hΔ hz
  have he := CollapseCatalogueMaps.map_computes
    (RelativeSparseStep.alphabetBound p₀ hI hR hL) (stateBound hI hR p₀) (stateOf p₀) _
    (taggedState_mem p₀ hI hR hL Q u hu i) z hz
  exact ⟨Δ, hΔ, hΔΓ, le_iSup_of_le ⟨stateOf p₀ z, hp⟩ he⟩

theorem states_coherent {i j : ι} (hij : i ≤ j) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : State p₀, ⨆ s : {s : State p₀ // Extends s p},
      (stateName p₀ hI hR hL Q u hu i =ᴮ check (code (stateBound hI hR p₀) p)) ⊓
      (stateName p₀ hI hR hL Q u hu j =ᴮ check (code (stateBound hI hR p₀) s.val)) := by
  apply FiniteCheck.le_of_locally_le
  intro Γ hΓ _
  obtain ⟨z, Δ, hΔ, hΔΓ, hz⟩ := exists_local_decode _ _ hΓ
    (le_top.trans (taggedState_mem p₀ hI hR hL Q u hu i))
  obtain ⟨w, Θ, hΘ, hΘΔ, hw⟩ := exists_local_decode _ _ hΔ
    (le_top.trans (taggedState_mem p₀ hI hR hL Q u hu j))
  have hz' := hΘΔ.trans hz
  have hp := taggedState_labels_related p₀ hI hR hL Q u hu hij z w hΘ hz' hw
  have hez := CollapseCatalogueMaps.map_computes
    (RelativeSparseStep.alphabetBound p₀ hI hR hL) (stateBound hI hR p₀) (stateOf p₀) _
    (taggedState_mem p₀ hI hR hL Q u hu i) z hz'
  have hew := CollapseCatalogueMaps.map_computes
    (RelativeSparseStep.alphabetBound p₀ hI hR hL) (stateBound hI hR p₀) (stateOf p₀) _
    (taggedState_mem p₀ hI hR hL Q u hu j) w hw
  exact ⟨Θ, hΘ, hΘΔ.trans hΔΓ, le_iSup_of_le (stateOf p₀ z)
    (le_iSup_of_le ⟨stateOf p₀ w, hp⟩ (le_inf hez hew))⟩

/-- A positive occurrence of the scheduled ground requirement refines to a
permanent certificate for the actual selected stage state. -/
theorem stage_local_resolves (i : ι) (d : GenericRequirement I R L)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hd : Γ ≤ u i =ᴮ check (code (taskBound hI hR hL) d)) :
    ∃ (s : State p₀) (δ : 𝔹_collapse.{0}), ⊥ < δ ∧ δ ≤ Γ ∧
      (δ ≤ stateName p₀ hI hR hL Q u hu i =ᴮ check (code (stateBound hI hR p₀) s)) ∧
      d.RelativeResolved Q δ s.val := by
  obtain ⟨input, prev, Δ, hΔ, hΔΓ, hi, hp, hc⟩ :=
    CollapseKernelRecursion.exists_local_computation (RelativeSparseStep.alphabetBound p₀ hI hR hL)
      (taggedInput p₀ hI hR hL u hu) (taggedInput_mem p₀ hI hR hL u hu)
      (RelativeSparseStep.step p₀ hI hR hL Q) i hΓ
  have hid : input = Sum.inl d := local_decode_unique _ _ hΔ hi
    (CollapseCatalogueMaps.map_computes _ _ Sum.inl (u i) (hu i) d (hΔΓ.trans hd))
  subst input
  have hgood := predecessor_good p₀ hI hR hL Q u hu i prev hΔ hp
  obtain ⟨z, Θ, hΘ, hΘΔ, hz⟩ := exists_local_decode _ _ hΔ
    (le_top.trans (taggedState_mem p₀ hI hR hL Q u hu i))
  have hk := bv_trans (bv_symm (hΘΔ.trans hc)) hz
  obtain ⟨δ, hδ, hδΘ, hres⟩ :=
    RelativeSparseStep.step_local_resolves p₀ hI hR hL Q i d prev hgood z hΘ hk
  have he := CollapseCatalogueMaps.map_computes
    (RelativeSparseStep.alphabetBound p₀ hI hR hL) (stateBound hI hR p₀) (stateOf p₀) _
    (taggedState_mem p₀ hI hR hL Q u hu i) z hz
  exact ⟨stateOf p₀ z, δ, hδ, hδΘ.trans (hΘΔ.trans hΔΓ), hδΘ.trans he, hres⟩

end Recursion

end Scotts.Cohen.RelativeGenericConstruction
end Mod_Scotts_Cohen_RelativeGenericConstruction

section Mod_Scotts_Forcing_BooleanPartialElementarity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Finite satisfiability of an element's complete type over a Boolean partial
elementary correspondence. Its parameters may be arbitrary mixed names. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanPartialElementarity

open BooleanArithmeticTruth BooleanArithmeticRenaming BooleanArithmeticConnectives
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def Preserves (C D : Code β) {ι : Type*} (v w : ι → bSet β) (Γ : β) : Prop :=
  ∀ (n : ℕ) (p : FormulaTree) (a : Fin n → ι),
    Γ ⊓ formulaTruth C p (v ∘ a) = Γ ⊓ formulaTruth D p (w ∘ a)

theorem Preserves.restrict {C D : Code β} {ι : Type*} {v w : ι → bSet β} {Γ Δ : β}
    (h : Preserves C D v w Γ) (hΔ : Δ ≤ Γ) : Preserves C D v w Δ := by
  intro n p a
  calc
    Δ ⊓ formulaTruth C p (v ∘ a) = Δ ⊓ (Γ ⊓ formulaTruth C p (v ∘ a)) := by
      rw [← inf_assoc, inf_eq_left.mpr hΔ]
    _ = Δ ⊓ (Γ ⊓ formulaTruth D p (w ∘ a)) := congrArg (fun b => Δ ⊓ b) (h n p a)
    _ = Δ ⊓ formulaTruth D p (w ∘ a) := by rw [← inf_assoc, inf_eq_left.mpr hΔ]

theorem Preserves.symm {C D : Code β} {ι : Type*} {v w : ι → bSet β} {Γ : β}
    (h : Preserves C D v w Γ) : Preserves D C w v Γ := fun n p a => (h n p a).symm

theorem finite_type_realizable (C D : Code β) {ι : Type*} (v w : ι → bSet β) {Γ Δ : β}
    (h : Preserves C D v w Γ) (hΔ : Δ ≤ Γ) {K : ℕ}
    (n : Fin K → ℕ) (p : Fin K → FormulaTree) (a : (i : Fin K) → Fin (n i) → ι)
    (x : bSet β) (hx : Δ ≤ x ∈ᴮ C.domain)
    (hp : ∀ i, Δ ≤ formulaTruth C (p i) (Fin.snoc (α := fun _ => bSet β) (v ∘ a i) x)) :
    Δ ≤ ⨆ y : bSet β, (y ∈ᴮ D.domain) ⊓
      ⨅ i, formulaTruth D (p i) (Fin.snoc (α := fun _ => bSet β) (w ∘ a i) y) := by
  classical
  let J := (i : Fin K) × Fin (n i)
  let m := Fintype.card J
  let e : J ≃ Fin m := Fintype.equivFin J
  let common : Fin m → ι := fun j => a (e.symm j).1 (e.symm j).2
  let ρ : (i : Fin K) → Fin (n i) → Fin m := fun i j => e ⟨i, j⟩
  let q : Fin K → FormulaTree := fun i => formulaRename (liftRename (ρ i)) (p i)
  have hcomp (z : ι → bSet β) (i : Fin K) : (z ∘ common) ∘ ρ i = z ∘ a i := by
    funext j
    change z (a (e.symm (e ⟨i, j⟩)).1 (e.symm (e ⟨i, j⟩)).2) = z (a i j)
    rw [e.symm_apply_apply ⟨i, j⟩]
  have hq (E : Code β) (z : ι → bSet β) (y : bSet β) (i : Fin K) :
      formulaTruth E (q i) (Fin.snoc (α := fun _ => bSet β) (z ∘ common) y) =
        formulaTruth E (p i) (Fin.snoc (α := fun _ => bSet β) (z ∘ a i) y) := by
    dsimp only [q]
    rw [formulaRename_truth, snoc_liftRename, hcomp]
  have hsource : Δ ≤ formulaTruth C (ex (finiteConj K q)) (v ∘ common) := by
    rw [ex_truth]
    apply le_iSup_of_le x
    apply le_inf hx
    rw [finiteConj_truth]
    apply le_iInf; intro i
    rw [hq]
    exact hp i
  have htarget : Δ ≤ formulaTruth D (ex (finiteConj K q)) (w ∘ common) :=
    ((le_inf hΔ hsource).trans_eq (h m (ex (finiteConj K q)) common)).trans inf_le_right
  simpa only [ex_truth, finiteConj_truth, hq] using htarget

/-- Every finite part of the complete Boolean type transfers. Each source truth
value is decided only locally; no two-valuedness assumption is made. -/
theorem finite_complete_type_realizable (C D : Code β) {ι : Type*} (v w : ι → bSet β) {Γ : β}
    (h : Preserves C D v w Γ) {K : ℕ}
    (n : Fin K → ℕ) (p : Fin K → FormulaTree) (a : (i : Fin K) → Fin (n i) → ι)
    (x : bSet β) (hx : Γ ≤ x ∈ᴮ C.domain) :
    Γ ≤ ⨆ y : bSet β, (y ∈ᴮ D.domain) ⊓
      ⨅ i, _root_.biimp
        (formulaTruth C (p i) (Fin.snoc (α := fun _ => bSet β) (v ∘ a i) x))
        (formulaTruth D (p i) (Fin.snoc (α := fun _ => bSet β) (w ∘ a i) y)) := by
  classical
  let b : Fin K → β := fun i =>
    formulaTruth C (p i) (Fin.snoc (α := fun _ => bSet β) (v ∘ a i) x)
  apply FiniteCheck.le_of_locally_le
  intro Λ hΛ hΛΓ
  obtain ⟨Δ, hΔ, hΔΛ, hd⟩ := FiniteCheck.exists_finite_decision b hΛ
  let q : Fin K → FormulaTree := fun i => if Δ ≤ b i then p i else neg (p i)
  have hq : ∀ i, Δ ≤ formulaTruth C (q i) (Fin.snoc (α := fun _ => bSet β) (v ∘ a i) x) := by
    intro i
    by_cases hi : Δ ≤ b i
    · simpa only [q, if_pos hi] using hi
    · simpa only [q, if_neg hi, neg_truth] using (hd i).resolve_left hi
  have hr := finite_type_realizable C D v w h (hΔΛ.trans hΛΓ) n q a x
    ((hΔΛ.trans hΛΓ).trans hx) hq
  refine ⟨Δ, hΔ, hΔΛ, ?_⟩
  apply (le_inf le_rfl hr).trans
  rw [inf_iSup_eq]
  apply iSup_le; intro y
  apply le_iSup_of_le y
  apply le_inf (inf_le_right.trans inf_le_left)
  apply le_iInf; intro i
  have ht : Δ ⊓ ((y ∈ᴮ D.domain) ⊓
      ⨅ j, formulaTruth D (q j) (Fin.snoc (α := fun _ => bSet β) (w ∘ a j) y)) ≤
        formulaTruth D (q i) (Fin.snoc (α := fun _ => bSet β) (w ∘ a i) y) :=
    inf_le_right.trans (inf_le_right.trans (iInf_le _ i))
  by_cases hi : Δ ≤ b i
  · simp only [q, if_pos hi] at ht
    exact le_inf (ht.trans le_sup_right) ((inf_le_left.trans hi).trans le_sup_right)
  · simp only [q, if_neg hi, neg_truth] at ht
    exact le_inf ((inf_le_left.trans ((hd i).resolve_left hi)).trans le_sup_left)
      (ht.trans le_sup_left)

end Scotts.Forcing.BooleanPartialElementarity
end Mod_Scotts_Forcing_BooleanPartialElementarity

section Mod_Scotts_Forcing_BooleanArithmeticFormulaConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Internally uniform arithmetic satisfaction for arbitrary Boolean structures.
Soundness and explicit small certificate existence are both proved; checked
syntax does not impose a checked-structure restriction. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticFormulaConstruction

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open ArithmeticTermConstruction ArithmeticFormulaValues ArithmeticFormulaCertificates
open ArithmeticFormulaSoundness ArithmeticFormulaConstruction
open AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck SatisfactionClauses
open TreeCertificateTruth FullTreeCertificateTruth Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
theorem equal_candidate (C : BooleanArithmeticTruth.Code β) (t s : TermTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ equalClause C.domain (BooleanArithmeticTermCandidate.certificate C)
      (termName t) (termName s) (check (domainP n)) (tupleGraph v) = Γ ⊓ BooleanArithmeticTruth.formulaTruth C (.equal t s) v := by
  apply bounded_exists_restricted; intro z
  exact restricted_and
    (BooleanArithmeticTermCandidate.candidate_value C t v z (fun i => inf_le_left.trans (hv i)) inf_le_right)
    (BooleanArithmeticTermCandidate.candidate_value C s v z (fun i => inf_le_left.trans (hv i)) inf_le_right)

private theorem equal_clause (C : BooleanArithmeticTruth.Code β)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ≤ ⨅ t : bSet β, ⨅ s : bSet β,
      imp (binaryB 6 t s ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
        (_root_.biimp (holdsValue (BooleanArithmeticFormulaCandidate.certificate C)
          (check (domainP n)) (binaryB 6 t s) (tupleGraph v))
          (equalClause C.domain (BooleanArithmeticTermCandidate.certificate C)
            t s (check (domainP n)) (tupleGraph v))) := by
  apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, q, Θ, hΘ, hΘΔ, hp, hq⟩ := ArithmeticFormulaCertificates.exists_local_equal t s hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have he := holds_restricted_congr (BooleanArithmeticFormulaCandidate.certificate C)
    (n := check (domainP n)) (g := tupleGraph v)
    (p := binaryB 6 t s) (q := formulaName (.equal p q)) bv_refl
    (pair_congr bv_refl (pair_congr hp hq)) bv_refl
  have he' := he.trans (BooleanArithmeticFormulaCandidate.candidate_holds C (.equal p q) v hvΘ)
  have hb := (restricted_extensional (equalClause_ext_left C.domain
    (BooleanArithmeticTermCandidate.certificate C) s (check (domainP n)) (tupleGraph v)) hp).trans
    (restricted_extensional (equalClause_ext_right C.domain
      (BooleanArithmeticTermCandidate.certificate C) (termName p) (check (domainP n)) (tupleGraph v)) hq)
  exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans ((hb.trans (equal_candidate C p q v hvΘ)).symm))⟩

private theorem imp_clause (C : BooleanArithmeticTruth.Code β)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ≤ ⨅ t : bSet β, ⨅ s : bSet β,
      imp (binaryB 7 t s ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
        (_root_.biimp (holdsValue (BooleanArithmeticFormulaCandidate.certificate C)
          (check (domainP n)) (binaryB 7 t s) (tupleGraph v))
          (imp (holdsValue (BooleanArithmeticFormulaCandidate.certificate C) (check (domainP n)) t (tupleGraph v))
            (holdsValue (BooleanArithmeticFormulaCandidate.certificate C) (check (domainP n)) s (tupleGraph v)))) := by
  apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, q, Θ, hΘ, hΘΔ, hp, hq⟩ := ArithmeticFormulaCertificates.exists_local_imp t s hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have he := holds_restricted_congr (BooleanArithmeticFormulaCandidate.certificate C)
    (n := check (domainP n)) (g := tupleGraph v)
    (p := binaryB 7 t s) (q := formulaName (.imp p q)) bv_refl
    (pair_congr bv_refl (pair_congr hp hq)) bv_refl
  have he' := he.trans (BooleanArithmeticFormulaCandidate.candidate_holds C (.imp p q) v hvΘ)
  have ht := (holds_restricted_congr (BooleanArithmeticFormulaCandidate.certificate C)
    (n := check (domainP n)) (g := tupleGraph v) bv_refl hp bv_refl).trans (BooleanArithmeticFormulaCandidate.candidate_holds C p v hvΘ)
  have hs := (holds_restricted_congr (BooleanArithmeticFormulaCandidate.certificate C)
    (n := check (domainP n)) (g := tupleGraph v) bv_refl hq bv_refl).trans (BooleanArithmeticFormulaCandidate.candidate_holds C q v hvΘ)
  exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans (restricted_imp ht hs).symm)⟩

private theorem all_clause (C : BooleanArithmeticTruth.Code β)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ≤ ⨅ t : bSet β, imp (allCode t ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
      (_root_.biimp (holdsValue (BooleanArithmeticFormulaCandidate.certificate C)
        (check (domainP n)) (allCode t) (tupleGraph v))
        (⨅ x : bSet β, imp (x ∈ᴮ C.domain) (⨆ m : bSet β, ⨆ w : bSet β,
          successorValue (check (domainP n)) m ⊓ (appendValue (check (domainP n)) (tupleGraph v) x w ⊓
            holdsValue (BooleanArithmeticFormulaCandidate.certificate C) m t w)))) := by
  apply le_iInf; intro t; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, Θ, hΘ, hΘΔ, hp⟩ := ArithmeticFormulaCertificates.exists_local_all t hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have he := holds_restricted_congr (BooleanArithmeticFormulaCandidate.certificate C)
    (n := check (domainP n)) (g := tupleGraph v) (p := allCode t) (q := formulaName (.all p))
    bv_refl (pair_congr bv_refl hp) bv_refl
  have he' := he.trans (BooleanArithmeticFormulaCandidate.candidate_holds C (.all p) v hvΘ)
  refine ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans ?_)⟩
  symm
  simp_rw [successor_append_holds]
  apply bounded_forall_restricted; intro x
  have hvx : ∀ i, Θ ⊓ (x ∈ᴮ C.domain) ≤ (Fin.snoc v x : Fin (n + 1) → bSet β) i ∈ᴮ C.domain := by
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simpa only [Fin.snoc_last] using (show Θ ⊓ (x ∈ᴮ C.domain) ≤ x ∈ᴮ C.domain from inf_le_right)
    · simpa only [Fin.snoc_castSucc] using inf_le_left.trans (hvΘ j)
  exact (holds_restricted_congr (BooleanArithmeticFormulaCandidate.certificate C)
    (le_top.trans (successor_domainP n)) (inf_le_left.trans hp) (le_top.trans (append_tupleGraph v x))).trans
      (BooleanArithmeticFormulaCandidate.candidate_holds C p (Fin.snoc v x) hvx)

theorem canonical_clauses (C : BooleanArithmeticTruth.Code β)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ≤ formulaClauses C.domain (BooleanArithmeticTermCandidate.certificate C)
      (name Scotts.Arithmetic.Satisfaction.allFormulaCodes) (BooleanArithmeticFormulaCandidate.certificate C)
      (check (domainP n)) (tupleGraph v) := by
  apply le_inf
  · apply le_sup_of_le_right
    apply le_compl_iff_disjoint_left.mpr
    apply disjoint_iff_inf_le.mpr
    have he := BooleanArithmeticFormulaCandidate.candidate_holds C .falsum v hv
    simpa only [BooleanArithmeticTruth.formulaTruth, formulaName, inf_bot_eq, inf_comm] using he.le
  · exact le_inf (equal_clause C v hv) (le_inf (imp_clause C v hv) (all_clause C v hv))

/-- Both certificate names are explicitly given small weighted sets; the recursion
is verified over every internally finite assignment graph. -/
theorem certificate_recursion (C : BooleanArithmeticTruth.Code β) :
    (⊤ : β) ≤ formulaRecursion C.domain C.zero C.one C.add C.mul
      (name Scotts.Arithmetic.TermEvaluation.allTermCodes) (name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
      (BooleanArithmeticTermCandidate.certificate C) (BooleanArithmeticFormulaCandidate.certificate C) := by
  apply le_inf (BooleanArithmeticTermConstruction.certificate_recursion C)
  apply le_inf catalogue_formulaClosed
  apply le_iInf; intro N; rw [← deduction]
  apply le_iInf; intro g; rw [← deduction]
  apply le_of_locally_le; intro Γ hΓ hle
  obtain ⟨k, Δ, hΔ, hΔΓ, hk⟩ := eq_check_of_mem_check hΓ
    (hle.trans (inf_le_left.trans inf_le_right))
  let n : ℕ := k.down
  have hN : Δ ≤ N =ᴮ check (domainP n) := bv_trans hk (le_top.trans (bv_symm (domainP_check_ofNat n)))
  have hf : Δ ≤ is_function (check (domainP n)) C.domain g :=
    (le_inf hN ((hΔΓ.trans (hle.trans inf_le_right)).trans
      (assignmentValue_le_is_function N C.domain g))).trans (B_ext_is_function_left _ _)
  let v := tupleValues n C.domain g hf
  have hg : Δ ≤ g =ᴮ tupleGraph v := tupleValues_graph n C.domain g hf
  have hc := canonical_clauses C v (tupleValues_mem n C.domain g hf)
  have hc' := bv_rw' hg (h_congr := clauses_ext_graph _ _ _ _ _) (H_new := hc)
  exact ⟨Δ, hΔ, hΔΓ, bv_rw' hN (h_congr := clauses_ext_length _ _ _ _ _) (H_new := hc')⟩

theorem satisfaction_sound (C : BooleanArithmeticTruth.Code β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ satisfaction C.domain C.zero C.one C.add C.mul
      (formulaName p) (check (domainP n)) (tupleGraph v) ≤ BooleanArithmeticTruth.formulaTruth C p v := by
  rw [satisfaction, inf_iSup_eq]
  apply iSup_le; intro T; rw [inf_iSup_eq]
  apply iSup_le; intro F; rw [inf_iSup_eq]
  apply iSup_le; intro E; rw [inf_iSup_eq]
  apply iSup_le; intro S
  have he := BooleanArithmeticFormulaSoundness.recursion_formulaTruth C p T F E S v
    (Γ ⊓ (formulaRecursion C.domain C.zero C.one C.add C.mul T F E S ⊓
      ((formulaName p ∈ᴮ F) ⊓ holdsValue S (check (domainP n)) (formulaName p) (tupleGraph v))))
    (inf_le_right.trans inf_le_left) (fun i => inf_le_left.trans (hv i))
    (inf_le_right.trans (inf_le_right.trans inf_le_left))
  exact ((le_inf le_rfl (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq he).trans inf_le_right

theorem satisfaction_complete (C : BooleanArithmeticTruth.Code β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ BooleanArithmeticTruth.formulaTruth C p v ≤ satisfaction C.domain C.zero C.one
      C.add C.mul (formulaName p) (check (domainP n)) (tupleGraph v) := by
  apply le_iSup_of_le (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
  apply le_iSup_of_le (name Scotts.Arithmetic.Satisfaction.allFormulaCodes)
  apply le_iSup_of_le (BooleanArithmeticTermCandidate.certificate C)
  apply le_iSup_of_le (BooleanArithmeticFormulaCandidate.certificate C)
  apply le_inf (le_top.trans (certificate_recursion C))
  apply le_inf (le_top.trans (formulaName_mem_catalogue p))
  exact (BooleanArithmeticFormulaCandidate.candidate_holds C p v hv).ge.trans inf_le_right

theorem satisfaction_eq_formulaTruth (C : BooleanArithmeticTruth.Code β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ satisfaction C.domain C.zero C.one C.add C.mul
      (formulaName p) (check (domainP n)) (tupleGraph v) = Γ ⊓ BooleanArithmeticTruth.formulaTruth C p v :=
  le_antisymm (le_inf inf_le_left (satisfaction_sound C p v hv))
    (le_inf inf_le_left (satisfaction_complete C p v hv))

theorem satisfaction_ext_code (D z₀ z₁ plus times N g : bSet β) :
    B_ext (fun p => satisfaction D z₀ z₁ plus times p N g) := by
  unfold satisfaction holdsValue
  exact B_ext_iSup (h := fun T => B_ext_iSup (h := fun F => B_ext_iSup (h := fun E =>
    B_ext_iSup (h := fun S => B_ext_inf B_ext_const
      (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)))))

/-- The original literal set-theoretic satisfaction formula computes the full
Boolean arithmetic semantics, including quantifiers over mixed names. -/
theorem satisfactionFormula_eq_formulaTruth (C : BooleanArithmeticTruth.Code β) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (name p.code)
        (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero
          (.cons C.domain .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
      Γ ⊓ BooleanArithmeticTruth.formulaTruth C p v := by
  rw [ArithmeticFormulaValues.satisfactionFormula_realize]
  exact (restricted_extensional (satisfaction_ext_code _ _ _ _ _ _ _)
    (le_top.trans (bv_symm (formulaName_code p)))).trans (satisfaction_eq_formulaTruth C p v hv)

end Scotts.Forcing.BooleanArithmeticFormulaConstruction
end Mod_Scotts_Forcing_BooleanArithmeticFormulaConstruction

section Mod_Scotts_Forcing_InternalUltrapowerTruthSets
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Coordinate truth sets and the witness sequence for the quantified step of
Łoś. The witnesses are genuine Boolean names, chosen by the maximum principle. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerTruthSets

open ArithmeticOperations InternalUltrapowerRelations InternalUltrapowerOperations
open InternalUltrapowerCode InternalUltrapowerTerms InternalUltrapowerCoordinates
open BooleanArithmeticTruth BooleanArithmeticSemantics BooleanArithmeticCongruence
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def fiber (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) (m : ℕ) : β :=
  formulaTruth canonical p (fun i => coordinate (v i) m)

noncomputable def formulaSet (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) : bSet β :=
  truthName (fiber p v)

theorem formulaSet_subset (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    (⊤ : β) ≤ formulaSet p v ⊆ᴮ omega := truthName_subset _

theorem mem_formulaSet (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) (m : ℕ) :
    numeral m ∈ᴮ formulaSet p v = fiber p v m := numeral_mem_truthName _ _

theorem truthName_mono {a b : ℕ → β} {Γ : β} (he : ∀ n, Γ ⊓ a n ≤ b n) :
    Γ ≤ truthName a ⊆ᴮ truthName b := by
  rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
  rw [mem_unfold, inf_iSup_eq]; apply iSup_le; intro i
  have hn : Γ ⊓ ((truthName a).bval i ⊓ (x =ᴮ (truthName a).func i)) ≤
      numeral i.down ∈ᴮ truthName b := by
    rw [numeral_mem_truthName]
    exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (he i.down)
  exact subst_congr_mem_left' (bv_symm (inf_le_right.trans inf_le_right)) hn

theorem agreement_coordinate {f g : bSet β} {Γ : β}
    (hf : Γ ≤ is_function omega omega f) (hg : Γ ≤ is_function omega omega g) (m : ℕ) :
    Γ ⊓ (numeral m ∈ᴮ agreement f g) = Γ ⊓ (coordinate f m =ᴮ coordinate g m) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    rw [mem_agreement]
    apply (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
    rw [pointAgreement, inf_iSup_eq]; apply iSup_le; intro k
    have hkf : Γ ⊓ ((k ∈ᴮ omega) ⊓ ((pair (numeral m) k ∈ᴮ f) ⊓ (pair (numeral m) k ∈ᴮ g))) ≤
        coordinate f m =ᴮ k :=
      at_eq (inf_le_left.trans hf) (inf_le_right.trans (inf_le_right.trans inf_le_left))
    have hkg : Γ ⊓ ((k ∈ᴮ omega) ⊓ ((pair (numeral m) k ∈ᴮ f) ⊓ (pair (numeral m) k ∈ᴮ g))) ≤
        coordinate g m =ᴮ k :=
      at_eq (inf_le_left.trans hg) (inf_le_right.trans (inf_le_right.trans inf_le_right))
    exact bv_trans hkf (bv_symm hkg)
  · apply le_inf inf_le_left
    rw [mem_agreement]
    apply le_inf (le_top.trans (numeral_mem_omega m))
    apply le_iSup_of_le (coordinate f m)
    apply le_inf (inf_le_left.trans (at_mem hf m))
    exact le_inf (inf_le_left.trans (at_entry hf m))
      (subst_congr_mem_left' (pair_congr bv_refl (bv_symm inf_le_right))
        (inf_le_left.trans (at_entry hg m)))

theorem atomic_formulaSet {t s : TermTree} {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ is_function omega omega (v i)) :
    Γ ≤ formulaSet (.equal t s) v =ᴮ agreement (termSequence t v) (termSequence s v) := by
  apply omega_subset_ext (le_top.trans (formulaSet_subset _ _)) (le_top.trans (agreement_subset _ _))
  intro m
  rw [mem_formulaSet]
  exact (equality_value (at_mem (termSequence_function t v hv) m)
    (termSequence_value t v hv m) (termSequence_value s v hv m)).trans
      (agreement_coordinate (termSequence_function t v hv) (termSequence_function s v hv) m).symm

theorem falsum_formulaSet {n : ℕ} (v : Fin n → bSet β) :
    (⊤ : β) ≤ formulaSet .falsum v =ᴮ ∅ := by
  apply subset_ext
  · rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
    rw [mem_unfold, inf_iSup_eq]; apply iSup_le; intro i
    change (⊤ : β) ⊓ (⊥ ⊓ _) ≤ _
    simp only [bot_inf_eq, inf_bot_eq, bot_le]
  · exact empty_subset

theorem imp_formulaSet (p q : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    (⊤ : β) ≤ formulaSet (.imp p q) v =ᴮ
      InternalUltrafilterLogic.implicationSet (formulaSet p v) (formulaSet q v) :=
  truthName_implication _ _

theorem bounded_forall_witness (P : bSet β → β) (hP : B_ext P) :
    ∃ x : bSet β, (⊤ : β) ≤ x ∈ᴮ omega ∧
      P x = ⨅ y : bSet β, imp (y ∈ᴮ omega) (P y) := by
  let a : β := ⨅ y : bSet β, imp (y ∈ᴮ omega) (P y)
  have hex : (⊤ : β) ≤ ⨆ x : bSet β, (x ∈ᴮ omega) ⊓ imp (P x) a := by
    have hyes : a ≤ ⨆ x : bSet β, (x ∈ᴮ omega) ⊓ imp (P x) a :=
      le_iSup_of_le (numeral 0) (le_inf (le_top.trans (numeral_mem_omega 0)) le_sup_right)
    have hno : aᶜ ≤ ⨆ x : bSet β, (x ∈ᴮ omega) ⊓ imp (P x) a := by
      change (⨅ y : bSet β, imp (y ∈ᴮ omega) (P y))ᶜ ≤ _
      rw [compl_iInf]; apply iSup_le; intro x
      apply le_iSup_of_le x
      simp only [imp, compl_sup, compl_compl]
      exact le_inf inf_le_left (inf_le_right.trans le_sup_left)
    exact (show (⊤ : β) = a ⊔ aᶜ from (show a ⊔ aᶜ = ⊤ from sup_compl_eq_top).symm).le.trans (sup_le hyes hno)
  obtain ⟨x, hx⟩ := exists_convert hex
    (B_ext_inf B_ext_mem_left (B_ext_imp (h₁ := hP) (h₂ := B_ext_const)))
  have hmem := hx.trans inf_le_left
  refine ⟨x, hmem, le_antisymm ?_ ?_⟩
  · exact (le_inf (le_top.trans (hx.trans inf_le_right)) le_rfl).trans bv_imp_elim
  · exact (le_inf (iInf_le _ x) (le_top.trans hmem)).trans bv_imp_elim

theorem coordinate_snoc {n : ℕ} (v : Fin n → bSet β) (f : bSet β) (m : ℕ) :
    (fun i : Fin (n + 1) => coordinate (Fin.snoc (α := fun _ => bSet β) v f i) m) = Fin.snoc (fun i => coordinate (v i) m) (coordinate f m) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]

/-- A single internal sequence attains every coordinate's bounded universal
truth value. This is the counterexample choice needed in the universal case. -/
theorem all_witness (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    ∃ f : bSet β, (⊤ : β) ≤ is_function omega omega f ∧
      ∀ m, fiber p (Fin.snoc v f) m = fiber (.all p) v m := by
  have hw (m : ℕ) := bounded_forall_witness
    (fun x => formulaTruth canonical p (Fin.snoc (fun i => coordinate (v i) m) x))
    (formula_last_ext canonical p _)
  choose w hwmem hweq using hw
  let f := InternalSequenceChoice.sequenceName w
  refine ⟨f, InternalSequenceChoice.sequenceName_function hwmem, ?_⟩
  intro m
  unfold fiber
  rw [coordinate_snoc]
  have he := formula_congr canonical p
    (Fin.snoc (fun i => coordinate (v i) m) (coordinate f m))
    (Fin.snoc (fun i => coordinate (v i) m) (w m)) (Γ := ⊤) (by
      intro i; refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [Fin.snoc_last] using sequenceName_at hwmem m
      · simp only [Fin.snoc_castSucc]; exact bv_refl)
  simpa only [top_inf_eq, formulaTruth, canonical] using he.trans (congrArg (fun x : β => ⊤ ⊓ x) (hweq m))

theorem all_subset_instance (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {f : bSet β} {Γ : β}
    (hf : Γ ≤ is_function omega omega f) :
    Γ ≤ formulaSet (.all p) v ⊆ᴮ formulaSet p (Fin.snoc v f) := by
  apply truthName_mono
  intro m
  unfold fiber
  rw [coordinate_snoc]
  exact (le_inf (inf_le_right.trans (iInf_le _ (coordinate f m)))
    (inf_le_left.trans (at_mem hf m))).trans bv_imp_elim

end Scotts.Forcing.InternalUltrapowerTruthSets
end Mod_Scotts_Forcing_InternalUltrapowerTruthSets

section Mod_Scotts_Forcing_HereditaryModelTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Direct semantics for the genuine membership-only syntax in the hereditary
Boolean structure, with its checked connection to native first-order truth. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryBooleanModel

set_option backward.isDefEq.respectTransparency false

open PureBooleanSyntax

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def truth : ∀ {n}, Formula n → (Fin n → Carrier β) → β
  | _, .falsum, _ => ⊥
  | _, .equal i j, v => (v i).val =ᴮ (v j).val
  | _, .mem i j, v => (v i).val ∈ᴮ (v j).val
  | _, .imp p q, v => imp (truth p v) (truth q v)
  | _, .all p, v => ⨅ x, truth p (Fin.cons x v)

@[simp] theorem truth_neg {n} (p : Formula n) (v : Fin n → Carrier β) :
    truth p.neg v = (truth p v)ᶜ := by simp [Formula.neg, truth, imp]

@[simp] theorem truth_conj {n} (p q : Formula n) (v : Fin n → Carrier β) :
    truth (p.conj q) v = truth p v ⊓ truth q v := by
  simp [Formula.conj, truth, imp]

@[simp] theorem truth_disj {n} (p q : Formula n) (v : Fin n → Carrier β) :
    truth (p.disj q) v = truth p v ⊔ truth q v := by
  simp [Formula.disj, truth, imp]

@[simp] theorem truth_iff {n} (p q : Formula n) (v : Fin n → Carrier β) :
    truth (p.iff q) v = (truth p v ⇔ truth q v) := by
  simp [Formula.iff, truth, _root_.biimp]

@[simp] theorem truth_ex {n} (p : Formula (n + 1)) (v : Fin n → Carrier β) :
    truth p.ex v = ⨆ x, truth p (Fin.cons x v) := by
  simp [Formula.ex, truth, compl_iInf]

theorem truth_rename : ∀ {n} (p : Formula n) {m} (f : Fin n → Fin m)
    (v : Fin m → Carrier β), truth (p.rename f) v = truth p (v ∘ f)
  | _, .falsum, _, _, _ => rfl
  | _, .equal _ _, _, _, _ => rfl
  | _, .mem _ _, _, _, _ => rfl
  | _, .imp p q, _, f, v => by simp only [Formula.rename, truth, truth_rename]
  | _, .all p, _, f, v => by
    simp only [Formula.rename, truth, truth_rename]
    apply iInf_congr; intro x
    congr 1
    funext i
    refine Fin.cases rfl (fun j => ?_) i
    rfl

theorem native_truth : ∀ {n} (p : Formula n) (v : DVec (Carrier β) n),
    boolean_realize_bounded_formula (S := model β) v (native p) .nil =
      truth p (fun i => v.nth i.val i.isLt)
  | _, .falsum, _ => rfl
  | _, .equal _ _, _ => rfl
  | _, .mem _ _, _ => rfl
  | _, .imp p q, v => by
      change imp (boolean_realize_bounded_formula (S := model β) v (native p) .nil)
        (boolean_realize_bounded_formula (S := model β) v (native q) .nil) = _
      rw [native_truth p v, native_truth q v]
      rfl
  | _, .all p, v => by
      change (⨅ x : Carrier β, boolean_realize_bounded_formula (S := model β)
        (.cons x v) (native p) .nil) = _
      simp only [truth]
      apply iInf_congr; intro x
      erw [native_truth]
      congr 1
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      rfl

theorem sentence_truth (p : Formula 0) :
    boolean_realize_sentence (model β) (native p) = truth p Fin.elim0 := by
  rw [boolean_realize_sentence, native_truth]
  congr 1

theorem close_truth {n} (p : Formula n)
    (h : ∀ v : Fin n → Carrier β, (⊤ : β) ≤ truth p v) :
    (⊤ : β) ≤ truth (PureZFTheory.close p) Fin.elim0 := by
  induction n with
  | zero => exact h Fin.elim0
  | succ n ih =>
      apply ih (.all p)
      intro v
      exact le_iInf (fun x => h (Fin.cons x v))

def vector {α : Type 1} : ∀ {n}, (Fin n → α) → DVec α n
  | 0, _ => .nil
  | _ + 1, v => .cons (v 0) (vector (fun i => v i.succ))

@[simp] theorem vector_nth {α : Type 1} : ∀ {n} (v : Fin n → α) (i : Fin n),
    (vector v).nth i.val i.isLt = v i
  | 0, _, i => Fin.elim0 i
  | _ + 1, v, i => by
      refine Fin.cases rfl (fun j => ?_) i
      exact vector_nth (fun k => v k.succ) j

theorem truth_eq_relative {n} (p : Formula n) (v : Fin n → Carrier β) :
    truth p v = HereditaryRelativization.value p (fun i => (v i).val) := by
  have h := (native_truth p (vector v)).symm.trans (native_realize p (vector v))
  rw [HereditaryRelativization.relativize_realize] at h
  simpa only [DVec.map_nth, vector_nth] using h

end Scotts.Forcing.HereditaryBooleanModel
end Mod_Scotts_Forcing_HereditaryModelTruth

section Mod_Scotts_Cohen_BooleanCategoryIdeal
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! The Boolean category ideal over countable coordinate bases. The supremum
over possible bases is attained at one actual countable base, by the ccc and
countable unions of coordinate sets. This proves the countable-union law with
all real-name and genericity quantifiers still in the Boolean semantics. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {I : Type}

abbrev CountableCoordinateBase (I : Type) := {s : Set I // s.Countable}

noncomputable def categoryNullValue (E : bSet (Algebra I) → Algebra I) : Algebra I :=
  ⨆ s : CountableCoordinateBase I, nullOverValue (coordinateHom s.val) E

theorem nullOverValue_le_categoryNullValue (s : Set I) (hs : s.Countable)
    (E : bSet (Algebra I) → Algebra I) :
    nullOverValue (coordinateHom s) E ≤ categoryNullValue E :=
  le_iSup (fun t : CountableCoordinateBase I => nullOverValue (coordinateHom t.val) E) ⟨s, hs⟩

theorem categoryNullValue_antitone {E F : bSet (Algebra I) → Algebra I}
    (h : ∀ r, E r ≤ F r) : categoryNullValue F ≤ categoryNullValue E :=
  iSup_mono fun s => nullOverValue_antitone (coordinateHom s.val) h

/-- A single actual ground coordinate set witnesses the entire Boolean
nullity value, including when that value is neither bottom nor top. -/
theorem exists_base_categoryNullValue (E : bSet (Algebra I) → Algebra I) :
    ∃ s : Set I, s.Countable ∧ categoryNullValue E = nullOverValue (coordinateHom s) E := by
  classical
  obtain ⟨B, hB, hsup⟩ := exists_countable_iSup_eq (ccc I)
    (fun s : CountableCoordinateBase I => nullOverValue (coordinateHom s.val) E)
  let t : Set I := ⋃ s ∈ B, s.val
  have ht : t.Countable := hB.biUnion fun s _ => s.property
  refine ⟨t, ht, le_antisymm ?_ (nullOverValue_le_categoryNullValue t ht E)⟩
  change (⨆ s : CountableCoordinateBase I, nullOverValue (coordinateHom s.val) E) ≤ _
  rw [← hsup]
  apply iSup_le
  intro s
  apply iSup_le
  intro hs
  apply nullOverValue_coordinate_mono
  intro i hi
  exact Set.mem_iUnion.mpr ⟨s, Set.mem_iUnion.mpr ⟨hs, hi⟩⟩

/-- The same countable coordinate base can witness any countable family of
nullity values. This is stronger than merely combining top-valued instances. -/
theorem exists_common_base_categoryNullValue {K : Type*} [Countable K]
    (E : K → bSet (Algebra I) → Algebra I) :
    ∃ s : Set I, s.Countable ∧ ∀ k,
      categoryNullValue (E k) = nullOverValue (coordinateHom s) (E k) := by
  classical
  choose s hs hE using fun k => exists_base_categoryNullValue (E k)
  let t := ⋃ k, s k
  refine ⟨t, Set.countable_iUnion hs, fun k => le_antisymm ?_ ?_⟩
  · rw [hE k]
    exact nullOverValue_coordinate_mono (Set.subset_iUnion s k) (E k)
  · exact nullOverValue_le_categoryNullValue t (Set.countable_iUnion hs) (E k)

theorem categoryNullValue_iSup {K : Type*} [Countable K]
    (E : K → bSet (Algebra I) → Algebra I) :
    categoryNullValue (fun r => ⨆ k, E k r) = ⨅ k, categoryNullValue (E k) := by
  apply le_antisymm
  · exact le_iInf fun k => categoryNullValue_antitone (fun r => le_iSup (fun k => E k r) k)
  · obtain ⟨s, hs, hE⟩ := exists_common_base_categoryNullValue E
    simp_rw [hE]
    rw [← nullOverValue_iSup]
    exact nullOverValue_le_categoryNullValue s hs _

theorem categoryNullValue_bot : categoryNullValue (I := I) (fun _ => ⊥) = ⊤ := by
  apply top_unique
  apply le_trans _ (nullOverValue_le_categoryNullValue ∅ Set.countable_empty _)
  apply (le_nullOverValue_iff _ _ _).mpr
  intro r
  rw [compl_bot]
  exact le_top

theorem categoryNullValue_pattern_eq_bot [Uncountable I] (q : Condition ℕ) :
    categoryNullValue (I := I) (fun r => bitPattern (nameBits r) q) = ⊥ := by
  apply le_antisymm _ bot_le
  apply iSup_le
  intro s
  exact (nullOverValue_pattern_eq_bot s.val s.property q).le

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanCategoryIdeal


