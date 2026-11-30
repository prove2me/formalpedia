-- Prove2me | Definitions.hex_02.hex_9c.Def_definable_saturated_scotts_32
-- name    : definable_saturated_scotts_32
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:16:49.393137+00:00
-- url     : https://prove2.me/theorems/029c45df-0db0-59df-9ca0-c4a5941e7471
-- title:
--   Definable saturated arithmetic: forcing and category library (part 32)
-- statement:
--   Part 32 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.RelativeConjugacyCompletion, Scotts.Cohen.RelativeConjugacyValidity, Scotts.Cohen.RelativeCosetTreeData, Scotts.Cohen.RelativeEmptyIntertwiner, Scotts.Cohen.RelativeIntertwinerTupleAssembly, Scotts.Cohen.CollapsedStateLimits, Scotts.Cohen.RelativeSparseStep, Scotts.Forcing.BooleanArithmeticConnectives, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_57.hex_eb.Def_definable_saturated_scotts_31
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

section Mod_Scotts_Cohen_RelativeConjugacyCompletion
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Actual relative conjugacy from captured local partial maps

The labels are arbitrary Boolean values, without a choice of syntactic name
codes. Agreement with labelled partial maps, dense local intertwining on their
validity regions, and coordinate capture imply conjugacy on the retained left
condition. The proof proceeds through coordinate bits and product rectangles;
no global grounding of the labelled chain is used.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeConjugacyCompletion

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductRelativeAutomorphisms
open RelativeConjugacyKernels

universe v w
variable {I : Type} {J : Type v} {K : Type w}

local instance collapseTopology :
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

/-- Equality of product values can be checked on left cuts that are dense
below the retained left condition. -/
theorem cut_eq_of_locally_eq (a : 𝔹_collapse.{0}) (b c : CollapseCohen.Algebra I)
    (h : ∀ d : 𝔹_collapse.{0}, ⊥ < d → d ≤ a →
      ∃ e : 𝔹_collapse.{0}, ⊥ < e ∧ e ≤ d ∧
        CollapseCohen.collapseEmbedding I e ⊓ b =
          CollapseCohen.collapseEmbedding I e ⊓ c) :
    CollapseCohen.collapseEmbedding I a ⊓ b =
      CollapseCohen.collapseEmbedding I a ⊓ c := by
  let T := {e : 𝔹_collapse.{0} // e ≤ a ∧
    CollapseCohen.collapseEmbedding I e ⊓ b = CollapseCohen.collapseEmbedding I e ⊓ c}
  have hcover : a ≤ ⨆ e : T, e.val := by
    apply FiniteCheck.le_of_locally_le
    intro d hd hda
    obtain ⟨e, he, hed, heq⟩ := h d hd hda
    exact ⟨e, he, hed, le_iSup_of_le ⟨e, hed.trans hda, heq⟩ le_rfl⟩
  apply cut_eq_of_cover a (fun e : T => e.val) hcover b c
  intro e
  simpa only [inf_eq_right.mpr e.property.1] using e.property.2

/-- A full relative map agreeing with a locally certified partial map
intertwines on that entire partial factor, on the same retained condition. -/
theorem intertwines_of_good (g h : J → RelativeGroup I) (Φ : RelativeGroup I)
    (p : CoordinatePartialAuto I) (a : 𝔹_collapse.{0}) (hp : Good g h p a)
    (hΦ : ∀ b : coordinateFactor p.coordinates,
      CollapseCohen.collapseEmbedding I a ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
    (j : J) (b : coordinateFactor p.coordinates) :
    CollapseCohen.collapseEmbedding I a ⊓
        Φ.val ((g j).val (CollapseCohen.cohenEmbedding I b.val)) =
      CollapseCohen.collapseEmbedding I a ⊓
        (h j).val (Φ.val (CollapseCohen.cohenEmbedding I b.val)) := by
  obtain ⟨q, rfl⟩ := hp
  calc
    _ = CollapseCohen.collapseEmbedding I a ⊓
        Φ.val (CollapseCohen.cohenEmbedding I (q.gAction j b).val) :=
      GenericRequirement.apply_relative_cut Φ a (q.g_read j b)
    _ = CollapseCohen.collapseEmbedding I a ⊓
        CollapseCohen.cohenEmbedding I (q.iso (q.gAction j b)).val := hΦ (q.gAction j b)
    _ = CollapseCohen.collapseEmbedding I a ⊓
        CollapseCohen.cohenEmbedding I (q.hAction j (q.iso b)).val := by rw [q.intertwines]
    _ = CollapseCohen.collapseEmbedding I a ⊓
        (h j).val (CollapseCohen.cohenEmbedding I (q.iso b).val) := (q.h_read j (q.iso b)).symm
    _ = _ := (GenericRequirement.apply_relative_cut (h j) a (hΦ b)).symm

section Capture

variable (g h : J → RelativeGroup I) (Φ : RelativeGroup I) (Γ : 𝔹_collapse.{0})
  (w : K → CoordinatePartialAuto I → 𝔹_collapse.{0})
  (hagree : ∀ k p (b : coordinateFactor p.coordinates),
    CollapseCohen.collapseEmbedding I (w k p) ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
      CollapseCohen.collapseEmbedding I (w k p) ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
  (hvalid : ∀ k p, Γ ⊓ w k p ≤ validityValue g h p)
  (hcapture : ∀ x : I,
    Γ ≤ ⨆ k, ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k p.val)

include hagree hvalid hcapture

/-- Local validity and capture yield intertwining on each actual Cohen bit. -/
theorem intertwines_bit_of_capture (j : J) (x : I) :
    CollapseCohen.collapseEmbedding I Γ ⊓
        Φ.val ((g j).val (CollapseCohen.cohenEmbedding I (coordinateBit x))) =
      CollapseCohen.collapseEmbedding I Γ ⊓
        (h j).val (Φ.val (CollapseCohen.cohenEmbedding I (coordinateBit x))) := by
  let T := Σ _k : K, {p : CoordinatePartialAuto I // x ∈ p.coordinates}
  have hcover : Γ ≤ ⨆ t : T, w t.1 t.2.val := by
    simpa only [T, iSup_sigma] using hcapture x
  apply cut_eq_of_cover Γ (fun t : T => w t.1 t.2.val) hcover
  intro t
  apply cut_eq_of_locally_eq
  intro a ha hle
  obtain ⟨d, hd, hda, hgood⟩ := refine_validity g h t.2.val ha (hle.trans (hvalid t.1 t.2.val))
  refine ⟨d, hd, hda, ?_⟩
  exact intertwines_of_good g h Φ t.2.val d hgood
    (fun b => GenericRequirement.restrict_relative_cut
      (hda.trans (hle.trans inf_le_right)) (hagree t.1 t.2.val b)) j
    ⟨coordinateBit x, coordinateBit_supported t.2.property⟩

/-- Complete joins of supported cylinders extend captured-bit intertwining
to every value of the old Cohen factor. -/
theorem intertwines_cohen_of_capture (j : J) (b : Algebra I) :
    CollapseCohen.collapseEmbedding I Γ ⊓
        Φ.val ((g j).val (CollapseCohen.cohenEmbedding I b)) =
      CollapseCohen.collapseEmbedding I Γ ⊓
        (h j).val (Φ.val (CollapseCohen.cohenEmbedding I b)) := by
  let f := (CompleteLatticeHom.OrderIso.toCompleteLatticeHom Φ.val).comp
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom (g j).val).comp
      (CollapseCohen.cohenEmbedding I))
  let e := (CompleteLatticeHom.OrderIso.toCompleteLatticeHom (h j).val).comp
    ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom Φ.val).comp
      (CollapseCohen.cohenEmbedding I))
  apply RelativeCoordinateLimits.cut_eq_on_coordinateFactor_of_bits f e
    (CollapseCohen.collapseEmbedding I Γ) Set.univ
    (fun x _ => intertwines_bit_of_capture g h Φ Γ w hagree hvalid hcapture j x)
    ⟨b, ?_⟩
  exact fun x y hxy => by
    have heq : x = y := Set.ext (fun i => hxy i (Set.mem_univ i))
    subst y
    rfl

/-- The two full product actions agree on the retained condition. Arbitrary
product values are joins of rectangles, and both actions fix the left factor. -/
theorem intertwines_of_capture (j : J) (z : CollapseCohen.Algebra I) :
    CollapseCohen.collapseEmbedding I Γ ⊓ Φ.val ((g j).val z) =
      CollapseCohen.collapseEmbedding I Γ ⊓ (h j).val (Φ.val z) := by
  conv_lhs => rw [ProductAlgebra.eq_iSup_rectangles z]
  conv_rhs => rw [ProductAlgebra.eq_iSup_rectangles z]
  simp only [map_iSup, inf_iSup_eq]
  apply iSup_congr
  intro p
  change CollapseCohen.collapseEmbedding I Γ ⊓
      Φ.val ((g j).val (CollapseCohen.collapseEmbedding I p.val.1 ⊓
        CollapseCohen.cohenEmbedding I p.val.2)) =
    CollapseCohen.collapseEmbedding I Γ ⊓
      (h j).val (Φ.val (CollapseCohen.collapseEmbedding I p.val.1 ⊓
        CollapseCohen.cohenEmbedding I p.val.2))
  rw [map_inf, map_inf, map_inf, map_inf, (g j).property, Φ.property, (h j).property]
  have heq := intertwines_cohen_of_capture g h Φ Γ w hagree hvalid hcapture j p.val.2
  simpa only [inf_left_comm] using
    congrArg (fun b => CollapseCohen.collapseEmbedding I p.val.1 ⊓ b) heq

end Capture

/-- At top, local equality is actual equality of the composed relative
automorphisms, not merely equality on ground names or coordinate factors. -/
theorem composition_eq_of_capture (g h : J → RelativeGroup I) (Φ : RelativeGroup I)
    (w : K → CoordinatePartialAuto I → 𝔹_collapse.{0})
    (hagree : ∀ k p (b : coordinateFactor p.coordinates),
      CollapseCohen.collapseEmbedding I (w k p) ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I (w k p) ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
    (hvalid : ∀ k p, w k p ≤ validityValue g h p)
    (hcapture : ∀ x : I,
      (⊤ : 𝔹_collapse.{0}) ≤ ⨆ k, ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k p.val)
    (j : J) : Φ * g j = h j * Φ := by
  apply Subtype.ext
  apply DFunLike.ext
  intro z
  change Φ.val ((g j).val z) = (h j).val (Φ.val z)
  have heq := intertwines_of_capture g h Φ ⊤ w hagree
    (fun k p => by simpa only [top_inf_eq] using hvalid k p) hcapture j z
  simpa only [map_top, top_inf_eq] using heq

/-- The completed actual relative automorphism conjugates the tuples when
all coordinates are captured with top Boolean value. -/
theorem conjugates_of_capture (g h : J → RelativeGroup I) (Φ : RelativeGroup I)
    (w : K → CoordinatePartialAuto I → 𝔹_collapse.{0})
    (hagree : ∀ k p (b : coordinateFactor p.coordinates),
      CollapseCohen.collapseEmbedding I (w k p) ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I (w k p) ⊓ CollapseCohen.cohenEmbedding I (p.iso b).val)
    (hvalid : ∀ k p, w k p ≤ validityValue g h p)
    (hcapture : ∀ x : I,
      (⊤ : 𝔹_collapse.{0}) ≤ ⨆ k, ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates}, w k p.val)
    (j : J) : Φ * g j * Φ⁻¹ = h j := by
  rw [composition_eq_of_capture g h Φ w hagree hvalid hcapture j,
    mul_assoc, mul_inv_cancel, mul_one]

end Scotts.Cohen.RelativeConjugacyCompletion
end Mod_Scotts_Cohen_RelativeConjugacyCompletion

section Mod_Scotts_Cohen_RelativeConjugacyValidity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local validity of countable coherent conjugacy unions

Individual predecessors need only have dense local certificates. Countable
fusion first puts all of them, including the initial map, on one common
positive condition. The completed native partial-map union then has an
actual relative intertwiner certificate on that condition.
-/

open Flypitch collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeConjugacyValidity

open Scotts.Forcing ProductRelativeAutomorphisms RelativeConjugacyKernels

variable {I : Type} {J K : Type*} [LinearOrder K] [Countable K]

local instance :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable (g h : J → fixer (CollapseCohen.collapseEmbedding I))
variable (p₀ : CoordinatePartialAuto I) (p : K → CoordinatePartialAuto I)
variable (hbase : ∀ k, (p k).Extends p₀)
variable (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))

/-- A native coherent union has an actual certificate whenever all its
constituents have certificates on the same positive left condition. -/
theorem good_unionWithBase {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hgood₀ : Good g h p₀ a) (hgood : ∀ k, Good g h (p k) a) :
    Good g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) a := by
  classical
  have hfamily : ∀ k : WithBot K,
      Good g h (CoordinatePartialAuto.familyWithBase p₀ p k) a := by
    intro k
    cases k using WithBot.recBotCoe with
    | bot => exact hgood₀
    | coe k => exact hgood k
  choose q hq using hfamily
  let U := CoordinatePartialAuto.unionWithBase p₀ p hbase hmono
  have hqmono : ∀ ⦃i j : WithBot K⦄, i ≤ j →
      (q j).toCoordinatePartialAuto.Extends (q i).toCoordinatePartialAuto := by
    intro i j hij
    rw [hq j, hq i]
    exact CoordinatePartialAuto.familyWithBase_monotone p₀ p hbase hmono hij
  have hext (k : WithBot K) : U.Extends (q k).toCoordinatePartialAuto := by
    rw [hq k]
    cases k using WithBot.recBotCoe with
    | bot => exact CoordinatePartialAuto.unionWithBase_extends_base p₀ p hbase hmono
    | coe k => exact CoordinatePartialAuto.unionWithBase_extends p₀ p hbase hmono k
  have hcoords : U.coordinates = ⋃ k, (q k).coordinates := by
    change (⋃ k, (CoordinatePartialAuto.familyWithBase p₀ p k).coordinates) = _
    apply Set.iUnion_congr
    intro k
    exact (congrArg CoordinatePartialAuto.coordinates (hq k)).symm
  exact ⟨RelativeCoordinateIntertwiner.of_completed_union ha q hqmono U hext hcoords, rfl⟩

/-- Dense local certificates for the base and each predecessor fuse to a
local certificate for their exact completed native union. -/
theorem exists_good_union_refinement (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
    (hgood₀ : ∀ a : 𝔹_collapse.{0}, ⊥ < a → a ≤ Γ →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ Good g h p₀ d)
    (hgood : ∀ k (a : 𝔹_collapse.{0}), ⊥ < a → a ≤ Γ →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ Good g h (p k) d) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧
      Good g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) d := by
  let P : WithBot K → 𝔹_collapse.{0} → Prop :=
    fun k d => Good g h (CoordinatePartialAuto.familyWithBase p₀ p k) d
  have hPmono : ∀ k a d, d ≤ a → ⊥ < d → P k a → P k d := by
    intro k a d hda _ hg
    exact hg.restrict hda
  have hPdense : ∀ k a, ⊥ < a → a ≤ Γ →
      ∃ d, ⊥ < d ∧ d ≤ a ∧ P k d := by
    intro k a ha haΓ
    cases k using WithBot.recBotCoe with
    | bot => exact hgood₀ a ha haΓ
    | coe k => exact hgood k a ha haΓ
  obtain ⟨d, _, hd, hdΓ, hPd⟩ := LocalCertificateFusion.exists_common_refinement
    Flypitch.principalOpens_denseOmegaClosed P Γ hΓ hPmono hPdense
  exact ⟨d, hd, hdΓ, good_unionWithBase g h p₀ p hbase hmono hd
    (hPd ⊥) (fun k => hPd k)⟩

/-- Boolean validity of every predecessor yields a common positive local
certificate for the union below any positive condition on which they hold. -/
theorem refine_union_validity (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
    (hvalid₀ : Γ ≤ validityValue g h p₀)
    (hvalid : ∀ k, Γ ≤ validityValue g h (p k)) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧
      Good g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) d := by
  apply exists_good_union_refinement g h p₀ p hbase hmono Γ hΓ
  · intro a ha haΓ
    exact refine_validity g h p₀ ha (haΓ.trans hvalid₀)
  · intro k a ha haΓ
    exact refine_validity g h (p k) ha (haΓ.trans (hvalid k))

/-- Validity is closed under completed countable coherent predecessor
unions, including an empty predecessor family with its retained base. -/
theorem validity_unionWithBase (Γ : 𝔹_collapse.{0})
    (hvalid₀ : Γ ≤ validityValue g h p₀)
    (hvalid : ∀ k, Γ ≤ validityValue g h (p k)) :
    Γ ≤ validityValue g h (CoordinatePartialAuto.unionWithBase p₀ p hbase hmono) := by
  apply FiniteCheck.le_of_locally_le
  intro a ha haΓ
  obtain ⟨d, hd, hda, hgood⟩ := refine_union_validity g h p₀ p hbase hmono a ha
    (haΓ.trans hvalid₀) (fun k => haΓ.trans (hvalid k))
  exact ⟨d, hd, hda, hgood.le_validity⟩

end Scotts.Cohen.RelativeConjugacyValidity
end Mod_Scotts_Cohen_RelativeConjugacyValidity

section Mod_Scotts_Cohen_RelativeCosetTreeData
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The native catalogue for relative coset-tree nodes

Only the partial map and three row labels belong to a node's catalogue.
The actual relative actions and their local reading certificates remain
external parameters; they are not counted as native catalogue entries.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTree

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels

variable {I T : Type}

structure NodeData (I T : Type) where
  map : CoordinatePartialAuto I
  edge : Bool → T
  target : T

def NodeData.code (n : NodeData I T) : CoordinatePartialAuto I × ((T × T) × T) :=
  (n.map, ((n.edge false, n.edge true), n.target))

theorem NodeData.code_injective :
    Function.Injective (NodeData.code : NodeData I T → _) := by
  rintro ⟨p, e, t⟩ ⟨q, f, s⟩ h
  have hp : p = q := congrArg (fun c => c.1) h
  have ht : t = s := congrArg (fun c => c.2.2) h
  have hef : e false = f false := congrArg (fun c => c.2.1.1) h
  have het : e true = f true := congrArg (fun c => c.2.1.2) h
  have he : e = f := funext (fun b => by cases b <;> assumption)
  subst q
  subst f
  subst s
  rfl

theorem nodeBound [Uncountable I] (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hT : Cardinal.mk T ≤ Cardinal.continuum) :
    Cardinal.mk (NodeData I T) ≤ Cardinal.continuum :=
  (Cardinal.mk_le_of_injective NodeData.code_injective).trans
    (prod_cardinal_le_continuum (coordinatePartialAuto_cardinal_le_continuum hI)
      (prod_cardinal_le_continuum (prod_cardinal_le_continuum hT hT) hT))

variable {K : Type*}

/-- Unconditional algebraic requirements, retained even off the region on
which the predecessor partial map has local semantic validity. -/
def Algebraic (p : CoordinatePartialAuto I) (src tgt : K → T) (x : I)
    (n : NodeData I T) : Prop :=
  n.map.Extends p ∧ x ∈ n.map.coordinates ∧
    (∀ ε, n.edge ε ∉ Set.range src) ∧ n.target ∉ Set.range tgt

/-- A total fallback still extends the predecessor map and captures the
task. It only needs fresh row labels, without any semantic certificate. -/
theorem exists_algebraic [Uncountable I] [Countable K]
    (hfresh : ∀ s : Set T, s.Countable → ∃ t, t ∉ s)
    (p : CoordinatePartialAuto I) (src tgt : K → T) (x : I) :
    ∃ n : NodeData I T, Algebraic p src tgt x n := by
  obtain ⟨q, hqp, hxq⟩ := p.exists_extension_covering {x} (Set.countable_singleton x)
  obtain ⟨i, hi⟩ := hfresh (Set.range src) (Set.countable_range src)
  obtain ⟨j, hj⟩ := hfresh (Set.range tgt) (Set.countable_range tgt)
  exact ⟨⟨q, fun _ => i, j⟩, hqp, hxq (Set.mem_singleton x), fun _ => hi, hj⟩

local instance cosetTreeDataTopology : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Both children use the same map and target; their source rows have
opposite stabilizer membership on the retained condition. -/
def Certified (F : T → RelativeGroup I) (x : bSet (CollapseCohen.Algebra I))
    (n : NodeData I T) (d : 𝔹_collapse.{0}) : Prop :=
  (∀ ε, Good (fun _ : Unit => F (n.edge ε)) (fun _ : Unit => F n.target) n.map d) ∧
    d ≤ orbitEq (CollapseCohen.collapseEmbedding I) x (F (n.edge false)) 1 ∧
    d ⊓ orbitEq (CollapseCohen.collapseEmbedding I) x (F (n.edge true)) 1 = ⊥

theorem Certified.restrict {F : T → RelativeGroup I}
    {x : bSet (CollapseCohen.Algebra I)} {n : NodeData I T} {d e : 𝔹_collapse.{0}}
    (hn : Certified F x n d) (hed : e ≤ d) : Certified F x n e := by
  refine ⟨fun ε => (hn.1 ε).restrict hed, hed.trans hn.2.1, ?_⟩
  exact bot_unique ((inf_le_inf_right _ hed).trans hn.2.2.le)

theorem Certified.edge_injective {F : T → RelativeGroup I}
    {x : bSet (CollapseCohen.Algebra I)} {n : NodeData I T} {d : 𝔹_collapse.{0}}
    (hn : Certified F x n d) (hd : ⊥ < d) : Function.Injective n.edge := by
  have hne : n.edge false ≠ n.edge true := by
    intro h
    have hi := hn.2.1
    rw [h] at hi
    have hz := hn.2.2
    rw [inf_eq_left.mpr hi] at hz
    exact (ne_of_gt hd) hz
  intro ε δ heq
  cases ε <;> cases δ
  · rfl
  · exact (hne heq).elim
  · exact (hne heq.symm).elim
  · rfl

end Scotts.Cohen.RelativeCosetTree
end Mod_Scotts_Cohen_RelativeCosetTreeData

section Mod_Scotts_Cohen_RelativeEmptyIntertwiner
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The empty coordinate map is a local intertwiner for any two relative
tuples on every condition. This initializes conjugacy without an additional
compatibility or ambient-CH hypothesis. -/

namespace Scotts.Cohen

open Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms

variable {I X : Type} {J : Type*} [TopologicalSpace X] [Nonempty X]

theorem fixes_lifted_empty_factor (Q : leftFixer X (Set I))
    (b : coordinateFactor (∅ : Set I)) : Q.val (rightHom b.val) = rightHom b.val := by
  rcases eq_bot_or_top_of_empty_support b with hb | hb
  · rw [hb, map_bot, map_bot]
  · rw [hb, map_top, map_top]

def RelativeCoordinateIntertwiner.empty
    (g h : J → leftFixer X (Set I)) (a : RegularOpens X) :
    RelativeCoordinateIntertwiner g h a where
  toCoordinatePartialAuto := CoordinatePartialAuto.empty I
  gAction := fun _ => OrderIso.refl _
  hAction := fun _ => OrderIso.refl _
  g_read := fun j b => congrArg (fun z => leftHom a ⊓ z) (fixes_lifted_empty_factor (g j) b)
  h_read := fun j b => congrArg (fun z => leftHom a ⊓ z) (fixes_lifted_empty_factor (h j) b)
  intertwines := fun _ _ => rfl

namespace RelativeConjugacyKernels

local instance :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem good_empty (g h : J → RelativeGroup I) (a : collapse_algebra.𝔹_collapse.{0}) :
    Good g h (CoordinatePartialAuto.empty I) a :=
  ⟨RelativeCoordinateIntertwiner.empty g h a, rfl⟩

theorem validity_empty (g h : J → RelativeGroup I) :
    validityValue g h (CoordinatePartialAuto.empty I) = ⊤ :=
  top_unique (good_empty g h ⊤).le_validity

end RelativeConjugacyKernels
end Scotts.Cohen
end Mod_Scotts_Cohen_RelativeEmptyIntertwiner

section Mod_Scotts_Cohen_RelativeIntertwinerTupleAssembly
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Assembling local intertwiner tuples

Single-pair certificates on the same native partial map and exact same cut
assemble into a tuple certificate. Countable families of dense certificates
first need a common positive refinement. Thus countable Boolean validity is
the infimum of the single-pair validity values, without claiming a single
ground reading on that infimum.
-/

open collapse_algebra

namespace Scotts.Cohen.RelativeConjugacyKernels

open Scotts.Forcing ProductAlgebra ProductRelativeAutomorphisms

variable {I : Type} {J K : Type*}

local instance tupleAssemblyCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Restriction and reindexing of actual local certificates do not require
the row map to be injective. -/
theorem Good.reindex {g h : J → RelativeGroup I} {p : CoordinatePartialAuto I}
    {a : 𝔹_collapse.{0}} (hp : Good g h p a) (f : K → J) :
    Good (fun k => g (f k)) (fun k => h (f k)) p a := by
  obtain ⟨q, hq⟩ := hp
  refine ⟨{
    toCoordinatePartialAuto := q.toCoordinatePartialAuto
    gAction := fun k => q.gAction (f k)
    hAction := fun k => q.hAction (f k)
    g_read := fun k b => q.g_read (f k) b
    h_read := fun k b => q.h_read (f k) b
    intertwines := fun k b => q.intertwines (f k) b }, hq⟩

/-- All pair certificates have the same underlying map, so their native
actions can be assembled without enlarging that map or changing the cut. -/
theorem good_of_singletons (g h : J → RelativeGroup I) (p : CoordinatePartialAuto I)
    (a : 𝔹_collapse.{0})
    (hp : ∀ j, Good (fun _ : Unit => g j) (fun _ : Unit => h j) p a) :
    Good g h p a := by
  classical
  have hactions (j : J) :
      ∃ U V : coordinateFactor p.coordinates ≃o coordinateFactor p.coordinates,
        (∀ b : coordinateFactor p.coordinates,
          leftHom a ⊓ (g j).val (rightHom b.val) = leftHom a ⊓ rightHom (U b).val) ∧
        (∀ b : coordinateFactor p.coordinates,
          leftHom a ⊓ (h j).val (rightHom b.val) = leftHom a ⊓ rightHom (V b).val) ∧
        ∀ b, p.iso (U b) = V (p.iso b) := by
    obtain ⟨q, hq⟩ := hp j
    cases hq
    exact ⟨q.gAction (), q.hAction (), q.g_read (), q.h_read (), q.intertwines ()⟩
  choose U V hU hV hinter using hactions
  exact ⟨{
    toCoordinatePartialAuto := p
    gAction := U
    hAction := V
    g_read := hU
    h_read := hV
    intertwines := hinter }, rfl⟩

theorem good_iff_singletons (g h : J → RelativeGroup I) (p : CoordinatePartialAuto I)
    (a : 𝔹_collapse.{0}) :
    Good g h p a ↔ ∀ j, Good (fun _ : Unit => g j) (fun _ : Unit => h j) p a :=
  ⟨fun hp j => hp.reindex (fun _ : Unit => j), good_of_singletons g h p a⟩

/-- Reindexing preserves each local certificate, and hence its Boolean
validity value, with no countability assumption. -/
theorem validity_reindex (g h : J → RelativeGroup I) (p : CoordinatePartialAuto I)
    (f : K → J) :
    validityValue g h p ≤ validityValue (fun k => g (f k)) (fun k => h (f k)) p := by
  apply iSup_le
  intro a
  exact (a.property.reindex f).le_validity

section Countable

variable [Countable J]

/-- Dense pairwise certificates admit one exact common positive certificate.
The family may be empty. -/
theorem exists_good_of_dense_singletons (g h : J → RelativeGroup I)
    (p : CoordinatePartialAuto I) (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
    (hdense : ∀ j (a : 𝔹_collapse.{0}), ⊥ < a → a ≤ Γ →
      ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
        Good (fun _ : Unit => g j) (fun _ : Unit => h j) p d) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ Γ ∧ Good g h p d := by
  obtain ⟨d, _, hd, hdΓ, hgood⟩ := LocalCertificateFusion.exists_common_refinement
    Flypitch.principalOpens_denseOmegaClosed
    (fun j a => Good (fun _ : Unit => g j) (fun _ : Unit => h j) p a) Γ hΓ
    (fun _ _ _ hda _ hp => hp.restrict hda) hdense
  exact ⟨d, hd, hdΓ, good_of_singletons g h p d hgood⟩

/-- Countably many Boolean pair-validity assertions give dense validity of
the whole tuple on the retained region, not one certificate on that region. -/
theorem validity_of_singletons (g h : J → RelativeGroup I) (p : CoordinatePartialAuto I)
    (Γ : 𝔹_collapse.{0})
    (hp : ∀ j, Γ ≤ validityValue (fun _ : Unit => g j) (fun _ : Unit => h j) p) :
    Γ ≤ validityValue g h p := by
  apply le_validity_of_dense
  intro a ha haΓ
  exact exists_good_of_dense_singletons g h p a ha (fun j d hd hda =>
    refine_validity (fun _ : Unit => g j) (fun _ : Unit => h j) p hd
      ((hda.trans haΓ).trans (hp j)))

/-- For countable tuples, validity is exactly the infimum of the singleton
validity values. The reverse inequality uses countable closed fusion. -/
theorem validity_eq_iInf_singletons (g h : J → RelativeGroup I)
    (p : CoordinatePartialAuto I) :
    validityValue g h p =
      ⨅ j, validityValue (fun _ : Unit => g j) (fun _ : Unit => h j) p := by
  apply le_antisymm
  · exact le_iInf (fun j => validity_reindex g h p (fun _ : Unit => j))
  · exact validity_of_singletons g h p _ (fun j => iInf_le _ j)

end Countable

end Scotts.Cohen.RelativeConjugacyKernels
end Mod_Scotts_Cohen_RelativeIntertwinerTupleAssembly

section Mod_Scotts_Cohen_CollapsedStateLimits
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Eventual stability from collapse-valued partial-state labels

A coordinate is either captured by some partial state on a positive piece,
or lies outside every partial state on the entire complementary Boolean value.
The latter case uses the canonical identity action outside the partial domain.
There is no coordinate-capture assumption or grounding of the whole chain.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.CollapsedStateLimits

open Scotts.Forcing CollapsedRequirementSchedule CountableRowStates
open CollapsedPartialAutoActions

variable {I R : Type} {K : Type*} [Uncountable I]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

private theorem cut_eq_of_cover {A B : Type*} [CompleteBooleanAlgebra A]
    [CompleteBooleanAlgebra B] {J : Type*} (L : CompleteLatticeHom A B)
    (w : J → A) (hw : (⨆ j, w j) = ⊤) (a : A) (u v : B)
    (h : ∀ j, L (a ⊓ w j) ⊓ u = L (a ⊓ w j) ⊓ v) :
    L a ⊓ u = L a ⊓ v := by
  have hdec : (⨆ j, L (a ⊓ w j)) = L a := by
    simp only [map_inf]
    rw [← inf_iSup_eq, ← map_iSup, hw, map_top, inf_top_eq]
  calc
    L a ⊓ u = (⨆ j, L (a ⊓ w j)) ⊓ u := by rw [hdec]
    _ = ⨆ j, L (a ⊓ w j) ⊓ u := iSup_inf_eq _ _
    _ = ⨆ j, L (a ⊓ w j) ⊓ v := iSup_congr h
    _ = L a ⊓ v := by rw [← iSup_inf_eq, hdec]

variable (hI : Cardinal.mk I ≤ Cardinal.continuum)
  (hR : Cardinal.mk R ≤ Cardinal.continuum) (p₀ : R → CoordinatePartialAuto I)
variable (v : K → bSet 𝔹_collapse.{0})
  (hv : ∀ k, (⊤ : 𝔹_collapse.{0}) ≤ v k ∈ᴮ check (catalogue (stateBound hI hR p₀)))

noncomputable def stateLabel (k : K) (p : State p₀) : 𝔹_collapse.{0} :=
  v k =ᴮ check (code (stateBound hI hR p₀) p)

include hv in
theorem stateLabels_cover (k : K) : (⨆ p, stateLabel hI hR p₀ v k p) = ⊤ := by
  apply top_unique
  simpa only [stateLabel, catalogue, mem_unfold, check, bSet.bval, bSet.func,
    bSet.type, top_inf_eq] using hv k

section Stability

variable [Preorder K] [Nonempty K]
variable (r : R) (σ : K → RelativeGroup I)

include hv in
/-- This interface applies both to the forward and to the inverse stage
actions. Its two premises are local coherence and the outside-identity rule. -/
theorem local_bit_stability
    (hcoh : ∀ k l, k ≤ l → ∀ (p : State p₀) (a : 𝔹_collapse.{0}),
      a ≤ stateLabel hI hR p₀ v k p → ∀ b : coordinateFactor (p.val r).coordinates,
      CollapseCohen.collapseEmbedding I a ⊓ (σ l).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I a ⊓ (σ k).val (CollapseCohen.cohenEmbedding I b.val))
    (hout : ∀ k (p : State p₀) i, i ∉ (p.val r).coordinates →
      ∀ a : 𝔹_collapse.{0}, a ≤ stateLabel hI hR p₀ v k p →
      CollapseCohen.collapseEmbedding I a ⊓ (σ k).val (CollapseCohen.cohenEmbedding I (coordinateBit i)) =
        CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I (coordinateBit i))
    (i : I) (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧ ∃ k : K, ∀ l, k ≤ l →
      CollapseCohen.collapseEmbedding I d ⊓ (σ l).val (CollapseCohen.cohenEmbedding I (coordinateBit i)) =
        CollapseCohen.collapseEmbedding I d ⊓ (σ k).val (CollapseCohen.cohenEmbedding I (coordinateBit i)) := by
  classical
  let C : 𝔹_collapse.{0} := ⨆ k, ⨆ p : {p : State p₀ // i ∈ (p.val r).coordinates},
    stateLabel hI hR p₀ v k p.val
  by_cases hc : ⊥ < a ⊓ C
  · rw [show C = _ from rfl, inf_iSup_eq] at hc
    obtain ⟨k, hk⟩ := bot_lt_iSup.mp hc
    rw [inf_iSup_eq] at hk
    obtain ⟨p, hp⟩ := bot_lt_iSup.mp hk
    refine ⟨a ⊓ stateLabel hI hR p₀ v k p.val, hp, inf_le_left, k, ?_⟩
    intro l hkl
    exact hcoh k l hkl p.val _ inf_le_right
      ⟨coordinateBit i, coordinateBit_supported p.property⟩
  · have hz : a ⊓ C = ⊥ := by
      by_contra h
      exact hc (bot_lt_iff_ne_bot.mpr h)
    have hfixed (k : K) :
        CollapseCohen.collapseEmbedding I a ⊓ (σ k).val (CollapseCohen.cohenEmbedding I (coordinateBit i)) =
          CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I (coordinateBit i) := by
      apply cut_eq_of_cover (CollapseCohen.collapseEmbedding I)
        (stateLabel hI hR p₀ v k) (stateLabels_cover hI hR p₀ v hv k)
      intro p
      by_cases hi : i ∈ (p.val r).coordinates
      · have hpC : stateLabel hI hR p₀ v k p ≤ C :=
          le_iSup_of_le k (le_iSup_of_le ⟨p, hi⟩ le_rfl)
        have hpzero : a ⊓ stateLabel hI hR p₀ v k p = ⊥ :=
          bot_unique ((inf_le_inf_left a hpC).trans_eq hz)
        rw [hpzero, map_bot, bot_inf_eq, bot_inf_eq]
      · exact hout k p i hi _ inf_le_right
    let k : K := Classical.choice inferInstance
    exact ⟨a, ha, le_rfl, k, fun l _ => (hfixed l).trans (hfixed k).symm⟩

end Stability

section Completion

variable [SemilatticeSup K] [Nonempty K]
variable (hcoh : ∀ k l, k ≤ l → (⊤ : 𝔹_collapse.{0}) ≤
  ⨆ p : State p₀, ⨆ s : {s : State p₀ // Extends s p},
    (v k =ᴮ check (code (stateBound hI hR p₀) p)) ⊓
    (v l =ᴮ check (code (stateBound hI hR p₀) s.val)))

noncomputable def rowStages (r : R) (k : K) : RelativeGroup I :=
  rowAction hI hR p₀ (v k) (hv k) r

include hv hcoh in
theorem rowStages_bit_stability (r : R) :
    RelativeStableDensity.LocalBitStability (rowStages hI hR p₀ v hv r) := by
  apply local_bit_stability hI hR p₀ v hv r
  · intro k l hkl p a hp b
    exact (CollapsedStateCoherence.rowActions_agree hI hR p₀ (v k) (v l)
      (hv k) (hv l) (hcoh k l hkl) p hp r b).symm
  · intro k p i hi a hp
    change CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ (v k) (hv k) r).val
          (CollapseCohen.cohenEmbedding I (coordinateBit i)) = _
    rw [CollapsedStateCoherence.rowAction_cohen_cut hI hR p₀ (v k) (hv k) p hp r,
      CoordinatePartialAuto.complete_outside (p.val r)
        ⟨coordinateBit i, coordinateBit_supported hi⟩]

include hv hcoh in
theorem rowStages_inverse_bit_stability (r : R) :
    RelativeStableDensity.LocalBitStability (fun k => (rowStages hI hR p₀ v hv r k)⁻¹) := by
  apply local_bit_stability hI hR p₀ v hv r
  · intro k l hkl p a hp b
    exact (CollapsedStateCoherence.rowActions_symm_agree hI hR p₀ (v k) (v l)
      (hv k) (hv l) (hcoh k l hkl) p hp r b).symm
  · intro k p i hi a hp
    change CollapseCohen.collapseEmbedding I a ⊓
        (rowAction hI hR p₀ (v k) (hv k) r).val.symm
          (CollapseCohen.cohenEmbedding I (coordinateBit i)) = _
    rw [CollapsedStateCoherence.rowAction_symm_cohen_cut hI hR p₀ (v k) (hv k) p hp r,
      CoordinatePartialAuto.complete_symm_outside (p.val r)
        ⟨coordinateBit i, coordinateBit_supported hi⟩]

include hv hcoh in
/-- An actual full relative automorphism completes every labelled partial
row. Its existence needs neither global grounding nor a coordinate-capture
schedule. The retained left condition is arbitrary, including zero. -/
theorem exists_row_completion (r : R) :
    ∃ Φ : RelativeGroup I, ∀ (k : K) (p : State p₀) (a : 𝔹_collapse.{0}),
      a ≤ stateLabel hI hR p₀ v k p → ∀ b : coordinateFactor (p.val r).coordinates,
        CollapseCohen.collapseEmbedding I a ⊓ Φ.val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I ((p.val r).iso b).val := by
  obtain ⟨Φ, hΦ⟩ := RelativeStableDensity.exists_relative_limit
    (rowStages hI hR p₀ v hv r)
    (rowStages_bit_stability hI hR p₀ v hv hcoh r)
    (rowStages_inverse_bit_stability hI hR p₀ v hv hcoh r)
  refine ⟨Φ, ?_⟩
  intro k p a hp b
  have hs : ∀ l, k ≤ l →
      (rowStages hI hR p₀ v hv r l).val
        (CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I b.val) =
      (rowStages hI hR p₀ v hv r k).val
        (CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I b.val) := by
    intro l hkl
    rw [map_inf, map_inf, (rowStages hI hR p₀ v hv r l).property a,
      (rowStages hI hR p₀ v hv r k).property a]
    exact (CollapsedStateCoherence.rowActions_agree hI hR p₀ (v k) (v l)
      (hv k) (hv l) (hcoh k l hkl) p hp r b).symm
  have hh := hΦ k _ hs
  have hfix : Φ.val (CollapseCohen.collapseEmbedding I a) = CollapseCohen.collapseEmbedding I a :=
    Φ.property a
  rw [map_inf, hfix, map_inf, (rowStages hI hR p₀ v hv r k).property a] at hh
  exact hh.trans (rowAction_factor_cut hI hR p₀ (v k) (hv k) p hp r b)

include hv hcoh in
theorem exists_family_completion :
    ∃ Φ : R → RelativeGroup I, ∀ (r : R) (k : K) (p : State p₀) (a : 𝔹_collapse.{0}),
      a ≤ stateLabel hI hR p₀ v k p → ∀ b : coordinateFactor (p.val r).coordinates,
        CollapseCohen.collapseEmbedding I a ⊓ (Φ r).val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.collapseEmbedding I a ⊓ CollapseCohen.cohenEmbedding I ((p.val r).iso b).val := by
  classical
  choose Φ hΦ using exists_row_completion hI hR p₀ v hv hcoh
  exact ⟨Φ, hΦ⟩

end Completion

end Scotts.Cohen.CollapsedStateLimits
end Mod_Scotts_Cohen_CollapsedStateLimits

section Mod_Scotts_Cohen_RelativeSparseStep
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# A name-valued sparse step for a full relative matrix

Good predecessor histories are joined in the supported state space. A task
input applies the actual relative resolving kernel; a state input retains the
predecessor union. Thus every input label preserves the coherence invariant.
Only bad histories return the base state.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeSparseStep

open CountableRowStates SparseGenericConstruction CollapsedRequirementSchedule
open Scotts.Forcing
open CollapseCountableRecursion (TotalName)
open CollapsedPartialAutoActions (RelativeGroup)

variable {I R L : Type} [Uncountable I]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable (p₀ : R → CoordinatePartialAuto I)
  (hI : Cardinal.mk I ≤ Cardinal.continuum)
  (hR : Cardinal.mk R ≤ Cardinal.continuum)
  (hL : Cardinal.mk L ≤ Cardinal.continuum)

include hI hR hL in
theorem alphabetBound : Cardinal.mk (Alphabet (L := L) p₀) ≤ Cardinal.continuum :=
  CollapsedGenericConstruction.alphabetBound p₀
    (genericRequirement_cardinal_le_continuum hI hR hL)
    (CollapsedPartialAutoActions.stateBound hI hR p₀)

noncomputable def checked (z : Alphabet (L := L) p₀) :
    TotalName (alphabetBound p₀ hI hR hL) :=
  ⟨check (code (alphabetBound p₀ hI hR hL) z), check_code_mem _ z⟩

/-- Retag the genuine resolving-kernel output inside the common alphabet. -/
noncomputable def taggedResolver (d : GenericRequirement I R L)
    (Q : R → L → RelativeGroup I) (p : State p₀) :
    TotalName (alphabetBound p₀ hI hR hL) :=
  ⟨CollapseCatalogueMaps.map (CollapsedPartialAutoActions.stateBound hI hR p₀)
      (alphabetBound p₀ hI hR hL) Sum.inr
      (RelativeResolvingKernels.kernel hI hR d Q p)
      (RelativeResolvingKernels.kernel_mem hI hR d Q p),
    CollapseCatalogueMaps.map_mem _ _ _ _ _⟩

/-- An arbitrary positive reading of the tagged output refines to a reading
of the underlying resolver with exactly the same native state label. -/
theorem taggedResolver_local_label (d : GenericRequirement I R L)
    (Q : R → L → RelativeGroup I) (p : State p₀) (z : Alphabet (L := L) p₀)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (taggedResolver p₀ hI hR hL d Q p).val =ᴮ
      check (code (alphabetBound p₀ hI hR hL) z)) :
    ∃ (s : State p₀) (Δ : 𝔹_collapse.{0}), ⊥ < Δ ∧ Δ ≤ Γ ∧ z = Sum.inr s ∧
      Δ ≤ RelativeResolvingKernels.kernel hI hR d Q p =ᴮ
        check (code (CollapsedPartialAutoActions.stateBound hI hR p₀) s) := by
  obtain ⟨s, Δ, hΔ, hΔΓ, hs⟩ := exists_local_decode
    (CollapsedPartialAutoActions.stateBound hI hR p₀)
    (RelativeResolvingKernels.kernel hI hR d Q p) hΓ
    (le_top.trans (RelativeResolvingKernels.kernel_mem hI hR d Q p))
  have hmap := CollapseCatalogueMaps.map_computes
    (CollapsedPartialAutoActions.stateBound hI hR p₀) (alphabetBound p₀ hI hR hL) Sum.inr
    (RelativeResolvingKernels.kernel hI hR d Q p)
    (RelativeResolvingKernels.kernel_mem hI hR d Q p) s hs
  have heq : z = Sum.inr s := local_decode_unique (alphabetBound p₀ hI hR hL)
    (taggedResolver p₀ hI hR hL d Q p).val hΔ (hΔΓ.trans hz) hmap
  exact ⟨s, Δ, hΔ, hΔΓ, heq, hs⟩

theorem taggedResolver_extends (d : GenericRequirement I R L)
    (Q : R → L → RelativeGroup I) (p : State p₀) (z : Alphabet (L := L) p₀)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (taggedResolver p₀ hI hR hL d Q p).val =ᴮ
      check (code (alphabetBound p₀ hI hR hL) z)) : Extends (stateOf p₀ z) p := by
  obtain ⟨s, Δ, hΔ, _, rfl, hs⟩ := taggedResolver_local_label p₀ hI hR hL d Q p z hΓ hz
  exact RelativeResolvingKernels.kernel_extends hI hR d Q p s hΔ hs

theorem taggedResolver_local_resolves (d : GenericRequirement I R L)
    (Q : R → L → RelativeGroup I) (p : State p₀) (z : Alphabet (L := L) p₀)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (taggedResolver p₀ hI hR hL d Q p).val =ᴮ
      check (code (alphabetBound p₀ hI hR hL) z)) :
    ∃ δ : 𝔹_collapse.{0}, ⊥ < δ ∧ δ ≤ Γ ∧ d.RelativeResolved Q δ (stateOf p₀ z).val := by
  obtain ⟨s, Δ, hΔ, hΔΓ, rfl, hs⟩ := taggedResolver_local_label p₀ hI hR hL d Q p z hΓ hz
  obtain ⟨δ, hδ, hδΔ, hc⟩ := RelativeResolvingKernels.kernel_local_certificate hI hR d Q p s hΔ hs
  exact ⟨δ, hδ, hδΔ.trans hΔΓ, hc.2.1⟩

section Steps

variable {ι : Type} [LinearOrder ι] [∀ i : ι, Countable (Set.Iio i)]
variable (Q : R → L → RelativeGroup I)

noncomputable def predecessorUnion (i : ι) (prev : Set.Iio i → Alphabet (L := L) p₀)
    (hg : InitialGood p₀ i prev) : State p₀ :=
  unionWithBase p₀ (fun j => stateOf p₀ (prev j)) hg.1 (fun {j k} h => hg.2 j k h)

/-- Totality is part of the output type. With a good history, a state-tagged
input returns the union, ensuring extension for every possible input label. -/
noncomputable def step (i : ι) (input : Alphabet (L := L) p₀)
    (prev : Set.Iio i → Alphabet (L := L) p₀) :
    TotalName (alphabetBound p₀ hI hR hL) := by
  classical
  exact if hg : InitialGood p₀ i prev then
    let p := predecessorUnion p₀ i prev hg
    match input with
    | Sum.inl d => taggedResolver p₀ hI hR hL d Q p
    | Sum.inr _ => checked p₀ hI hR hL (Sum.inr p)
  else checked p₀ hI hR hL (Sum.inr (base p₀))

/-- Any positive native reading of the step output extends the base and
every predecessor whenever the history is good, for all input tags. -/
theorem step_spec (i : ι) (input : Alphabet (L := L) p₀)
    (prev : Set.Iio i → Alphabet (L := L) p₀) (hg : InitialGood p₀ i prev)
    (z : Alphabet (L := L) p₀) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (step p₀ hI hR hL Q i input prev).val =ᴮ
      check (code (alphabetBound p₀ hI hR hL) z)) :
    Extends (stateOf p₀ z) (base p₀) ∧ ∀ j, Extends (stateOf p₀ z) (stateOf p₀ (prev j)) := by
  classical
  have hext : Extends (stateOf p₀ z) (predecessorUnion p₀ i prev hg) := by
    cases input with
    | inl d =>
      apply taggedResolver_extends p₀ hI hR hL d Q _ z hΓ
      simpa only [step, dif_pos hg] using hz
    | inr s =>
      have hz' : Γ ≤ check (code (alphabetBound p₀ hI hR hL)
          (Sum.inr (predecessorUnion p₀ i prev hg))) =ᴮ
            check (code (alphabetBound p₀ hI hR hL) z) := by
        simpa only [step, dif_pos hg, checked] using hz
      have heq : z = Sum.inr (predecessorUnion p₀ i prev hg) :=
        local_decode_unique (alphabetBound p₀ hI hR hL) _ hΓ hz' bv_refl
      rw [heq, stateOf_inr]
      exact extends_refl _
  exact ⟨hext.trans (unionWithBase_extends_base _ _ _ _),
    fun j => hext.trans (unionWithBase_extends _ _ _ _ j)⟩

/-- A requirement input gives a permanent relative certificate for its
actual output state on a stronger positive condition. -/
theorem step_local_resolves (i : ι) (d : GenericRequirement I R L)
    (prev : Set.Iio i → Alphabet (L := L) p₀) (hg : InitialGood p₀ i prev)
    (z : Alphabet (L := L) p₀) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (step p₀ hI hR hL Q i (Sum.inl d) prev).val =ᴮ
      check (code (alphabetBound p₀ hI hR hL) z)) :
    ∃ δ : 𝔹_collapse.{0}, ⊥ < δ ∧ δ ≤ Γ ∧ d.RelativeResolved Q δ (stateOf p₀ z).val := by
  classical
  apply taggedResolver_local_resolves p₀ hI hR hL d Q (predecessorUnion p₀ i prev hg) z hΓ
  simpa only [step, dif_pos hg] using hz

end Steps

end Scotts.Cohen.RelativeSparseStep
end Mod_Scotts_Cohen_RelativeSparseStep

section Mod_Scotts_Forcing_BooleanArithmeticConnectives
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Boolean meanings of finite arithmetic conjunctions and existential
quantification, together with countability of their literal finite syntax. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Arithmetic.SyntaxTrees
deriving instance Countable for TermTree
deriving instance Countable for FormulaTree
end Scotts.Arithmetic.SyntaxTrees

namespace Scotts.Forcing.BooleanArithmeticConnectives

open BooleanArithmeticTruth Scotts.Arithmetic.SyntaxTrees

def neg (p : FormulaTree) : FormulaTree := .imp p .falsum
def conj (p q : FormulaTree) : FormulaTree := neg (.imp p (neg q))
def ex (p : FormulaTree) : FormulaTree := neg (.all (neg p))

def finiteConj : (k : ℕ) → (Fin k → FormulaTree) → FormulaTree
  | 0, _ => neg .falsum
  | k + 1, p => conj (p 0) (finiteConj k (p ∘ Fin.succ))

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem neg_truth (C : Code β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    formulaTruth C (neg p) v = (formulaTruth C p v)ᶜ := by
  simp only [neg, formulaTruth, imp_bot]

theorem conj_truth (C : Code β) (p q : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    formulaTruth C (conj p q) v = formulaTruth C p v ⊓ formulaTruth C q v := by
  simp only [conj, neg_truth, formulaTruth, imp, compl_sup, compl_compl]

theorem ex_truth (C : Code β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) :
    formulaTruth C (ex p) v =
      ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ formulaTruth C p (Fin.snoc v x) := by
  simp only [ex, neg_truth, formulaTruth, compl_iInf, imp, compl_sup, compl_compl]

theorem finiteConj_truth (C : Code β) {n : ℕ} (v : Fin n → bSet β) :
    ∀ (k : ℕ) (p : Fin k → FormulaTree),
      formulaTruth C (finiteConj k p) v = ⨅ i, formulaTruth C (p i) v := by
  intro k
  induction k with
  | zero =>
    intro p
    simp only [finiteConj, neg_truth, formulaTruth, compl_bot]
    exact le_antisymm (le_iInf (fun i => Fin.elim0 i)) le_top
  | succ k ih =>
    intro p
    simp only [finiteConj, conj_truth, ih, Function.comp_apply]
    apply le_antisymm
    · apply le_iInf; intro i
      exact Fin.cases inf_le_left (fun j => inf_le_right.trans (iInf_le _ j)) i
    · exact le_inf (iInf_le _ 0) (le_iInf (fun j => iInf_le _ j.succ))

end Scotts.Forcing.BooleanArithmeticConnectives
end Mod_Scotts_Forcing_BooleanArithmeticConnectives

section Mod_Scotts_Forcing_BooleanArithmeticTermConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual uniform term certificates over arbitrary Boolean arithmetic codes.
Recursion is checked on every internally finite assignment, including mixed names. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticTermConstruction

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates ArithmeticTermSoundness
open ArithmeticTermConstruction AssignmentLocalization SyntaxGrounding TupleAssignments FiniteCheck
open TreeCertificateTruth Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
theorem binary_candidate (C : BooleanArithmeticTruth.Code β) (p q : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z f : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ binaryClause (BooleanArithmeticTermCandidate.certificate C)
      (termName p) (termName q) (check (domainP n)) (tupleGraph v) f z C.domain =
    Γ ⊓ (⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ ⨆ y : bSet β, (y ∈ᴮ C.domain) ⊓
      (BooleanArithmeticTruth.termValue C p v x ⊓ (BooleanArithmeticTruth.termValue C q v y ⊓ (pair (pair x y) z ∈ᴮ f)))) := by
  apply bounded_exists_restricted; intro x
  apply bounded_exists_restricted; intro y
  apply restricted_and
  · exact BooleanArithmeticTermCandidate.candidate_value C p v x (fun i => inf_le_left.trans (inf_le_left.trans (hv i)))
      (inf_le_left.trans inf_le_right)
  · apply restricted_and
    · exact BooleanArithmeticTermCandidate.candidate_value C q v y (fun i => inf_le_left.trans (inf_le_left.trans (hv i))) inf_le_right
    · rfl

theorem binaryClause_ext_left (E s N g f z D : bSet β) : B_ext (fun t => binaryClause E t s N g f z D) := by
  unfold binaryClause value
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const (B_ext_iSup (h := fun y =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left B_ext_const))))

theorem binaryClause_ext_right (E t N g f z D : bSet β) : B_ext (fun s => binaryClause E t s N g f z D) := by
  unfold binaryClause value
  exact B_ext_iSup (h := fun x => B_ext_inf B_ext_const (B_ext_iSup (h := fun y =>
    B_ext_inf B_ext_const (B_ext_inf B_ext_const (B_ext_inf B_ext_pair_mem_left B_ext_const)))))

private theorem binary_clause (C : BooleanArithmeticTruth.Code β)
    (k : ℕ) (constructor : TermTree → TermTree → TermTree) (f : bSet β)
    (hname : ∀ p q, (termName (constructor p q) : bSet β) = binaryB k (termName p) (termName q))
    (htruth : ∀ {n} (v : Fin n → bSet β) p q z,
      BooleanArithmeticTruth.termValue C (constructor p q) v z =
        ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓ ⨆ y : bSet β, (y ∈ᴮ C.domain) ⊓
          (BooleanArithmeticTruth.termValue C p v x ⊓ (BooleanArithmeticTruth.termValue C q v y ⊓ (pair (pair x y) z ∈ᴮ f))))
    (hlocal : ∀ (t s : bSet β) {Δ : β}, ⊥ < Δ → Δ ≤ binaryB k t s ∈ᴮ name Scotts.Arithmetic.TermEvaluation.allTermCodes →
      ∃ (p q : TermTree) (Θ : β), ⊥ < Θ ∧ Θ ≤ Δ ∧ (Θ ≤ t =ᴮ termName p) ∧ (Θ ≤ s =ᴮ termName q))
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ≤ ⨅ t : bSet β, ⨅ s : bSet β,
      imp (binaryB k t s ∈ᴮ name Scotts.Arithmetic.TermEvaluation.allTermCodes)
        (_root_.biimp (value (BooleanArithmeticTermCandidate.certificate C)
          (binaryB k t s) (check (domainP n)) (tupleGraph v) z)
          (binaryClause (BooleanArithmeticTermCandidate.certificate C) t s
            (check (domainP n)) (tupleGraph v) f z C.domain)) := by
  apply le_iInf; intro t; apply le_iInf; intro s; rw [← deduction]
  apply le_of_locally_le; intro Δ hΔ hle
  obtain ⟨p, q, Θ, hΘ, hΘΔ, hp, hq⟩ := hlocal t s hΔ (hle.trans inf_le_right)
  have hvΘ (i) := hΘΔ.trans (hle.trans (inf_le_left.trans (hv i)))
  have hzΘ := hΘΔ.trans (hle.trans (inf_le_left.trans hz))
  have he := value_restricted_congr (BooleanArithmeticTermCandidate.certificate C)
    (t := binaryB k t s) (t' := binaryB k (termName p) (termName q))
    (N := check (domainP n)) (g := tupleGraph v) (z := z)
    (pair_congr bv_refl (pair_congr hp hq)) bv_refl bv_refl bv_refl
  rw [← hname] at he
  have he' := he.trans (BooleanArithmeticTermCandidate.candidate_value C (constructor p q) v z hvΘ hzΘ)
  have hb := (restricted_extensional (binaryClause_ext_left (BooleanArithmeticTermCandidate.certificate C) s (check (domainP n)) (tupleGraph v) f z C.domain) hp).trans
    (restricted_extensional (binaryClause_ext_right (BooleanArithmeticTermCandidate.certificate C) (termName p) (check (domainP n)) (tupleGraph v) f z C.domain) hq)
  have hb' := hb.trans (binary_candidate C p q v z f hvΘ)
  exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans ((congrArg (fun b => Θ ⊓ b) (htruth v p q z)).trans hb'.symm))⟩

theorem canonical_clauses (C : BooleanArithmeticTruth.Code β)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ≤ termClauses C.domain C.zero C.one C.add C.mul
      (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
      (BooleanArithmeticTermCandidate.certificate C) (check (domainP n)) (tupleGraph v) z := by
  apply le_inf
  · apply le_iInf; intro i; rw [← deduction, ← deduction]
    apply le_of_locally_le; intro Δ hΔ hle
    obtain ⟨k, Θ, hΘ, hΘΔ, hk⟩ := eq_check_of_mem_check hΔ (hle.trans (inf_le_left.trans inf_le_right))
    have hvΘ (j) := hΘΔ.trans (hle.trans (inf_le_left.trans (inf_le_left.trans (hv j))))
    have hzΘ := hΘΔ.trans (hle.trans (inf_le_left.trans (inf_le_left.trans hz)))
    have he := value_restricted_congr (BooleanArithmeticTermCandidate.certificate C)
      (t := varCode i) (t' := termName (.var k.down))
      (N := check (domainP n)) (g := tupleGraph v) (z := z)
      (pair_congr bv_refl hk) bv_refl bv_refl bv_refl
    have he' := he.trans (BooleanArithmeticTermCandidate.candidate_value C (.var k.down) v z hvΘ hzΘ)
    have hright : B_ext (fun i : bSet β => (pair i z ∈ᴮ tupleGraph v) ⊔
        ((i ∈ᴮ check (domainP n))ᶜ ⊓ (z =ᴮ C.zero))) :=
      B_ext_sup (h₁ := B_ext_pair_mem_left) (h₂ := B_ext_inf (B_ext_neg (h := B_ext_mem_left)) B_ext_const)
    have hb := (restricted_extensional hright hk).trans
      (congrArg (fun b => Θ ⊓ b) (BooleanArithmeticTermSoundness.variable_clause C v k.down z))
    exact ⟨Θ, hΘ, hΘΔ, biimp_of_restricted (he'.trans hb.symm)⟩
  · apply le_inf
    · rw [← deduction]
      exact inf_le_left.trans (biimp_of_restricted (BooleanArithmeticTermCandidate.candidate_value C .zero v z hv hz))
    · apply le_inf
      · rw [← deduction]
        exact inf_le_left.trans (biimp_of_restricted (BooleanArithmeticTermCandidate.candidate_value C .one v z hv hz))
      · apply le_inf
        · exact binary_clause C 3 TermTree.add C.add (fun _ _ => rfl)
            (fun _ _ _ _ => rfl) (fun t s => exists_local_add t s) v z hv hz
        · exact binary_clause C 4 TermTree.mul C.mul (fun _ _ => rfl)
            (fun _ _ _ _ => rfl) (fun t s => exists_local_mul t s) v z hv hz

/-- The actual existential term certificate is witnessed by a small weighted name-domain candidate.
Internally finite assignment graphs are normalized using the maximum principle. -/
theorem certificate_recursion (C : BooleanArithmeticTruth.Code β) :
    (⊤ : β) ≤ termRecursion C.domain C.zero C.one C.add C.mul
      (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
      (BooleanArithmeticTermCandidate.certificate C) := by
  apply le_inf catalogue_termClosed
  apply le_iInf; intro N; rw [← deduction]
  apply le_iInf; intro g; rw [← deduction]
  apply le_iInf; intro z; rw [← deduction]
  apply le_of_locally_le; intro Γ hΓ hle
  obtain ⟨k, Δ, hΔ, hΔΓ, hk⟩ := eq_check_of_mem_check hΓ
    (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  let n : ℕ := k.down
  have hN : Δ ≤ N =ᴮ check (domainP n) := bv_trans hk (le_top.trans (bv_symm (domainP_check_ofNat n)))
  have hf : Δ ≤ is_function (check (domainP n)) C.domain g :=
    (le_inf hN ((hΔΓ.trans (hle.trans (inf_le_left.trans inf_le_right))).trans
      (assignmentValue_le_is_function N C.domain g))).trans (B_ext_is_function_left _ _)
  let v := tupleValues n C.domain g hf
  have hg : Δ ≤ g =ᴮ tupleGraph v := tupleValues_graph n C.domain g hf
  have hc := canonical_clauses C v z (tupleValues_mem n C.domain g hf)
    (hΔΓ.trans (hle.trans inf_le_right))
  have hc' := bv_rw' hg (h_congr := clauses_ext_graph _ _ _ _ _ _ _ _ _) (H_new := hc)
  exact ⟨Δ, hΔ, hΔΓ, bv_rw' hN (h_congr := clauses_ext_length _ _ _ _ _ _ _ _ _) (H_new := hc')⟩

theorem evaluation_sound (C : BooleanArithmeticTruth.Code β) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ⊓ evaluation C.domain C.zero C.one C.add C.mul
      (termName t) (check (domainP n)) (tupleGraph v) z ≤ BooleanArithmeticTruth.termValue C t v z := by
  rw [evaluation, inf_iSup_eq]
  apply iSup_le; intro T
  rw [inf_iSup_eq]
  apply iSup_le; intro E
  have he := BooleanArithmeticTermSoundness.recursion_termValue C t v T E
    (Γ ⊓ (termRecursion C.domain C.zero C.one C.add C.mul T E ⊓
      ((termName t ∈ᴮ T) ⊓ value E (termName t) (check (domainP n)) (tupleGraph v) z)))
    (inf_le_right.trans inf_le_left) (fun i => inf_le_left.trans (hv i))
    (inf_le_right.trans (inf_le_right.trans inf_le_left)) z (inf_le_left.trans hz)
  exact ((le_inf le_rfl (inf_le_right.trans (inf_le_right.trans inf_le_right))).trans_eq he).trans inf_le_right

theorem evaluation_complete (C : BooleanArithmeticTruth.Code β) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ⊓ BooleanArithmeticTruth.termValue C t v z ≤ evaluation C.domain C.zero C.one
      C.add C.mul (termName t) (check (domainP n)) (tupleGraph v) z := by
  apply le_iSup_of_le (name Scotts.Arithmetic.TermEvaluation.allTermCodes)
  apply le_iSup_of_le (BooleanArithmeticTermCandidate.certificate C)
  apply le_inf (le_top.trans (certificate_recursion C))
  apply le_inf (le_top.trans (termName_mem_catalogue t))
  exact (BooleanArithmeticTermCandidate.candidate_value C t v z hv hz).ge.trans inf_le_right

/-- Exact correctness includes both soundness of every certificate and existence of a concrete one. -/
theorem evaluation_eq_termValue (C : BooleanArithmeticTruth.Code β) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ⊓ evaluation C.domain C.zero C.one C.add C.mul
      (termName t) (check (domainP n)) (tupleGraph v) z = Γ ⊓ BooleanArithmeticTruth.termValue C t v z :=
  le_antisymm (le_inf inf_le_left (evaluation_sound C t v z hv hz))
    (le_inf inf_le_left (evaluation_complete C t v z hv hz))

theorem evaluation_ext_code (D z₀ z₁ plus times N g z : bSet β) :
    B_ext (fun t => evaluation D z₀ z₁ plus times t N g z) := by
  unfold evaluation value
  exact B_ext_iSup (h := fun T => B_ext_iSup (h := fun E => B_ext_inf B_ext_const
    (B_ext_inf B_ext_mem_left B_ext_pair_mem_left)))

/-- The actual literal uniform first-order term-evaluation formula computes the recursive
Boolean term value, with the original genuine checked syntax code. -/
theorem evaluationFormula_eq_termValue (C : BooleanArithmeticTruth.Code β) (t : TermTree)
    {n : ℕ} (v : Fin n → bSet β) (z : bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons z (.cons (tupleGraph v) (.cons (check (domainP n)) (.cons (name t.code)
        (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero
          (.cons C.domain .nil)))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.TermEvaluation.evaluationFormula) .nil =
      Γ ⊓ BooleanArithmeticTruth.termValue C t v z := by
  rw [evaluationFormula_realize]
  exact (restricted_extensional (evaluation_ext_code _ _ _ _ _ _ _ _)
    (le_top.trans (bv_symm (termName_code t)))).trans (evaluation_eq_termValue C t v z hv hz)

end Scotts.Forcing.BooleanArithmeticTermConstruction
end Mod_Scotts_Forcing_BooleanArithmeticTermConstruction

section Mod_Scotts_Forcing_InternalUltrapowerCoordinates
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Reading genuine internal sequences at each standard natural number and
assembling arbitrary Boolean coordinate truth values into an actual subset of
omega. Equality at these coordinates determines the internal subset. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalUltrapowerCoordinates

open ArithmeticOperations InternalUltrapowerRelations InternalUltrapowerOperations
open InternalUltrapowerCode InternalUltrapowerTerms BooleanArithmeticTruth BooleanArithmeticSemantics
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def coordinate (f : bSet β) (n : ℕ) : bSet β :=
  function_eval (Γ := is_function omega omega f) le_rfl (numeral n)
    (le_top.trans (numeral_mem_omega n))

theorem at_mem {f : bSet β} {Γ : β} (hf : Γ ≤ is_function omega omega f) (n : ℕ) :
    Γ ≤ coordinate f n ∈ᴮ omega := hf.trans function_eval_mem_codomain

theorem at_entry {f : bSet β} {Γ : β} (hf : Γ ≤ is_function omega omega f) (n : ℕ) :
    Γ ≤ pair (numeral n) (coordinate f n) ∈ᴮ f := hf.trans function_eval_pair_mem

theorem at_eq {f y : bSet β} {Γ : β} (hf : Γ ≤ is_function omega omega f) {n : ℕ}
    (hy : Γ ≤ pair (numeral n) y ∈ᴮ f) : Γ ≤ coordinate f n =ᴮ y :=
  eq_of_is_function_of_eq hf bv_refl (at_entry hf n) hy

theorem constant_at {k : bSet β} {Γ : β} (hk : Γ ≤ k ∈ᴮ omega) (n : ℕ) :
    Γ ≤ coordinate (constantSequence k) n =ᴮ k := by
  apply at_eq (constantSequence_function hk)
  rw [constantSequence, BooleanRelations.pair_mem_graph omega omega (fun (_ : bSet β) x => x =ᴮ k)
    (fun _ => B_ext_const) (fun _ => B_ext_bv_eq_left) (numeral n) k]
  exact le_inf (le_inf (le_top.trans (numeral_mem_omega n)) hk) bv_refl

theorem sequenceName_at {v : ℕ → bSet β} {Γ : β} (hv : ∀ n, Γ ≤ v n ∈ᴮ omega) (n : ℕ) :
    Γ ≤ coordinate (InternalSequenceChoice.sequenceName v) n =ᴮ v n :=
  at_eq (InternalSequenceChoice.sequenceName_function hv)
    (le_top.trans (InternalSequenceChoice.sequenceName_entry v n))

noncomputable def truthName (a : ℕ → β) : bSet β :=
  @set_of_indicator β _ omega (fun i => a i.down)

theorem numeral_mem_truthName (a : ℕ → β) (n : ℕ) : numeral n ∈ᴮ truthName a = a n := by
  rw [mem_unfold]
  apply le_antisymm
  · apply iSup_le; intro i
    change a i.down ⊓ (numeral n =ᴮ numeral i.down) ≤ a n
    by_cases hi : n = i.down
    · rw [hi]; exact inf_le_left
    · exact (inf_le_right.trans (TupleAssignments.check_nat_ne hi).le).trans bot_le
  · apply le_iSup_of_le (ULift.up n)
    change a n ≤ a n ⊓ (numeral n =ᴮ numeral n)
    exact le_inf le_rfl bv_refl

theorem truthName_subset (a : ℕ → β) : (⊤ : β) ≤ truthName a ⊆ᴮ omega := by
  rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
  rw [mem_unfold, inf_iSup_eq]; apply iSup_le; intro i
  exact subst_congr_mem_left' (bv_symm (inf_le_right.trans inf_le_right))
    (le_top.trans (numeral_mem_omega i.down))

theorem omega_subset_ext {A B : bSet β} {Γ : β} (hA : Γ ≤ A ⊆ᴮ omega) (hB : Γ ≤ B ⊆ᴮ omega)
    (he : ∀ n, Γ ⊓ (numeral n ∈ᴮ A) = Γ ⊓ (numeral n ∈ᴮ B)) : Γ ≤ A =ᴮ B := by
  have mono {X Y : bSet β} (hX : Γ ≤ X ⊆ᴮ omega)
      (h : ∀ n, Γ ⊓ (numeral n ∈ᴮ X) ≤ numeral n ∈ᴮ Y) : Γ ≤ X ⊆ᴮ Y := by
    rw [subset_unfold']; apply le_iInf; intro x; rw [← deduction]
    apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
    obtain ⟨i, Θ, hΘ, hΘΔ, hi⟩ := eq_check_of_mem_check hΔ
      (mem_of_mem_subset (hle.trans (inf_le_left.trans hX)) (hle.trans inf_le_right))
    have hx : Θ ≤ numeral i.down ∈ᴮ X := subst_congr_mem_left' hi (hΘΔ.trans (hle.trans inf_le_right))
    exact ⟨Θ, hΘ, hΘΔ, subst_congr_mem_left' (bv_symm hi)
      ((le_inf (hΘΔ.trans (hle.trans inf_le_left)) hx).trans (h i.down))⟩
  exact subset_ext (mono hA (fun n => (he n).le.trans inf_le_right))
    (mono hB (fun n => (he n).ge.trans inf_le_right))

theorem truthName_congr {a b : ℕ → β} {Γ : β} (he : ∀ n, Γ ⊓ a n = Γ ⊓ b n) :
    Γ ≤ truthName a =ᴮ truthName b := by
  apply omega_subset_ext (le_top.trans (truthName_subset a)) (le_top.trans (truthName_subset b))
  intro n; simpa only [numeral_mem_truthName] using he n

theorem truthName_implication (a b : ℕ → β) :
    (⊤ : β) ≤ truthName (fun n => imp (a n) (b n)) =ᴮ
      InternalUltrafilterLogic.implicationSet (truthName a) (truthName b) := by
  apply omega_subset_ext (truthName_subset _) (InternalUltrafilter.complement_subset _)
  intro n
  have hi : numeral n ∈ᴮ truthName a ∩ᴮ InternalUltrafilter.complement (truthName b) =
      (numeral n ∈ᴮ truthName a) ⊓ (numeral n ∈ᴮ InternalUltrafilter.complement (truthName b)) :=
    le_antisymm (le_inf (mem_binary_inter_iff.mp le_rfl).1 (mem_binary_inter_iff.mp le_rfl).2)
      (mem_binary_inter_iff.mpr ⟨inf_le_left, inf_le_right⟩)
  change (⊤ : β) ⊓ (numeral n ∈ᴮ truthName (fun n => imp (a n) (b n))) =
    ⊤ ⊓ (numeral n ∈ᴮ InternalUltrafilter.complement (truthName a ∩ᴮ InternalUltrafilter.complement (truthName b)))
  rw [numeral_mem_truthName,
    InternalUltrafilter.mem_complement, hi, InternalUltrafilter.mem_complement,
    numeral_mem_truthName, numeral_mem_truthName,
    top_unique (numeral_mem_omega n)]
  simp only [top_inf_eq, compl_inf, compl_compl, imp]

theorem pointwise_at {op f g : bSet β} {Γ : β} (hop : Γ ≤ binaryValue omega op)
    (hf : Γ ≤ is_function omega omega f) (hg : Γ ≤ is_function omega omega g) (n : ℕ) :
    Γ ≤ triple (coordinate f n) (coordinate g n) (coordinate (pointwise op f g) n) ∈ᴮ op := by
  have h := at_entry (pointwise_function hop hf hg) n
  rw [pair_mem_pointwise] at h
  exact pointValue_elim hf hg (at_entry hf n) (at_entry hg n) (h.trans inf_le_right)

theorem termSequence_value (t : TermTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ is_function omega omega (v i)) (m : ℕ) (z : bSet β) :
    Γ ⊓ termValue canonical t (fun i => coordinate (v i) m) z =
      Γ ⊓ (z =ᴮ coordinate (termSequence t v) m) := by
  induction t generalizing z with
  | var i =>
    by_cases hi : i < n
    · simp only [termValue, termSequence, dif_pos hi]
    · simp only [termValue, termSequence, dif_neg hi, canonical]
      apply le_antisymm
      · exact le_inf inf_le_left (bv_trans inf_le_right (bv_symm (inf_le_left.trans
          (constant_at (le_top.trans (numeral_mem_omega 0)) m))))
      · exact le_inf inf_le_left (bv_trans inf_le_right (inf_le_left.trans
          (constant_at (le_top.trans (numeral_mem_omega 0)) m)))
  | zero =>
    change Γ ⊓ (z =ᴮ numeral 0) = Γ ⊓ (z =ᴮ coordinate (constantSequence (numeral 0)) m)
    apply le_antisymm
    · exact le_inf inf_le_left (bv_trans inf_le_right (bv_symm (inf_le_left.trans
        (constant_at (le_top.trans (numeral_mem_omega 0)) m))))
    · exact le_inf inf_le_left (bv_trans inf_le_right (inf_le_left.trans
        (constant_at (le_top.trans (numeral_mem_omega 0)) m)))
  | one =>
    change Γ ⊓ (z =ᴮ numeral 1) = Γ ⊓ (z =ᴮ coordinate (constantSequence (numeral 1)) m)
    apply le_antisymm
    · exact le_inf inf_le_left (bv_trans inf_le_right (bv_symm (inf_le_left.trans
        (constant_at (le_top.trans (numeral_mem_omega 1)) m))))
    · exact le_inf inf_le_left (bv_trans inf_le_right (inf_le_left.trans
        (constant_at (le_top.trans (numeral_mem_omega 1)) m)))
  | add t s ht hs =>
    exact binary_composition (le_top.trans (operation_binary (· + ·)))
      (at_mem (termSequence_function t v hv) m) (at_mem (termSequence_function s v hv) m)
      (pointwise_at (le_top.trans (operation_binary (· + ·)))
        (termSequence_function t v hv) (termSequence_function s v hv) m) _ _ ht hs z
  | mul t s ht hs =>
    exact binary_composition (le_top.trans (operation_binary (· * ·)))
      (at_mem (termSequence_function t v hv) m) (at_mem (termSequence_function s v hv) m)
      (pointwise_at (le_top.trans (operation_binary (· * ·)))
        (termSequence_function t v hv) (termSequence_function s v hv) m) _ _ ht hs z

end Scotts.Forcing.InternalUltrapowerCoordinates
end Mod_Scotts_Forcing_InternalUltrapowerCoordinates

section Mod_Scotts_Forcing_PureZFTheory
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Explicit first-order ZF axioms in the membership-only language.  Collection
is used together with separation; no function symbol for the ambient powerset
occurs in these sentences.  Formula contexts are written in de Bruijn order. -/

open Fol

namespace Scotts.Forcing.PureZFTheory

open PureBooleanSyntax

def close : ∀ {n}, Formula n → Formula 0
  | 0, p => p
  | _ + 1, p => close (.all p)

/-- Context `[a]`: `a` has no elements. -/
def isEmpty : Formula 1 := .all (Formula.mem 0 1).neg

/-- Context `[a,b]`: every element of `a` is an element of `b`. -/
def subset : Formula 2 := .all (.imp (Formula.mem 0 1) (Formula.mem 0 2))

/-- Context `[a,b,c]`: `a = b ∪ {c}`. -/
def insert : Formula 3 := .all ((Formula.mem 0 1).iff ((Formula.mem 0 2).disj (Formula.equal 0 3)))

def empty : Formula 0 := isEmpty.ex

def extensionality : Formula 0 := .all (.all (.imp
  (.all ((Formula.mem 0 1).iff (Formula.mem 0 2))) (Formula.equal 0 1)))

def pairing : Formula 0 := .all (.all (Formula.ex (.all
  ((Formula.mem 0 1).iff ((Formula.equal 0 2).disj (Formula.equal 0 3))))))

def union : Formula 0 := .all (Formula.ex (.all
  ((Formula.mem 0 1).iff (Formula.ex ((Formula.mem 0 3).conj (Formula.mem 1 0))))))

def powerset : Formula 0 := .all (Formula.ex (.all
  ((Formula.mem 0 1).iff (.all (.imp (Formula.mem 0 1) (Formula.mem 0 3))))))

/-- A nonempty set has an element disjoint from it. -/
def foundation : Formula 0 := .all (.imp
  (Formula.ex (Formula.mem 0 1))
  (Formula.ex ((Formula.mem 0 1).conj (.all (.imp (Formula.mem 0 2) (Formula.mem 0 1).neg)))))

/-- An inductive set: an empty member and a successor member for each member. -/
def infinity : Formula 0 := .ex ((Formula.ex ((Formula.mem 0 1).conj
  (isEmpty.rename ![0]))).conj
  (.all (.imp (Formula.mem 0 1) (Formula.ex ((Formula.mem 0 2).conj
    (insert.rename ![0, 1, 1]))))))

/-- Context `[z,b,a,parameters]` to `[z,parameters]`. -/
def separationVariables {n} : Fin (n + 1) → Fin (n + 3) :=
  Fin.cases 0 (fun i => i.succ.succ.succ)

def separationBody {n} (p : Formula (n + 1)) : Formula (n + 1) :=
  .ex (.all ((Formula.mem 0 1).iff ((Formula.mem 0 2).conj (p.rename separationVariables))))

def separation {n} (p : Formula (n + 1)) : Formula 0 := close (separationBody p)

/-- Context `[y,x,a,parameters]` to `[y,x,parameters]`. -/
def collectionPremiseVariables {n} : Fin (n + 2) → Fin (n + 3) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ))

/-- Context `[y,x,b,a,parameters]` to `[y,x,parameters]`. -/
def collectionConclusionVariables {n} : Fin (n + 2) → Fin (n + 4) :=
  Fin.cases 0 (Fin.cases 1 (fun i => i.succ.succ.succ.succ))

def collectionBody {n} (p : Formula (n + 2)) : Formula (n + 1) := .imp
  (.all (.imp (Formula.mem 0 1) (Formula.ex (p.rename collectionPremiseVariables))))
  (Formula.ex (.all (.imp (Formula.mem 0 2) (Formula.ex ((Formula.mem 0 2).conj
    (p.rename collectionConclusionVariables))))))

def collection {n} (p : Formula (n + 2)) : Formula 0 := close (collectionBody p)

def theory : SentTheory HereditaryBooleanModel.language :=
  HereditaryBooleanModel.native ''
    ({empty, extensionality, pairing, union, powerset, foundation, infinity} ∪
      {p | (∃ n, ∃ q : Formula (n + 1), p = separation q) ∨
        ∃ n, ∃ q : Formula (n + 2), p = collection q})

end Scotts.Forcing.PureZFTheory
end Mod_Scotts_Forcing_PureZFTheory

section Mod_Scotts_Cohen_BooleanCategory
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Boolean nullity over actual coordinate bases. The definition quantifies
over actual names and uses the proved dense-family genericity value. No
ordinary quotient universe or external identification of its reals is used.
Base extension and union laws are Boolean inequalities. Fresh coordinate
reals show that every nonempty finite cylinder has nullity value bottom. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {α β γ : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β] [NontrivialCompleteBooleanAlgebra γ]

theorem densityValue_homName (e : CompleteLatticeHom α β) (D : bSet α) :
    densityValue (check refinementTable) (homName e D) =
      e (densityValue (check refinementTable) D) := by
  simp only [densityValue_check, map_iInf, map_iSup]
  congr 1
  funext p
  congr 1
  funext q
  rw [← homName_check e (conditionCode q.val), homName_mem]

/-- Every larger-base generic meets the families lifted from a smaller base.
The embeddings need not be injective for this direction. -/
theorem baseGenericValue_comp_le (e : CompleteLatticeHom α β)
    (j : CompleteLatticeHom β γ) (r : bSet γ) :
    baseGenericValue j r ≤ baseGenericValue (j.comp e) r := by
  apply le_iInf
  intro D
  have h := iInf_le (fun E : bSet β =>
    imp (j (densityValue (check refinementTable) E)) (openValue (homName j E) r))
    (homName e D)
  simpa only [baseGenericValue, densityValue_homName, homName_comp,
    CompleteLatticeHom.comp_apply] using h

/-- The truth value that no real generic over this actual base satisfies `E`.
Neither realhood nor genericity is assumed globally of the quantified names. -/
noncomputable def nullOverValue (j : CompleteLatticeHom α β)
    (E : bSet β → β) : β :=
  ⨅ r : bSet β, imp ((r ⊆ᴮ omega) ⊓ baseGenericValue j r) (E r)ᶜ

theorem le_nullOverValue_iff (j : CompleteLatticeHom α β) (E : bSet β → β) (Γ : β) :
    Γ ≤ nullOverValue j E ↔ ∀ r : bSet β,
      Γ ⊓ ((r ⊆ᴮ omega) ⊓ baseGenericValue j r) ≤ (E r)ᶜ := by
  simp only [nullOverValue, le_iInf_iff, ← _root_.deduction]

theorem nullOverValue_antitone (j : CompleteLatticeHom α β)
    {E F : bSet β → β} (h : ∀ r, E r ≤ F r) :
    nullOverValue j F ≤ nullOverValue j E := by
  apply (le_nullOverValue_iff j E _).mpr
  intro r
  exact ((le_nullOverValue_iff j F _).mp le_rfl r).trans (compl_le_compl (h r))

theorem nullOverValue_comp_le (e : CompleteLatticeHom α β)
    (j : CompleteLatticeHom β γ) (E : bSet γ → γ) :
    nullOverValue (j.comp e) E ≤ nullOverValue j E := by
  apply (le_nullOverValue_iff j E _).mpr
  intro r
  exact (inf_le_inf_left _ (inf_le_inf_left _ (baseGenericValue_comp_le e j r))).trans
    ((le_nullOverValue_iff (j.comp e) E _).mp le_rfl r)

/-- The fixed-base law holds for arbitrary indexed unions, hence in particular
for countable unions. Changing the base is handled separately above. -/
theorem nullOverValue_iSup {K : Sort*} (j : CompleteLatticeHom α β)
    (E : K → bSet β → β) :
    nullOverValue j (fun r => ⨆ k, E k r) = ⨅ k, nullOverValue j (E k) := by
  apply le_antisymm
  · exact le_iInf fun k => nullOverValue_antitone j (fun r => le_iSup (fun k => E k r) k)
  · apply (le_nullOverValue_iff j _ _).mpr
    intro r
    rw [compl_iSup]
    apply le_iInf
    intro k
    exact (inf_le_inf_right _ (iInf_le _ k)).trans
      ((le_nullOverValue_iff j (E k) _).mp le_rfl r)

variable {I : Type}

theorem baseGenericValue_coordinate_mono {s t : Set I} (hst : s ⊆ t)
    (r : bSet (Algebra I)) :
    baseGenericValue (coordinateHom t) r ≤ baseGenericValue (coordinateHom s) r := by
  let e := supportedHom t (coordinateHom s)
    (fun b => (coordinateProjection_preimage_supported s b.val).mono hst)
  have he : (coordinateHom t).comp e = coordinateHom s := by
    apply CompleteLatticeHom.ext
    intro b
    exact coordinateEmbed_supportedHom t (coordinateHom s) _ b
  rw [← he]
  exact baseGenericValue_comp_le e (coordinateHom t) r

theorem nullOverValue_coordinate_mono {s t : Set I} (hst : s ⊆ t)
    (E : bSet (Algebra I) → Algebra I) :
    nullOverValue (coordinateHom s) E ≤ nullOverValue (coordinateHom t) E := by
  apply (le_nullOverValue_iff _ _ _).mpr
  intro r
  exact (inf_le_inf_left _ (inf_le_inf_left _ (baseGenericValue_coordinate_mono hst r))).trans
    ((le_nullOverValue_iff (coordinateHom s) E _).mp le_rfl r)

/-- No positive Boolean condition can assert that a finite cylinder has no
generic point over a countable coordinate base. The witness is chosen fresh
also from the support of that proposed positive condition. -/
theorem nullOverValue_pattern_eq_bot [Uncountable I] (s : Set I) (hs : s.Countable)
    (q : Condition ℕ) :
    nullOverValue (coordinateHom s) (fun r => bitPattern (nameBits r) q) = ⊥ := by
  classical
  let Γ := nullOverValue (coordinateHom s) (fun r => bitPattern (nameBits r) q)
  apply not_ne_iff.mp
  intro hne
  have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨t, ht, hsupport⟩ := exists_countable_support Γ
  obtain ⟨e, he, hreal, _⟩ := exists_fresh_coordinateReal (s ∪ t) (hs.union ht)
  have hgen : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom s) (coordinateReal e) :=
    (baseGenericValue_top_iff _ _).mpr
      (relativeGenericOver_coordinateReal s e (fun n hn => he n (Or.inl hn)))
  have havoid : Γ ≤ (bitPattern (nameBits (coordinateReal e)) q)ᶜ := by
    have h := (le_nullOverValue_iff (coordinateHom s) _ Γ).mp le_rfl (coordinateReal e)
    exact (le_inf le_rfl (le_top.trans (le_inf hreal hgen))).trans h
  have hpat : bitPattern (nameBits (coordinateReal e)) q = coordinateRealHom e q.value := by
    rw [← patternValue_eq_bitPattern]
    exact patternValue_of_hom_bits (coordinateRealHom e) (coordinateReal e)
      (fun n => by rw [coordinateReal, nameBits_realName, coordinateRealHom_coordinateBit]) q
  rw [hpat] at havoid
  have hjpos : ⊥ < coordinateRealHom e q.value := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    exact (ne_of_gt q.value_pos) ((coordinateRealHom_injective e)
      (hz.trans (map_bot (coordinateRealHom e)).symm))
  have hdisj : Disjoint t (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    exact he n (Or.inr hi)
  have hpos := supported_inf_pos hdisj hsupport
    (coordinateProjection_preimage_supported _ _) hΓ hjpos
  exact not_le_of_gt hpos ((inf_le_inf_right _ havoid).trans_eq compl_inf_eq_bot)

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanCategory


