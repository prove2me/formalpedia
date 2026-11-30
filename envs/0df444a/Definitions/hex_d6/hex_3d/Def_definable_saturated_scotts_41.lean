-- Prove2me | Definitions.hex_d6.hex_3d.Def_definable_saturated_scotts_41
-- name    : definable_saturated_scotts_41
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:32:09.004198+00:00
-- url     : https://prove2.me/theorems/d63d49f4-5308-5c1e-96ca-809a87c310d5
-- title:
--   Definable saturated arithmetic: forcing and category library (part 41)
-- statement:
--   Part 41 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductRealInputTransforms, Scotts.Cohen.RelativeCosetTreeInvariants, Scotts.Forcing.SignedSaturation, Scotts.Cohen.UniformizationTransfer, Scotts.Cohen.ArithmeticGraphCategory, Scotts.Cohen.BooleanRefinedDecision, Scotts.Cohen.ProductBooleanFlipCoverCore, Scotts.Cohen.RelativeCosetTreeValidity, ... (13 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_4f.hex_99.Def_definable_saturated_scotts_40
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Logic.Denumerable
import Mathlib.Logic.Equiv.Bool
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
import Mathlib.Order.SetNotation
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

section Mod_Scotts_Cohen_ProductRealInputTransforms
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Input symmetries of product category nullity

Fresh actual reals over each enlarged product base let top-generic tests
compute its full nullity value, including below arbitrary conditions. Ground
bit masks and coordinate permutations preserve these tests. Consequently
they preserve the actual product category ideal. The entire left factor
remains in each base; no closure, CH, or chain condition on the product is
needed for these input symmetries.
-/

namespace Scotts.Cohen.ProductRealInputTransforms

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Scotts.Forcing OpenReading ProductAlgebra
open ProductCoordinateFactors ProductCategoryIdeal
open scoped Flypitch

variable {I X : Type} [Uncountable I] [TopologicalSpace X] [Nonempty X]

/-- An extensional real transformation preserving genericity over every
enlarged countable base preserves nullity in the pullback direction. -/
theorem nullValue_transform_le
    (T : bSet (ProductAlgebra.Algebra X (Set I)) → bSet (ProductAlgebra.Algebra X (Set I)))
    (hT : ∀ r t, r =ᴮ t ≤ T r =ᴮ T t)
    (hreal : ∀ r, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ T r ⊆ᴮ omega)
    (hgen : ∀ S : Set I, S.Countable → ∀ r,
      MeetsBaseDenseNames (embedding (X := X) S) r → MeetsBaseDenseNames (embedding S) (T r))
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) : nullValue E ≤ nullValue (fun r => E (T r)) := by
  have hTE : B_ext (fun r => E (T r)) := fun r t =>
    (inf_le_inf_right _ (hT r t)).trans (hE (T r) (T t))
  apply iSup_le
  intro S
  obtain ⟨e, _, hg⟩ := ProductFreshGenerics.exists_fresh_real (X := X) S.val S.property
  apply le_trans _ (nullOverValue_le_nullValue (X := X) S.val S.property _)
  apply le_nullOverValue_of_top_tests (embedding (X := X) S.val) _ hTE
    (ProductRealPairGenerics.coordinateReal (X := X) e)
    (ProductRealPairGenerics.coordinateReal_real (X := X) e) hg
  intro r _ hr
  have htg : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤
      baseGenericValue (embedding (X := X) S.val) (T r) :=
    (baseGenericValue_top_iff _ _).mpr (hgen S.val S.property r hr)
  exact (le_inf le_rfl (le_top.trans (le_inf (hreal r) htg))).trans
    ((le_nullOverValue_iff (embedding (X := X) S.val) E _).mp le_rfl (T r))

/-- A genericity-preserving inverse on actual real names gives equality.
The inverse need only be used on top-real generic test names. -/
theorem nullValue_transform_eq
    (T U : bSet (ProductAlgebra.Algebra X (Set I)) → bSet (ProductAlgebra.Algebra X (Set I)))
    (hT : ∀ r t, r =ᴮ t ≤ T r =ᴮ T t)
    (hreal : ∀ r, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ T r ⊆ᴮ omega)
    (hgen : ∀ S : Set I, S.Countable → ∀ r,
      MeetsBaseDenseNames (embedding (X := X) S) r → MeetsBaseDenseNames (embedding S) (T r))
    (huReal : ∀ r, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ U r ⊆ᴮ omega)
    (huGen : ∀ S : Set I, S.Countable → ∀ r,
      MeetsBaseDenseNames (embedding (X := X) S) r → MeetsBaseDenseNames (embedding S) (U r))
    (hinverse : ∀ r, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ T (U r) =ᴮ r)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) : nullValue (fun r => E (T r)) = nullValue E := by
  apply le_antisymm _ (nullValue_transform_le T hT hreal hgen E hE)
  apply iSup_le
  intro S
  obtain ⟨e, _, hg⟩ := ProductFreshGenerics.exists_fresh_real (X := X) S.val S.property
  apply le_trans _ (nullOverValue_le_nullValue (X := X) S.val S.property E)
  apply le_nullOverValue_of_top_tests (embedding (X := X) S.val) E hE
    (ProductRealPairGenerics.coordinateReal (X := X) e)
    (ProductRealPairGenerics.coordinateReal_real (X := X) e) hg
  intro r hr hgr
  have htg : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤
      baseGenericValue (embedding (X := X) S.val) (U r) :=
    (baseGenericValue_top_iff _ _).mpr (huGen S.val S.property r hgr)
  have havoid := (le_inf le_rfl (le_top.trans (le_inf (huReal r) htg))).trans
    ((le_nullOverValue_iff (embedding (X := X) S.val) (fun r => E (T r)) _).mp le_rfl (U r))
  have he := ext_inf_eq_of_eq hE (T (U r)) r ⊤ (hinverse r hr)
  simp only [top_inf_eq] at he
  rwa [he] at havoid

/-- Every ground mask is allowed, including infinite masks. -/
theorem nullValue_toggle (A : Set ℕ)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) : nullValue (fun r => E (toggleReal A r)) = nullValue E := by
  apply nullValue_transform_eq (toggleReal A) (toggleReal A)
    (fun _ _ => toggleReal_congr A le_rfl) (toggleReal_real A)
    (fun S _ r hr => relative_generic_toggle (embedding (X := X) S) A r hr)
    (toggleReal_real A)
    (fun S _ r hr => relative_generic_toggle (embedding (X := X) S) A r hr) _ E hE
  intro r hr
  rw [toggleReal_twice]
  exact bv_symm (eq_realName_of_subset_omega hr)

theorem nullValue_finiteFlipName (n : ℕ)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) : nullValue (fun r => E (finiteFlipName n r)) = nullValue E :=
  nullValue_toggle _ E hE

theorem nullValue_infiniteFlipName
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) : nullValue (fun r => E (infiniteFlipName r)) = nullValue E :=
  nullValue_toggle _ E hE

theorem nullValue_tailFlipName (n : ℕ)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) : nullValue (fun r => E (tailFlipName n r)) = nullValue E :=
  nullValue_toggle _ E hE

theorem nullValue_reindex (π : ℕ ≃ ℕ)
    (E : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hE : B_ext E) : nullValue (fun r => E (reindexReal π r)) = nullValue E :=
  nullValue_transform_eq (I := I) (X := X) (reindexReal π) (reindexReal π.symm)
    (fun _ _ => reindexReal_congr π le_rfl)
    (fun r => realName_subset_omega (fun n => nameBits r (π n)))
    (fun S _ r hr => relative_generic_reindex (embedding (X := X) S) π r hr)
    (fun r => realName_subset_omega (fun n => nameBits r (π.symm n)))
    (fun S _ r hr => relative_generic_reindex (embedding (X := X) S) π.symm r hr)
    (fun r hr => reindexReal_equiv_inverse π r hr) E hE

/-- Transposition of the two interleaved inputs preserves the actual
product pair-category nullity value. -/
theorem nullValue_pair_transpose
    (R : bSet (ProductAlgebra.Algebra X (Set I)) →
      bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x)) :
    nullValue (ProductRealPairGenerics.pairPredicate (fun x y => R y x)) =
      nullValue (ProductRealPairGenerics.pairPredicate R) := by
  have h := nullValue_reindex realPairSwapIndex (ProductRealPairGenerics.pairPredicate R)
    (ProductRealPairGenerics.pairPredicate_ext R hl hr)
  change nullValue (fun r => R (realPairRow true r) (realPairRow false r)) =
    nullValue (ProductRealPairGenerics.pairPredicate R)
  simpa only [ProductRealPairGenerics.pairPredicate, realPairRow_swap,
    Bool.not_false, Bool.not_true] using h

end Scotts.Cohen.ProductRealInputTransforms
end Mod_Scotts_Cohen_ProductRealInputTransforms

section Mod_Scotts_Cohen_RelativeCosetTreeInvariants
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Algebraic invariants of the actual shared tree

Every positive simultaneous reading of a native-prefix history is coherent
and has injective source and target rows. This is proved by well-founded
induction from the actual mixed-step computation law, without semantic
validity assumptions. An ancestor task is read only on a positive refinement
when extracting its native algebraic properties.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeInvariants

open Scotts.Forcing RelativeCosetTree RelativeCosetTreeConstruction
open ProductRelativeOrbit RelativeConjugacyKernels
open CollapsedRequirementSchedule CollapseCountableRecursion

variable {I T : Type}

theorem goodHistory_of_pairwise {K : Type*} [LinearOrder K]
    (n : K → NodeData I T) (bits : K → Bool)
    (h : ∀ β γ : K, β < γ → (n γ).map.Extends (n β).map ∧
      (∀ ε, (n γ).edge ε ≠ historySource n bits β) ∧
      (n γ).target ≠ historyTarget n β) : GoodHistory n bits := by
  refine ⟨?_, ?_, ?_⟩
  · intro β γ hle
    rcases lt_or_eq_of_le hle with hlt | heq
    · exact (h β γ hlt).1
    · subst γ
      exact (n β).map.extends_refl
  · intro β γ heq
    rcases lt_trichotomy β γ with hlt | hequal | hgt
    · exact False.elim ((h β γ hlt).2.1 (bits γ) heq.symm)
    · exact hequal
    · exact False.elim ((h γ β hgt).2.1 (bits β) heq)
  · intro β γ heq
    rcases lt_trichotomy β γ with hlt | hequal | hgt
    · exact False.elim ((h β γ hlt).2.2 heq.symm)
    · exact hequal
    · exact False.elim ((h γ β hgt).2.2 heq)

local instance treeInvariantsCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable {O : Type} [LinearOrder O] [Uncountable I] [WellFoundedLT O]
  [∀ α : O, Countable (Set.Iio α)]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (tasks : O → TotalName hI)

/-- The joint well-founded invariant: histories are good, and every
positive output label extends that history and captures its labelled task. -/
theorem nativeNode_invariants (α : O) :
    ∀ (s : Prefix α) (n : Set.Iio α → NodeData I T)
      {Γ : 𝔹_collapse.{0}}, ⊥ < Γ →
      (∀ β : Set.Iio α, Γ ≤
        (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
          (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) (n β))) →
      GoodHistory n s ∧
        ∀ (x : I) (z : NodeData I T),
          Γ ≤ (tasks α).val =ᴮ check (code hI x) →
          Γ ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
            check (code (nodeBound hI hT) z) →
          (∀ β, z.map.Extends (n β).map) ∧ x ∈ z.map.coordinates ∧
            (∀ ε, z.edge ε ∉ Set.range (historySource n s)) ∧
            z.target ∉ Set.range (historyTarget n) := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro s n Γ hΓ hn
    have hp (β γ : Set.Iio α) (hβγ : β < γ) :
        (n γ).map.Extends (n β).map ∧
          (∀ ε, (n γ).edge ε ≠ historySource n s β) ∧
          (n γ).target ≠ historyTarget n β := by
      let ng : Set.Iio γ.val → NodeData I T :=
        fun δ => n ⟨δ.val, lt_trans δ.property γ.property⟩
      obtain ⟨x, Δ, hΔ, hΔΓ, hx⟩ :=
        exists_local_decode hI (tasks γ.val).val hΓ (le_top.trans (tasks γ.val).property)
      have hng : ∀ δ : Set.Iio γ.val, Δ ≤
          (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks δ.val
            (restrictPrefix δ.property (restrictPrefix γ.property s))).val =ᴮ
              check (code (nodeBound hI hT) (ng δ)) := by
        intro δ
        exact hΔΓ.trans (hn ⟨δ.val, lt_trans δ.property γ.property⟩)
      have hr := (ih γ.val γ.property (restrictPrefix γ.property s) ng hΔ hng).2
        x (n γ) hx (hΔΓ.trans (hn γ))
      refine ⟨hr.1 ⟨β.val, hβγ⟩, ?_, ?_⟩
      · intro ε heq
        apply hr.2.2.1 ε
        exact ⟨⟨β.val, hβγ⟩, heq.symm⟩
      · intro heq
        apply hr.2.2.2
        exact ⟨⟨β.val, hβγ⟩, heq.symm⟩
    have hg : GoodHistory n s := goodHistory_of_pairwise n s hp
    refine ⟨hg, ?_⟩
    intro x z hx hz
    exact nativeStep_extends hI hT t₀ F hF name a hinside houtside s n x hg z hΓ
      (bv_trans (bv_symm (nativeNode_computes hI hT x₀ t₀ F hF name a hinside houtside
        tasks α s x n hx hn)) hz)

theorem nativeHistory_good (α : O) (s : Prefix α) (n : Set.Iio α → NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hn : ∀ β : Set.Iio α, Γ ≤
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) (n β))) :
    GoodHistory n s :=
  (nativeNode_invariants hI hT x₀ t₀ F hF name a hinside houtside tasks α s n hΓ hn).1

theorem nativeNode_extends (α : O) (s : Prefix α) (n : Set.Iio α → NodeData I T)
    {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hn : ∀ β : Set.Iio α, Γ ≤
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) (n β)))
    (x : I) (z : NodeData I T)
    (hx : Γ ≤ (tasks α).val =ᴮ check (code hI x))
    (hz : Γ ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
      check (code (nodeBound hI hT) z)) :
    (∀ β, z.map.Extends (n β).map) ∧ x ∈ z.map.coordinates ∧
      (∀ ε, z.edge ε ∉ Set.range (historySource n s)) ∧
      z.target ∉ Set.range (historyTarget n) :=
  (nativeNode_invariants hI hT x₀ t₀ F hF name a hinside houtside tasks α s n hΓ hn).2
    x z hx hz

/-- Two positively labelled stages along one native prefix are coherent
and fresh. The remaining ancestors and the later task are read only inside
the proof, on common positive refinements. -/
theorem nativeNode_labels_properties {α β : O} (hαβ : α < β) (s : Prefix β)
    (z w : NodeData I T) {Γ : 𝔹_collapse.{0}} (hΓ : ⊥ < Γ)
    (hz : Γ ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α
      (restrictPrefix hαβ s)).val =ᴮ check (code (nodeBound hI hT) z))
    (hw : Γ ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β s).val =ᴮ
      check (code (nodeBound hI hT) w)) :
    w.map.Extends z.map ∧ (∀ ε, w.edge ε ≠ z.edge (s ⟨α, hαβ⟩)) ∧
      w.target ≠ z.target := by
  obtain ⟨n, Δ, hΔ, hΔΓ, hn⟩ :=
    CollapsedRequirementPrefixes.exists_local_decode_countable (nodeBound hI hT)
      (fun γ : Set.Iio β =>
        (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks γ.val
          (restrictPrefix γ.property s)).val) hΓ
      (fun γ => le_top.trans (nativeNode_mem hI hT x₀ t₀ F hF name a hinside houtside
        tasks γ.val (restrictPrefix γ.property s)))
  obtain ⟨x, Θ, hΘ, hΘΔ, hx⟩ :=
    exists_local_decode hI (tasks β).val hΔ (le_top.trans (tasks β).property)
  have hr := nativeNode_extends hI hT x₀ t₀ F hF name a hinside houtside tasks β s n
    hΘ (fun γ => hΘΔ.trans (hn γ)) x w hx ((hΘΔ.trans hΔΓ).trans hw)
  have hnz : n ⟨α, hαβ⟩ = z := local_decode_unique (nodeBound hI hT)
    (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α
      (restrictPrefix hαβ s)).val hΔ (hn ⟨α, hαβ⟩) (hΔΓ.trans hz)
  refine ⟨hnz ▸ hr.1 ⟨α, hαβ⟩, ?_, ?_⟩
  · intro ε heq
    apply hr.2.2.1 ε
    refine ⟨⟨α, hαβ⟩, ?_⟩
    change (n ⟨α, hαβ⟩).edge (s ⟨α, hαβ⟩) = w.edge ε
    rw [hnz]
    exact heq.symm
  · intro heq
    apply hr.2.2.2
    refine ⟨⟨α, hαβ⟩, ?_⟩
    change (n ⟨α, hαβ⟩).target = w.target
    rw [hnz]
    exact heq.symm

end Scotts.Cohen.RelativeCosetTreeInvariants
end Mod_Scotts_Cohen_RelativeCosetTreeInvariants

section Mod_Scotts_Forcing_SignedSaturation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countable Boolean-signed constraints follow from the actual literal
saturation predicate. Each sign is encoded by a genuine mixed positive/negative
row, so no external choice of its truth value is assumed. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.SignedSaturation

open ArithmeticRowValues SaturationExtraction InternalRowNormalization
open BooleanArithmeticTruth BooleanArithmeticCongruence AssignmentLocalization
open ArithmeticFormulaCertificates ArithmeticSyntaxGrounding TupleAssignments
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem biimp_restricted {Γ a b : β} (h : Γ ≤ _root_.biimp a b) : Γ ⊓ a = Γ ⊓ b := by
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans inf_le_left)) inf_le_right).trans bv_imp_elim)
  · exact le_inf inf_le_left ((le_inf (inf_le_left.trans (h.trans inf_le_right)) inf_le_right).trans bv_imp_elim)

theorem biimp_true {Γ a : β} (b : β) (hb : Γ ≤ b) :
    Γ ⊓ _root_.biimp b a = Γ ⊓ a := by
  apply le_antisymm
  · exact le_inf inf_le_left ((le_inf (inf_le_right.trans inf_le_left) (inf_le_left.trans hb)).trans bv_imp_elim)
  · exact le_inf inf_le_left (le_inf (inf_le_right.trans le_sup_right) ((inf_le_left.trans hb).trans le_sup_right))

theorem biimp_false {Γ a : β} (b : β) (hb : Γ ≤ bᶜ) :
    Γ ⊓ _root_.biimp b a = Γ ⊓ aᶜ := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_compl_iff_disjoint_left.mpr; apply disjoint_iff_inf_le.mpr
    exact bv_absurd _ ((le_inf (inf_le_right.trans (inf_le_right.trans inf_le_right)) inf_le_left).trans bv_imp_elim)
      (inf_le_right.trans (inf_le_left.trans hb))
  · exact le_inf inf_le_left (le_inf ((inf_le_left.trans hb).trans le_sup_left) (inf_le_right.trans le_sup_left))

theorem split_restricted_eq {Γ a b c : β}
    (hy : (Γ ⊓ c) ⊓ a = (Γ ⊓ c) ⊓ b)
    (hn : (Γ ⊓ cᶜ) ⊓ a = (Γ ⊓ cᶜ) ⊓ b) : Γ ⊓ a = Γ ⊓ b := by
  calc Γ ⊓ a = ((Γ ⊓ c) ⊓ a) ⊔ ((Γ ⊓ cᶜ) ⊓ a) := by rw [← inf_sup_right, sup_inf_inf_compl]
    _ = ((Γ ⊓ c) ⊓ b) ⊔ ((Γ ⊓ cᶜ) ⊓ b) := congrArg₂ (· ⊔ ·) hy hn
    _ = Γ ⊓ b := by rw [← inf_sup_right, sup_inf_inf_compl]

theorem standard_valid (D : bSet β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ D) : Γ ≤ validRow D (standardCode p v) := by
  apply le_iSup_of_le (formulaName p)
  apply le_iSup_of_le (check (domainP n))
  apply le_iSup_of_le (tupleGraph v)
  apply le_inf bv_refl
  apply le_inf
  · rw [formulaCodeValue_eq_catalogue]
    exact le_top.trans (formulaName_mem_catalogue p)
  · exact le_inf (subst_congr_mem_left' (le_top.trans (bv_symm (domainP_check_ofNat n)))
      (le_top.trans (ArithmeticOperations.numeral_mem_omega n))) (tupleGraph_assignment D v hv)

noncomputable def signedRow (b : β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) : bSet β :=
  two_term_mixture b bᶜ inf_compl_eq_bot (standardCode p v) (standardCode (.imp p .falsum) v)

theorem signed_valid (D : bSet β) (b : β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hv : ∀ i, Γ ≤ v i ∈ᴮ D) : Γ ≤ validRow D (signedRow b p v) := by
  have he := mixing_lemma_two_term b bᶜ inf_compl_eq_bot (standardCode p v) (standardCode (.imp p .falsum) v)
  have hy : Γ ⊓ b ≤ validRow D (signedRow b p v) :=
    bv_rw' (inf_le_right.trans he.1) (h_congr := validRow_ext D)
      (H_new := standard_valid D p v (fun i => inf_le_left.trans (hv i)))
  have hn : Γ ⊓ bᶜ ≤ validRow D (signedRow b p v) :=
    bv_rw' (inf_le_right.trans he.2) (h_congr := validRow_ext D)
      (H_new := standard_valid D (.imp p .falsum) v (fun i => inf_le_left.trans (hv i)))
  exact (show Γ = (Γ ⊓ b) ⊔ (Γ ⊓ bᶜ) from sup_inf_inf_compl.symm).le.trans (sup_le hy hn)

theorem signed_truth (C : Code β) (b : β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β)
    (x : bSet β) {Γ : β} (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hx : Γ ≤ x ∈ᴮ C.domain) :
    Γ ⊓ ArithmeticRowValues.rowTruth C (signedRow b p v) x =
      Γ ⊓ _root_.biimp b (formulaTruth C p (Fin.snoc v x)) := by
  have he := mixing_lemma_two_term b bᶜ inf_compl_eq_bot (standardCode p v) (standardCode (.imp p .falsum) v)
  apply split_restricted_eq (c := b)
  · exact (ArithmeticCheckSets.restricted_extensional (rowTruth_ext_row C x) (inf_le_right.trans he.1)).trans
      ((standard_truth C p v x (fun i => inf_le_left.trans (hv i)) (inf_le_left.trans hx)).trans
        (biimp_true b (show Γ ⊓ b ≤ b from inf_le_right)).symm)
  · have hn := (ArithmeticCheckSets.restricted_extensional (rowTruth_ext_row C x) (inf_le_right.trans he.2)).trans
      (standard_truth C (.imp p .falsum) v x (fun i => inf_le_left.trans (hv i)) (inf_le_left.trans hx))
    simp only [formulaTruth, imp, sup_bot_eq] at hn
    exact hn.trans (biimp_false b (show Γ ⊓ bᶜ ≤ bᶜ from inf_le_right)).symm

theorem realize_signed_witnesses (C : Code β) (n : ℕ → ℕ) (p : ℕ → FormulaTree)
    (v : (i : ℕ) → Fin (n i) → bSet β) (b : ℕ → β) {Γ : β}
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hv : ∀ i j, Γ ≤ v i j ∈ᴮ C.domain)
    (hfin : ∀ k : ℕ, ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ⊓ formulaTruth C (p i) (Fin.snoc (v i) x) = Γ ⊓ b i) :
    ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i, Γ ⊓ formulaTruth C (p i) (Fin.snoc (v i) x) = Γ ⊓ b i := by
  let r (i : ℕ) := signedRow (b i) (p i) (v i)
  have hfinit : ∀ k, ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ≤ ArithmeticRowValues.rowTruth C (r i) x := by
    intro k
    obtain ⟨x, hx, hp⟩ := hfin k
    refine ⟨x, hx, ?_⟩
    intro i hi
    have hb := ArithmeticCheckSets.biimp_of_restricted (hp i hi).symm
    exact ((le_inf le_rfl hb).trans_eq (signed_truth C (b i) (p i) (v i) x (hv i) hx).symm).trans inf_le_right
  obtain ⟨x, hx, hr⟩ := realize_row_names C r hsat (fun i => signed_valid C.domain (b i) (p i) (v i) (hv i)) hfinit
  refine ⟨x, hx, ?_⟩
  intro i
  exact (biimp_restricted (((le_inf le_rfl (hr i)).trans_eq
    (signed_truth C (b i) (p i) (v i) x (hv i) hx)).trans inf_le_right)).symm

/-- Exact inequality interface for finite satisfiability, allowing arbitrary
Boolean signs and mixed finite parameter tuples. -/
theorem realize_signed_rows (C : Code β) (n : ℕ → ℕ) (p : ℕ → FormulaTree)
    (v : (i : ℕ) → Fin (n i) → bSet β) (b : ℕ → β) {Γ : β}
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hv : ∀ i j, Γ ≤ v i j ∈ᴮ C.domain)
    (hfin : ∀ K : ℕ, Γ ≤ ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓
      ⨅ i : Fin K, _root_.biimp (b i.val) (formulaTruth C (p i.val) (Fin.snoc (v i.val) x))) :
    ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i, Γ ⊓ formulaTruth C (p i) (Fin.snoc (v i) x) = Γ ⊓ b i := by
  apply realize_signed_witnesses C n p v b hsat hv
  intro k
  have hext : B_ext (fun x : bSet β => (x ∈ᴮ C.domain) ⊓
      ⨅ i : Fin (k + 1), _root_.biimp (b i.val) (formulaTruth C (p i.val) (Fin.snoc (v i.val) x))) :=
    B_ext_inf B_ext_mem_left (B_ext_iInf (h := fun i =>
      B_ext_inf (B_ext_imp (h₁ := B_ext_const) (h₂ := formula_last_ext C (p i.val) (v i.val)))
        (B_ext_imp (h₁ := formula_last_ext C (p i.val) (v i.val)) (h₂ := B_ext_const))))
  obtain ⟨x, hx⟩ := exists_convert (hfin (k + 1)) hext
  refine ⟨x, hx.trans inf_le_left, ?_⟩
  intro i hi
  exact (biimp_restricted (hx.trans (inf_le_right.trans (iInf_le _ ⟨i, Nat.lt_succ_of_le hi⟩)))).symm

theorem realize_signed_rows_formula (C : Code β) (n : ℕ → ℕ) (p : ℕ → FormulaTree)
    (v : (i : ℕ) → Fin (n i) → bSet β) (b : ℕ → β) {Γ : β}
    (hsat : Γ ≤ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil)))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Saturation.saturatedFormula) .nil)
    (hv : ∀ i j, Γ ≤ v i j ∈ᴮ C.domain)
    (hfin : ∀ K : ℕ, Γ ≤ ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓
      ⨅ i : Fin K, _root_.biimp (b i.val) (formulaTruth C (p i.val) (Fin.snoc (v i.val) x))) :
    ∃ x : bSet β, Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i, Γ ⊓ formulaTruth C (p i) (Fin.snoc (v i) x) = Γ ⊓ b i :=
  realize_signed_rows C n p v b (hsat.trans_eq (saturatedFormula_realize C)) hv hfin

end Scotts.Forcing.SignedSaturation
end Mod_Scotts_Forcing_SignedSaturation

section Mod_Scotts_Cohen_UniformizationTransfer
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Simultaneous transport of the input and its describing real. Definable
witnesses remain in the full ambient Boolean semantics throughout. Local
conjugacy transports genuine unique-definition existence, rather than an
unsupported intermediate-universe claim about the witness itself. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.UniformizationTransfer

open Scotts.Forcing GroundStructure UniformizationReading OpenReading
variable {I α : Type} [Uncountable I] [NontrivialCompleteBooleanAlgebra α]

theorem two_predicate_transfer
    (j k : CompleteLatticeHom α (Algebra I)) (hk : Function.Injective k)
    (s t : Set I) (hs : s.Countable) (ht : t.Countable)
    (hjs : ∀ a, Supports s (j a).val) (hkt : ∀ a, Supports t (k a).val)
    (E : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hEx : ∀ r, B_ext (fun x => E x r)) (hEr : ∀ x, B_ext (E x))
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a, j a = k a → σ (k a) = k a) →
      ∀ x r, E (mapName σ x) (mapName σ r) = σ (E x r))
    (x r : bSet α) (b : α) (hb : E (homName k x) (homName k r) = k b) :
    E (homName j x) (homName j r) = j b := by
  apply eq_of_dense_local_agreement
  intro Γ hΓ
  obtain ⟨q, σ, hq, hqΓ, hlocal, hcommon⟩ :=
    exists_local_embedding_conjugacy j k hk s t hs ht hjs hkt Γ hΓ
  have hx := mapName_homName_eq_of_local_agreement σ k j q hlocal x
  have hr := mapName_homName_eq_of_local_agreement σ k j q hlocal r
  refine ⟨q, hq, hqΓ, ?_⟩
  calc
    q ⊓ E (homName j x) (homName j r) =
        q ⊓ E (mapName σ (homName k x)) (homName j r) :=
      (ext_inf_eq_of_eq (hEx _) _ _ q hx).symm
    _ = q ⊓ E (mapName σ (homName k x)) (mapName σ (homName k r)) :=
      (ext_inf_eq_of_eq (hEr _) _ _ q hr).symm
    _ = q ⊓ σ (E (homName k x) (homName k r)) := by rw [hcov σ hcommon]
    _ = q ⊓ σ (k b) := by rw [hb]
    _ = q ⊓ j b := hlocal b

omit [Uncountable I] in
theorem reference_value_supported (T : Set I) (s : Set T)
    (E : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hEx : ∀ r, B_ext (fun x => E x r)) (hEr : ∀ x, B_ext (E x))
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ x r, E (mapName σ x) (mapName σ r) = σ (E x r))
    (x r : bSet (Algebra T)) :
    ∃ b : Algebra T, E (homName (coordinateHom T) x) (homName (coordinateHom T) r) =
      coordinateHom T b := by
  have hsupport : Supports T
      (E (homName (coordinateHom T) x) (homName (coordinateHom T) r)).val := by
    apply supports_of_toggle_fixed
    intro i hi
    have hlocal (a : Algebra T) :
        (⊤ : Algebra I) ⊓ toggleAuto i (coordinateHom T a) = ⊤ ⊓ coordinateHom T a := by
      rw [toggleAuto_eq_of_support (coordinateProjection_preimage_supported T _) hi]
    have hx := mapName_homName_eq_of_local_agreement (toggleAuto i)
      (coordinateHom T) (coordinateHom T) ⊤ hlocal x
    have hr := mapName_homName_eq_of_local_agreement (toggleAuto i)
      (coordinateHom T) (coordinateHom T) ⊤ hlocal r
    have he := (ext_inf_eq_of_eq (hEx (mapName (toggleAuto i) (homName (coordinateHom T) r)))
      _ _ ⊤ hx).trans
      (ext_inf_eq_of_eq (hEr (homName (coordinateHom T) x)) _ _ ⊤ hr)
    simp only [top_inf_eq] at he
    rw [hcov (toggleAuto i) (fun a =>
      toggleAuto_eq_of_support (coordinateProjection_preimage_supported T _) hi)] at he
    exact he
  exact ⟨(coordinateFactorIso T).symm ⟨_, hsupport⟩,
    (coordinateEmbed_factorIso_symm T
      ⟨E (homName (coordinateHom T) x) (homName (coordinateHom T) r), hsupport⟩).symm⟩

theorem relative_two_predicate_reading (T : Set I) (hT : T.Countable) (s : Set T)
    (ρ : Algebra ℕ ≃o Algebra {i : T // i ∉ s})
    (E : bSet (Algebra I) → bSet (Algebra I) → Algebra I)
    (hEx : ∀ r, B_ext (fun x => E x r)) (hEr : ∀ x, B_ext (E x))
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a : Algebra s, σ (coordinateHom T (coordinateHom s a)) =
        coordinateHom T (coordinateHom s a)) →
      ∀ x r, E (mapName σ x) (mapName σ r) = σ (E x r))
    (b : ℕ → Algebra T) :
    ∃ c : Algebra T,
      E (homName (coordinateHom T)
          (realName (fun n => complementCohenHom s ρ (coordinateBit n))))
        (homName (coordinateHom T) (realName b)) = coordinateHom T c ∧
      ∀ (x : bSet (Algebra I)) (_hx : (⊤ : Algebra I) ≤ x ⊆ᴮ omega)
        (hg : MeetsBaseDenseNames ((coordinateHom T).comp (coordinateHom s)) x),
        E x (read s ρ ((coordinateHom T).comp (coordinateHom s)) b x) =
          relativeJointHom s ρ ((coordinateHom T).comp (coordinateHom s)) x hg c := by
  let : Countable T := hT.to_subtype
  let k := coordinateHom T
  let l := k.comp (coordinateHom s)
  let u := realName (fun n => complementCohenHom s ρ (coordinateBit n))
  obtain ⟨c, hc⟩ := reference_value_supported T s E hEx hEr hcov u (realName b)
  refine ⟨c, hc, ?_⟩
  intro x hx hg
  let j := relativeJointHom s ρ l x hg
  obtain ⟨v, hv, hjv⟩ := exists_countable_completeHom_range_support j
  have hcov' : ∀ σ : Algebra I ≃o Algebra I,
      (∀ a, j a = k a → σ (k a) = k a) →
        ∀ y r, E (mapName σ y) (mapName σ r) = σ (E y r) := by
    intro σ hcommon
    apply hcov σ
    intro a
    exact hcommon (coordinateHom s a) (relativeJointHom_base s ρ l x hg a)
  have ht := two_predicate_transfer j k (coordinateHom_injective T) v T hv hT hjv
    (fun a => coordinateProjection_preimage_supported T _) E hEx hEr hcov'
      u (realName b) c hc
  have he := ext_inf_eq_of_eq (hEx (homName j (realName b))) (homName j u) x ⊤
    (relativeJointHom_real_name s ρ l x hg hx)
  simp only [top_inf_eq] at he
  rw [read_eq_joint s ρ l b x hg]
  exact he.symm.trans ht

end Scotts.Cohen.UniformizationTransfer
end Mod_Scotts_Cohen_UniformizationTransfer

section Mod_Scotts_Cohen_ArithmeticGraphCategory
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Category reading of genuine arithmetic queries through a relatively
definable graph. The countable support is obtained from the actual definition
predicates of its parameters; it is not an additional regularity hypothesis. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open GroundRealHereditary HereditaryArithmeticCertificates
open Scotts.Arithmetic.SyntaxTrees
open scoped Flypitch

variable {I : Type}

theorem exists_countable_parameter_support {J : Type} [Countable J]
    (e : J → bSet (Algebra I)) {Γ : Algebra I} (he : ∀ j, Γ ≤ definable (e j)) :
    ∃ S : Set I, S.Countable ∧ ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) →
      σ Γ = Γ ∧ ∀ j, Γ ≤ mapName σ (e j) =ᴮ e j := by
  classical
  choose s hs hfix using fun j => definable_has_countable_support (e j) (he j)
  obtain ⟨g, hg, hΓ⟩ := exists_countable_support Γ
  let S := g ∪ ⋃ j, s j
  refine ⟨S, hg.union (Set.countable_iUnion hs), fun σ hσ => ?_⟩
  refine ⟨hσ ⟨Γ, hΓ.mono Set.subset_union_left⟩, fun j => ?_⟩
  exact (hfix j σ (fun c => hσ ⟨c.val,
    c.property.mono (fun i hi => Or.inr (Set.mem_iUnion.mpr ⟨j, hi⟩))⟩)).2

theorem arithmetic_graphQuery_support (C : Code (Algebra I)) (F : bSet (Algebra I))
    (p : FormulaTree) {n : ℕ} (v : Fin n → bSet (Algebra I))
    (hC : ∀ i, (⊤ : Algebra I) ≤ definable (fields C i))
    (hF : (⊤ : Algebra I) ≤ definable F)
    (hv : ∀ i, (⊤ : Algebra I) ≤ definable (v i)) :
    ∃ S : Set I, S.Countable ∧ ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) →
      ∀ r, graphQuery C F p v (mapName σ r) = σ (graphQuery C F p v r) := by
  let e : Fin 5 ⊕ Option (Fin n) → bSet (Algebra I) :=
    Sum.elim (fields C) (fun i => i.elim F v)
  have he (j) : (⊤ : Algebra I) ≤ definable (e j) := by
    cases j with
    | inl i => exact hC i
    | inr i => cases i with
      | none => exact hF
      | some i => exact hv i
  obtain ⟨S, hS, hfix⟩ := exists_countable_parameter_support e he
  refine ⟨S, hS, fun σ hσ r => ?_⟩
  have h := (hfix σ hσ).2
  exact graphQuery_fixed_covariance σ C F p v
    ⟨h (.inl 0), h (.inl 1), h (.inl 2), h (.inl 3), h (.inl 4)⟩
    (h (.inr none)) (fun i => h (.inr (some i))) r

variable [Uncountable I]

theorem arithmetic_graphQuery_local_decision (C : Code (Algebra I)) (F : bSet (Algebra I))
    (p : FormulaTree) {n : ℕ} (v : Fin n → bSet (Algebra I))
    (hC : ∀ i, (⊤ : Algebra I) ≤ definable (fields C i))
    (hF : (⊤ : Algebra I) ≤ definable F)
    (hv : ∀ i, (⊤ : Algebra I) ≤ definable (v i)) :
    (categoryNullValue (graphQuery C F p v))ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (graphQuery C F p v r)ᶜ) := by
  obtain ⟨S, hS, hcov⟩ := arithmetic_graphQuery_support C F p v hC hF hv
  exact category_local_decision_of_support S hS _ (graphQuery_ext_real C F p v) hcov

end Scotts.Cohen
end Mod_Scotts_Cohen_ArithmeticGraphCategory

section Mod_Scotts_Cohen_BooleanRefinedDecision
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Local decisions inside a prescribed finite cylinder. A cylinder difference
is category-positive exactly when its ground Boolean value is positive. Thus
a condition asserting local conullness of a subset of a cylinder can only use
literal refinements of that cylinder. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

theorem Condition.literals_subset_of_value_le {J : Type*} (p q : Condition J)
    (h : q.value ≤ p.value) : p.positive ⊆ q.positive ∧ p.negative ⊆ q.negative := by
  classical
  have hpos : (↑q.positive : Set J) ∈ q.cylinder :=
    ⟨Set.Subset.rfl, fun i hi hip => Finset.disjoint_left.mp q.disjoint hip hi⟩
  have hneg : (↑q.negative : Set J)ᶜ ∈ q.cylinder :=
    ⟨fun i hi hin => Finset.disjoint_left.mp q.disjoint hi hin,
      fun i hi hin => hin hi⟩
  exact ⟨fun i hi => (h hpos).1 hi, fun i hi => not_not.mp ((h hneg).2 hi)⟩

theorem bitPattern_mono_of_value_le {β : Type} [NontrivialCompleteBooleanAlgebra β]
    (p q : Condition ℕ) (h : q.value ≤ p.value) (a : ℕ → β) :
    bitPattern a q ≤ bitPattern a p := by
  obtain ⟨hp, hn⟩ := Condition.literals_subset_of_value_le p q h
  exact le_inf (Finset.le_inf fun _ hi => bitPattern_le_pos a q (hp hi))
    (Finset.le_inf fun _ hi => bitPattern_le_neg a q (hn hi))

variable {I : Type} [Uncountable I]

theorem nullOverValue_pattern_difference_eq_bot (s : Set I) (hs : s.Countable)
    (p q : Condition ℕ) (hqp : ¬ q.value ≤ p.value) :
    nullOverValue (coordinateHom s)
      (fun r => bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ) = ⊥ := by
  classical
  let E := fun r : bSet (Algebra I) =>
    bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ
  let Γ := nullOverValue (coordinateHom s) E
  apply not_ne_iff.mp
  intro hne
  have hΓ : ⊥ < Γ := bot_lt_iff_ne_bot.mpr hne
  obtain ⟨t, ht, hsupport⟩ := exists_countable_support Γ
  obtain ⟨e, he, hreal, _⟩ := exists_fresh_coordinateReal (s ∪ t) (hs.union ht)
  have hgen : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom s) (coordinateReal e) :=
    (baseGenericValue_top_iff _ _).mpr
      (relativeGenericOver_coordinateReal s e (fun n hn => he n (Or.inl hn)))
  have havoid : Γ ≤ (E (coordinateReal e))ᶜ :=
    (le_inf le_rfl (le_top.trans (le_inf hreal hgen))).trans
      ((le_nullOverValue_iff (coordinateHom s) E Γ).mp le_rfl _)
  have hread : E (coordinateReal e) = coordinateRealHom e (q.value ⊓ p.valueᶜ) := by
    dsimp only [E]
    rw [coordinateReal_pattern, coordinateReal_pattern, map_inf, map_compl']
  have hb : q.value ⊓ p.valueᶜ ≠ ⊥ := fun hz =>
    hqp (disjoint_compl_right_iff.mp (disjoint_iff_inf_le.mpr hz.le))
  have hjpos : ⊥ < coordinateRealHom e (q.value ⊓ p.valueᶜ) := by
    apply bot_lt_iff_ne_bot.mpr
    intro hz
    exact hb ((coordinateRealHom_injective e)
      (hz.trans (map_bot (coordinateRealHom e)).symm))
  have hdisj : Disjoint t (Set.range e) := by
    apply Set.disjoint_left.mpr
    rintro i hi ⟨n, rfl⟩
    exact he n (Or.inr hi)
  have hpos := supported_inf_pos hdisj hsupport
    (coordinateProjection_preimage_supported _ _) hΓ hjpos
  rw [hread] at havoid
  exact not_le_of_gt hpos ((inf_le_inf_right _ havoid).trans_eq compl_inf_eq_bot)

theorem categoryNullValue_pattern_difference_eq_bot (p q : Condition ℕ)
    (hqp : ¬ q.value ≤ p.value) :
    categoryNullValue (I := I)
      (fun r => bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ) = ⊥ := by
  apply le_antisymm _ bot_le
  exact iSup_le fun s => (nullOverValue_pattern_difference_eq_bot s.val s.property p q hqp).le

/-- Local containment, even only below `Γ`, removes every nonrefining
cylinder from the local-decision supremum. -/
theorem category_local_decision_refine (Γ : Algebra I) (p : Condition ℕ)
    (E : bSet (Algebra I) → Algebra I)
    (hinside : ∀ r, Γ ⊓ E r ≤ bitPattern (nameBits r) p)
    (hdecision : (categoryNullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ)) :
    Γ ⊓ (categoryNullValue E)ᶜ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓ (E r)ᶜ) := by
  classical
  apply (inf_le_inf_left Γ hdecision).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  by_cases hqp : q.value ≤ p.value
  · exact inf_le_right.trans (le_iSup_of_le ⟨q, hqp⟩ le_rfl)
  · have h := categoryNullValue_mono_below
      (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ)
      (fun r => bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ) Γ
      (fun r => ?_)
    · rw [categoryNullValue_pattern_difference_eq_bot p q hqp] at h
      exact h.trans bot_le
    · apply le_inf (inf_le_right.trans inf_le_left)
      apply le_compl_iff_disjoint_right.mpr
      apply disjoint_iff_inf_le.mpr
      have hp : (Γ ⊓ (bitPattern (nameBits r) q ⊓ (bitPattern (nameBits r) p)ᶜ)) ⊓ E r ≤
          bitPattern (nameBits r) p :=
        (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hinside r)
      exact (le_inf hp (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq
        inf_compl_eq_bot

theorem category_local_decision_refined_of_support (S : Set I) (hS : S.Countable)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) → ∀ r, E (mapName σ r) = σ (E r))
    (Γ : Algebra I) (p : Condition ℕ)
    (hinside : ∀ r, Γ ⊓ E r ≤ bitPattern (nameBits r) p) :
    Γ ⊓ (categoryNullValue E)ᶜ ≤ ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
      categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓ (E r)ᶜ) :=
  category_local_decision_refine Γ p E hinside (category_local_decision_of_support S hS E hE hcov)

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanRefinedDecision

section Mod_Scotts_Cohen_ProductBooleanFlipCoverCore
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The finite/infinite flip comparison for actual product nullity.
Only finite unions use dense countable closure of the left factor. All
exceptional-set and transport assertions retain the original condition. -/

namespace Scotts.Cohen.ProductBooleanFlipCoverCore

set_option backward.isDefEq.respectTransparency false

open Set bSet Lattice Scotts.Forcing OpenReading Flypitch Flypitch.RegularOpens
open ProductAlgebra ProductCategoryIdeal
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X] [Nonempty X]

/-- Three locally null exceptional sets cover finite-flip agreement. The
transport hypothesis itself is permitted to hold only below `Γ`. -/
theorem flip_agreement_null_of_local_constant
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ k : ProductAlgebra.Algebra X (Set I))
    (U W : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (x a f : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (tail : bSet (ProductAlgebra.Algebra X (Set I)) → bSet (ProductAlgebra.Algebra X (Set I)))
    (hcomp : ∀ r, a (tail r) = f r)
    (hWU : ∀ r, Γ ⊓ W r ≤ U r) (htail : ∀ r, Γ ⊓ W r ≤ W (tail r))
    (hconstant : Γ ≤ nullValue (fun r => W r ⊓ (_root_.biimp (a r) k)ᶜ))
    (htransport : Γ ⊓ nullValue (fun r => W r ⊓ (_root_.biimp (a r) k)ᶜ) ≤
      nullValue (fun r => W (tail r) ⊓ (_root_.biimp (a (tail r)) k)ᶜ))
    (hdisagree : Γ ≤ nullValue (fun r => U r ⊓ _root_.biimp (a r) (x r))) :
    Γ ≤ nullValue (fun r => W r ⊓ _root_.biimp (f r) (x r)) := by
  let E := fun r => W r ⊓ (_root_.biimp (a r) k)ᶜ
  let B := fun r => U r ⊓ _root_.biimp (a r) (x r)
  have hnull : Γ ≤ nullValue (fun r => (E r ⊔ E (tail r)) ⊔ B r) := by
    rw [nullValue_sup hD, nullValue_sup hD]
    exact le_inf (le_inf hconstant ((le_inf le_rfl hconstant).trans htransport)) hdisagree
  apply (le_inf le_rfl hnull).trans
  apply nullValue_mono_below
  intro r
  have hh : Γ ⊓ (W r ⊓ _root_.biimp (f r) (x r)) ≤
      (Γ ⊓ W r) ⊓ (((_root_.biimp (a r) k)ᶜ ⊔ (_root_.biimp (f r) k)ᶜ) ⊔
        _root_.biimp (a r) (x r)) :=
    le_inf (le_inf inf_le_left (inf_le_right.trans inf_le_left))
      ((inf_le_right.trans inf_le_right).trans (bitAgreement_cover (a r) (f r) (x r) k))
  rw [inf_sup_left, inf_sup_left] at hh
  apply hh.trans
  apply sup_le_sup
  · apply sup_le_sup
    · exact inf_le_inf_right _ inf_le_right
    · change (Γ ⊓ W r) ⊓ (_root_.biimp (f r) k)ᶜ ≤
        W (tail r) ⊓ (_root_.biimp (a (tail r)) k)ᶜ
      rw [hcomp]
      exact inf_le_inf_right _ (htail r)
  · exact inf_le_inf_right _ (hWU r)

variable [Uncountable I]

/-- Actual finite, infinite and tail flips discharge the transport and
composition premises; the finite cylinder is preserved by the chosen tail. -/
theorem finiteFlip_agreement_null
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ k : ProductAlgebra.Algebra X (Set I))
    (b U : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hb : B_ext b) (p : Condition ℕ) (n : ℕ)
    (htail : ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      bitPattern (nameBits (tailFlipName n r)) p = bitPattern (nameBits r) p)
    (hWU : ∀ r, Γ ⊓ bitPattern (nameBits r) p ≤ U r)
    (hconstant : Γ ≤ nullValue (fun r => bitPattern (nameBits r) p ⊓
      (_root_.biimp (b (infiniteFlipName r)) k)ᶜ))
    (hdisagree : Γ ≤ nullValue (fun r => U r ⊓
      _root_.biimp (b (infiniteFlipName r)) (b r))) :
    Γ ≤ nullValue (fun r => bitPattern (nameBits r) p ⊓
      _root_.biimp (b (finiteFlipName n r)) (b r)) := by
  have hbi := infiniteFlip_predicate_ext b hb
  have hE : B_ext (fun r => bitPattern (nameBits r) p ⊓
      (_root_.biimp (b (infiniteFlipName r)) k)ᶜ) :=
    B_ext_inf (bitPattern_ext_real p) (B_ext_neg (h := B_ext_inf
      (B_ext_imp (h₁ := hbi) (h₂ := B_ext_const))
      (B_ext_imp (h₁ := B_ext_const) (h₂ := hbi))))
  apply flip_agreement_null_of_local_constant hD Γ k U (fun r => bitPattern (nameBits r) p)
    b (fun r => b (infiniteFlipName r)) (fun r => b (finiteFlipName n r)) (tailFlipName n)
    (fun r => congrArg b (infiniteFlipName_tailFlipName n r)) hWU
    (fun r => inf_le_right.trans (htail r).symm.le) hconstant
    (inf_le_right.trans (ProductRealInputTransforms.nullValue_tailFlipName n _ hE).symm.le)
    hdisagree

theorem exists_finiteFlip_agreement_null
    {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (Γ k : ProductAlgebra.Algebra X (Set I))
    (b U : bSet (ProductAlgebra.Algebra X (Set I)) → ProductAlgebra.Algebra X (Set I))
    (hb : B_ext b) (p : Condition ℕ)
    (hWU : ∀ r, Γ ⊓ bitPattern (nameBits r) p ≤ U r)
    (hconstant : Γ ≤ nullValue (fun r => bitPattern (nameBits r) p ⊓
      (_root_.biimp (b (infiniteFlipName r)) k)ᶜ))
    (hdisagree : Γ ≤ nullValue (fun r => U r ⊓
      _root_.biimp (b (infiniteFlipName r)) (b r))) :
    ∃ n : ℕ, Γ ≤ nullValue (fun r => bitPattern (nameBits r) p ⊓
      _root_.biimp (b (finiteFlipName n r)) (b r)) := by
  obtain ⟨n, hn⟩ := tailFlipName_preserves_pattern
    (β := ProductAlgebra.Algebra X (Set I)) p
  exact ⟨n, finiteFlip_agreement_null hD Γ k b U hb p n hn hWU hconstant hdisagree⟩

end Scotts.Cohen.ProductBooleanFlipCoverCore
end Mod_Scotts_Cohen_ProductBooleanFlipCoverCore

section Mod_Scotts_Cohen_RelativeCosetTreeValidity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Semantic validity at every native-prefix node

The well-founded induction retains only eventual validity of an inserted
pair. At a limit the exact completed predecessor union uses the already
proved tail and tuple lemmas. Conclusions are Boolean validity values;
individual ground readings are obtained only on positive refinements.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeValidity

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open RelativeCosetTree RelativeCosetTreeConstruction RelativeCosetTreeInvariants
open CollapsedRequirementSchedule CollapsedRequirementPrefixes CollapseCountableRecursion

variable {I T O : Type} [LinearOrder O]

local instance treeValidityCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [Uncountable I] [WellFoundedLT O] [∀ α : O, Countable (Set.Iio α)]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (tasks : O → TotalName hI)

/-- A labelled actual node retains all decoded predecessor pairs, and its
two new pairs, on the original retained region. No positivity is required. -/
theorem nativeNode_validity (α : O) (s : Prefix α)
    (n : Set.Iio α → NodeData I T) (z : NodeData I T) (Γ : 𝔹_collapse.{0})
    (hΓa : Γ ≤ a)
    (hn : ∀ β : Set.Iio α, Γ ≤
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) (n β)))
    (hz : Γ ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
      check (code (nodeBound hI hT) z)) :
    Γ ≤ validityValue (fun k => F (historySource n s k))
      (fun k => F (historyTarget n k)) z.map ⊓ nodeValidity F name z := by
  induction α using WellFoundedLT.induction generalizing z Γ with
  | ind α ih =>
    apply FiniteCheck.le_of_locally_le
    intro c hc hcΓ
    obtain ⟨x, d, hd, hdc, hx⟩ := exists_local_decode hI (tasks α).val hc
      (le_top.trans (tasks α).property)
    have hdΓ : d ≤ Γ := hdc.trans hcΓ
    have hda : d ≤ a := hdΓ.trans hΓa
    have hnd : ∀ β : Set.Iio α, d ≤
        (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
          (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) (n β)) :=
      fun β => hdΓ.trans (hn β)
    have hg := nativeHistory_good hI hT x₀ t₀ F hF name a hinside houtside tasks α s n hd hnd
    have hprevious (γ : Set.Iio α) : d ≤
        validityValue
          (fun δ : Set.Iio γ.val =>
            F ((n ⟨δ.val, lt_trans δ.property γ.property⟩).edge
              ((restrictPrefix γ.property s) δ)))
          (fun δ : Set.Iio γ.val => F (n ⟨δ.val, lt_trans δ.property γ.property⟩).target)
          (n γ).map ⊓ nodeValidity F name (n γ) := by
      apply ih γ.val γ.property (restrictPrefix γ.property s)
        (fun δ => n ⟨δ.val, lt_trans δ.property γ.property⟩) (n γ) d hda
      · intro δ
        exact hnd ⟨δ.val, lt_trans δ.property γ.property⟩
      · exact hnd γ
    have hpair : ∀ β γ : Set.Iio α, β ≤ γ → d ≤
        validityValue (fun _ : Unit => F (historySource n s β))
          (fun _ : Unit => F (historyTarget n β)) (n γ).map := by
      intro β γ hβγ
      rcases lt_or_eq_of_le hβγ with hlt | heq
      · exact ((hprevious γ).trans inf_le_left).trans
          (validity_reindex _ _ _ (fun _ : Unit => (⟨β.val, hlt⟩ : Set.Iio γ.val)))
      · subst γ
        exact ((hprevious β).trans inf_le_right).trans
          (nodeValidity_le_pair F name (n β) (s β))
    have hout := nativeStep_label_validity hI hT t₀ F hF name a hinside houtside s n x hg z d hda hpair
      (bv_trans (bv_symm (nativeNode_computes hI hT x₀ t₀ F hF name a hinside houtside tasks
        α s x n hx hnd)) (hdΓ.trans hz))
    exact ⟨d, hd, hdc, hout⟩

/-- Each native node label carries its new-pair and sign validity, without
requiring a specified reading of the whole predecessor history. -/
theorem nativeNode_nodeValidity (α : O) (s : Prefix α) (z : NodeData I T) :
    a ⊓ ((nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
      check (code (nodeBound hI hT) z)) ≤ nodeValidity F name z := by
  apply FiniteCheck.le_of_locally_le
  intro c hc hle
  obtain ⟨n, d, hd, hdc, hn⟩ := exists_local_decode_countable (nodeBound hI hT)
    (fun β : Set.Iio α =>
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val) hc
    (fun β => le_top.trans (nativeNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks
      β.val (restrictPrefix β.property s)))
  have hv := nativeNode_validity hI hT x₀ t₀ F hF name a hinside houtside tasks α s n z d
    (hdc.trans (hle.trans inf_le_left)) hn (hdc.trans (hle.trans inf_le_right))
  exact ⟨d, hd, hdc, hv.trans inf_le_right⟩

/-- An earlier selected pair stays valid at every later native node. -/
theorem nativeNode_ancestorValidity (α : O) (s : Prefix α) (β : Set.Iio α)
    (old z : NodeData I T) :
    (a ⊓ ((nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
      (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) old))) ⊓
      ((nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
        check (code (nodeBound hI hT) z)) ≤
      validityValue (fun _ : Unit => F (old.edge (s β)))
        (fun _ : Unit => F old.target) z.map := by
  apply FiniteCheck.le_of_locally_le
  intro c hc hle
  obtain ⟨n, d, hd, hdc, hn⟩ := exists_local_decode_countable (nodeBound hI hT)
    (fun γ : Set.Iio α =>
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks γ.val
        (restrictPrefix γ.property s)).val) hc
    (fun γ => le_top.trans (nativeNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks
      γ.val (restrictPrefix γ.property s)))
  have heq : n β = old := local_decode_unique (nodeBound hI hT) _ hd (hn β)
    (hdc.trans (hle.trans (inf_le_left.trans inf_le_right)))
  have hv := nativeNode_validity hI hT x₀ t₀ F hF name a hinside houtside tasks α s n z d
    (hdc.trans (hle.trans (inf_le_left.trans inf_le_left))) hn
    (hdc.trans (hle.trans inf_le_right))
  have hs := (hv.trans inf_le_left).trans
    (validity_reindex (fun k => F (historySource n s k))
      (fun k => F (historyTarget n k)) z.map (fun _ : Unit => β))
  change d ≤ validityValue (fun _ : Unit => F ((n β).edge (s β)))
    (fun _ : Unit => F (n β).target) z.map at hs
  rw [heq] at hs
  exact ⟨d, hd, hdc, hs⟩

end Scotts.Cohen.RelativeCosetTreeValidity
end Mod_Scotts_Cohen_RelativeCosetTreeValidity

section Mod_Scotts_Forcing_BooleanCorrespondences
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countable partial elementary correspondences between Boolean arithmetic
codes. Relations retain literal pairs of names; elementarity will supply the
Boolean uniqueness needed when their union is converted to an internal graph. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanCorrespondences

open BooleanArithmeticTruth BooleanPartialElementarity BooleanTypeRealization

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem signedRealization_of_saturated (C : Code β) {Γ : β}
    (h : Γ ≤ ArithmeticRowValues.saturated C) : SignedRealization C Γ :=
  fun n p v b hv hf => SignedSaturation.realize_signed_rows C n p v b h hv hf

structure Correspondence (C D : Code β) (Γ : β) where
  pairs : Set (bSet β × bSet β)
  members : ∀ z ∈ pairs, Γ ≤ z.1 ∈ᴮ C.domain ∧ Γ ≤ z.2 ∈ᴮ D.domain
  elementary : Preserves C D (fun z : pairs => z.val.1) (fun z : pairs => z.val.2) Γ

namespace Correspondence

variable {C D : Code β} {Γ : β}

def Extends (q p : Correspondence C D Γ) : Prop := p.pairs ⊆ q.pairs

theorem extends_refl (p : Correspondence C D Γ) : p.Extends p := Set.Subset.rfl

theorem Extends.trans {p q r : Correspondence C D Γ}
    (hrq : r.Extends q) (hqp : q.Extends p) : r.Extends p := fun _ hz => hrq (hqp hz)

noncomputable def ofIndexed {ι : Type*} (v w : ι → bSet β)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hw : ∀ i, Γ ≤ w i ∈ᴮ D.domain)
    (hp : Preserves C D v w Γ) : Correspondence C D Γ where
  pairs := Set.range (fun i => (v i, w i))
  members := by
    intro z hz
    obtain ⟨i, rfl⟩ := hz
    exact ⟨hv i, hw i⟩
  elementary := by
    intro n p a
    let j : Fin n → ι := fun i => Classical.choose (a i).property
    have hleft : (fun z : Set.range (fun i => (v i, w i)) => z.val.1) ∘ a = v ∘ j := by
      funext i
      exact (congrArg Prod.fst (Classical.choose_spec (a i).property)).symm
    have hright : (fun z : Set.range (fun i => (v i, w i)) => z.val.2) ∘ a = w ∘ j := by
      funext i
      exact (congrArg Prod.snd (Classical.choose_spec (a i).property)).symm
    rw [hleft, hright]
    exact hp n p j

theorem ofIndexed_countable {ι : Type*} [Countable ι] (v w : ι → bSet β)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hw : ∀ i, Γ ≤ w i ∈ᴮ D.domain)
    (hp : Preserves C D v w Γ) : (ofIndexed v w hv hw hp).pairs.Countable :=
  Set.countable_range _

theorem exists_extension_source (p : Correspondence C D Γ)
    (hp : p.pairs.Countable) (hne : p.pairs.Nonempty)
    (hD : SignedRealization D Γ) (x : bSet β) (hx : Γ ≤ x ∈ᴮ C.domain) :
    ∃ q : Correspondence C D Γ, q.Extends p ∧ q.pairs.Countable ∧ ∃ y, (x, y) ∈ q.pairs := by
  let : Countable p.pairs := hp.to_subtype
  let : Nonempty p.pairs := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨y, hy, he⟩ := BooleanTypeRealization.exists_extension C D
    (fun z : p.pairs => z.val.1) (fun z : p.pairs => z.val.2) p.elementary
    (fun z => (p.members z.val z.property).2) hD x hx
  let v : Option p.pairs → bSet β := fun i => i.elim x (fun z => z.val.1)
  let w : Option p.pairs → bSet β := fun i => i.elim y (fun z => z.val.2)
  have hv (i) : Γ ≤ v i ∈ᴮ C.domain := by
    cases i with
    | none => exact hx
    | some z => exact (p.members z.val z.property).1
  have hw (i) : Γ ≤ w i ∈ᴮ D.domain := by
    cases i with
    | none => exact hy
    | some z => exact (p.members z.val z.property).2
  let q := ofIndexed v w hv hw he
  refine ⟨q, ?_, ofIndexed_countable v w hv hw he, y, ⟨none, rfl⟩⟩
  intro z hz
  exact ⟨some ⟨z, hz⟩, rfl⟩

theorem exists_extension_target (p : Correspondence C D Γ)
    (hp : p.pairs.Countable) (hne : p.pairs.Nonempty)
    (hC : SignedRealization C Γ) (y : bSet β) (hy : Γ ≤ y ∈ᴮ D.domain) :
    ∃ q : Correspondence C D Γ, q.Extends p ∧ q.pairs.Countable ∧ ∃ x, (x, y) ∈ q.pairs := by
  let : Countable p.pairs := hp.to_subtype
  let : Nonempty p.pairs := ⟨⟨hne.choose, hne.choose_spec⟩⟩
  obtain ⟨x, hx, he⟩ := BooleanTypeRealization.exists_extension D C
    (fun z : p.pairs => z.val.2) (fun z : p.pairs => z.val.1) p.elementary.symm
    (fun z => (p.members z.val z.property).1) hC y hy
  let v : Option p.pairs → bSet β := fun i => i.elim x (fun z => z.val.1)
  let w : Option p.pairs → bSet β := fun i => i.elim y (fun z => z.val.2)
  have hv (i) : Γ ≤ v i ∈ᴮ C.domain := by
    cases i with
    | none => exact hx
    | some z => exact (p.members z.val z.property).1
  have hw (i) : Γ ≤ w i ∈ᴮ D.domain := by
    cases i with
    | none => exact hy
    | some z => exact (p.members z.val z.property).2
  let q := ofIndexed v w hv hw he.symm
  refine ⟨q, ?_, ofIndexed_countable v w hv hw he.symm, x, ⟨none, rfl⟩⟩
  intro z hz
  exact ⟨some ⟨z, hz⟩, rfl⟩

end Correspondence
end Scotts.Forcing.BooleanCorrespondences
end Mod_Scotts_Forcing_BooleanCorrespondences

section Mod_Scotts_Cohen_UniformizationWitnesses
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The transported predicate is genuine unique-definition existence in the
ambient universe, together with membership in the actual codomain and relation.
It is not the evaluation of an arbitrary-rank witness in a smaller factor. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.UniformizationWitnesses

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure UniformizationSelection UniformizationTransfer OpenReading
variable {I : Type} {n : ℕ}

noncomputable def goodValue (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (Y R x r : bSet (Algebra I)) : Algebra I :=
  ⨆ y : bSet (Algebra I), pureUniqueDefinitionValue φ (.cons r (p.map check)) y ⊓
    ((y ∈ᴮ Y) ⊓ (bSet.pair x y ∈ᴮ R))

theorem goodValue_ext_input (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (Y R r : bSet (Algebra I)) : B_ext (fun x => goodValue φ p Y R x r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_inf B_ext_const B_ext_pair_mem_left))

theorem goodValue_ext_real (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (Y R x : bSet (Algebra I)) : B_ext (goodValue φ p Y R x) :=
  B_ext_iSup (h := fun y => B_ext_inf (uniqueDefinition_real_ext φ p y) B_ext_const)

theorem goodValue_ext_codomain (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (R x r : bSet (Algebra I)) : B_ext (fun Y => goodValue φ p Y R x r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_inf B_ext_mem_right B_ext_const))

theorem goodValue_ext_relation (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (Y x r : bSet (Algebra I)) : B_ext (fun R => goodValue φ p Y R x r) :=
  B_ext_iSup (h := fun _ => B_ext_inf B_ext_const
    (B_ext_inf B_ext_const B_ext_mem_right))

private theorem map_check_tuple (σ : Algebra I ≃o Algebra I) (p : DVec PSet n) :
    (p.map check).map (mapName σ) = p.map check := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [DVec.map, mapName_check, ih]

theorem uniqueDefinition_covariance (σ : Algebra I ≃o Algebra I)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n) (r y : bSet (Algebra I)) :
    pureUniqueDefinitionValue φ (.cons (mapName σ r) (p.map check)) (mapName σ y) =
      σ (pureUniqueDefinitionValue φ (.cons r (p.map check)) y) := by
  have h := uniqueDefinitionValue_covariance σ (embedPureFormula φ) (.cons r (p.map check)) y
  simpa only [DVec.map, map_check_tuple, embedPure_unique] using h

theorem goodValue_covariance (σ : Algebra I ≃o Algebra I)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n) (Y R x r : bSet (Algebra I)) :
    goodValue φ p (mapName σ Y) (mapName σ R) (mapName σ x) (mapName σ r) =
      σ (goodValue φ p Y R x r) := by
  unfold goodValue
  rw [← (nameEquiv σ).iSup_comp]
  simp only [nameEquiv, Equiv.coe_fn_mk, uniqueDefinition_covariance, ← Expanded.mapName_pair,
    mapName_mem, map_inf, OrderIso.map_iSup]

theorem goodValue_covariance_fixed (σ : Algebra I ≃o Algebra I)
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n) (Y R : bSet (Algebra I))
    (hY : (⊤ : Algebra I) ≤ mapName σ Y =ᴮ Y)
    (hR : (⊤ : Algebra I) ≤ mapName σ R =ᴮ R) (x r : bSet (Algebra I)) :
    goodValue φ p Y R (mapName σ x) (mapName σ r) = σ (goodValue φ p Y R x r) := by
  have h₁ := ext_inf_eq_of_eq
    (goodValue_ext_codomain φ p (mapName σ R) (mapName σ x) (mapName σ r)) _ _ ⊤ hY
  have h₂ := ext_inf_eq_of_eq
    (goodValue_ext_relation φ p Y (mapName σ x) (mapName σ r)) _ _ ⊤ hR
  simp only [top_inf_eq] at h₁ h₂
  exact (h₁.trans h₂).symm.trans (goodValue_covariance σ φ p Y R x r)

/-- A selected reference witness supplies the concrete existence predicate
that the simultaneous input/real transport theorem needs. -/
theorem goodValue_of_witness (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (Y R x r y : bSet (Algebra I)) {Γ : Algebra I}
    (hy : Γ ≤ y ∈ᴮ Y) (hR : Γ ≤ bSet.pair x y ∈ᴮ R)
    (hdef : Γ ≤ pureUniqueDefinitionValue φ (.cons r (p.map check)) y) :
    Γ ≤ goodValue φ p Y R x r := le_iSup_of_le y (le_inf hdef (le_inf hy hR))

end Scotts.Cohen.UniformizationWitnesses
end Mod_Scotts_Cohen_UniformizationWitnesses

section Mod_Scotts_Cohen_RelativeCosetTreeBranchValidity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Validity along actual Boolean branches of the relative tree

Each argument reads only the countable strict prefix at the current stage.
The same reading computes every ancestor node, so native validity transfers
on positive refinements and hence on the whole retained Boolean region.
No single native branch is selected.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeCosetTreeBranchValidity

open Scotts.Forcing ProductRelativeOrbit RelativeConjugacyKernels
open RelativeCosetTree RelativeCosetTreeConstruction RelativeCosetTreeValidity
open CollapsedRequirementSchedule CollapsedRequirementPrefixes CollapseCountableRecursion
open BooleanBranchEvaluation

variable {I T O : Type} [LinearOrder O]

/-- A positive condition can be refined to read one countable prefix, even
when that prefix is empty. The full branch is not decoded. -/
theorem exists_local_prefix_reading (η : O → 𝔹_collapse.{0}) (α : O)
    [Countable (Set.Iio α)] {c : 𝔹_collapse.{0}} (hc : ⊥ < c) :
    ∃ (s : Prefix α) (d : 𝔹_collapse.{0}), ⊥ < d ∧ d ≤ c ∧
      ∀ β : Set.Iio α, d ≤ if s β then η β.val else (η β.val)ᶜ := by
  obtain ⟨s, d, hd, hdc, hs⟩ := exists_local_decode_countable boolBound
    (fun β : Set.Iio α => bitName (η β.val)) hc
    (fun β => le_top.trans (bitName_mem (η β.val)))
  refine ⟨s, d, hd, hdc, fun β => ?_⟩
  simpa only [bitName_label] using hs β

local instance treeBranchValidityCollapseTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

variable [Uncountable I] [WellFoundedLT O] [∀ α : O, Countable (Set.Iio α)]
  (hI : Cardinal.mk I ≤ Cardinal.continuum) (hT : Cardinal.mk T ≤ Cardinal.continuum)
  (x₀ : I) (t₀ : T) (F : T → RelativeGroup I) (hF : IsLocallyGenericFamily F)
  (name : bSet (CollapseCohen.Algebra I)) (a : 𝔹_collapse.{0})
  (hinside : ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
    a ≤ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1)
  (houtside : ∀ C : SmallFactor I, ∀ r : C.val ≃o C.val,
    ∀ s : Set T, s.Countable → ∃ i, i ∉ s ∧
      a ⊓ orbitEq (CollapseCohen.collapseEmbedding I) name (F i) 1 = ⊥ ∧
      ∀ b : C.val, (F i).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.cohenEmbedding I (r b).val)
  (tasks : O → TotalName hI)

/-- One prefix reading computes all earlier nodes with the corresponding
restricted native prefixes, on the very same condition. -/
theorem branchNode_ancestor_computes (η : O → 𝔹_collapse.{0}) (α : O) (s : Prefix α)
    {Γ : 𝔹_collapse.{0}}
    (hs : ∀ β, Γ ≤ if s β then η β.val else (η β.val)ᶜ) (β : Set.Iio α) :
    Γ ≤ branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β.val =ᴮ
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val :=
  branchNode_computes hI hT x₀ t₀ F hF name a hinside houtside tasks η β.val
    (restrictPrefix β.property s)
    (fun γ => hs ⟨γ.val, lt_trans γ.property β.property⟩)

/-- The actual Boolean branch node retains its two new pairs and their
opposite stabilizer signs on the original region. -/
theorem branchNode_nodeValidity (η : O → 𝔹_collapse.{0}) (α : O) (z : NodeData I T) :
    a ⊓ (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (nodeBound hI hT) z)) ≤ nodeValidity F name z := by
  apply FiniteCheck.le_of_locally_le
  intro c hc hle
  obtain ⟨s, d, hd, hdc, hs⟩ := exists_local_prefix_reading η α hc
  have hz : d ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
      check (code (nodeBound hI hT) z) :=
    bv_trans (bv_symm (branchNode_computes hI hT x₀ t₀ F hF name a hinside houtside tasks
      η α s hs)) (hdc.trans (hle.trans inf_le_right))
  exact ⟨d, hd, hdc, (le_inf (hdc.trans (hle.trans inf_le_left)) hz).trans
    (nativeNode_nodeValidity hI hT x₀ t₀ F hF name a hinside houtside tasks α s z)⟩

/-- Once a bit has selected an ancestor's edge, its pair remains valid at
every later actual Boolean node, on the retained intersection of labels. -/
theorem branchNode_ancestorValidity (η : O → 𝔹_collapse.{0}) (α : O)
    (β : Set.Iio α) (old z : NodeData I T) (ε : Bool) :
    ((a ⊓ (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β.val =ᴮ
      check (code (nodeBound hI hT) old))) ⊓
      (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
        check (code (nodeBound hI hT) z))) ⊓ (if ε then η β.val else (η β.val)ᶜ) ≤
      validityValue (fun _ : Unit => F (old.edge ε)) (fun _ : Unit => F old.target) z.map := by
  apply FiniteCheck.le_of_locally_le
  intro c hc hle
  obtain ⟨s, d, hd, hdc, hs⟩ := exists_local_prefix_reading η α hc
  have hda : d ≤ a :=
    hdc.trans (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hold : d ≤
      (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks β.val
        (restrictPrefix β.property s)).val =ᴮ check (code (nodeBound hI hT) old) :=
    bv_trans (bv_symm (branchNode_ancestor_computes hI hT x₀ t₀ F hF name a hinside houtside
      tasks η α s hs β))
      (hdc.trans (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right))))
  have hz : d ≤ (nativeNode hI hT x₀ t₀ F hF name a hinside houtside tasks α s).val =ᴮ
      check (code (nodeBound hI hT) z) :=
    bv_trans (bv_symm (branchNode_computes hI hT x₀ t₀ F hF name a hinside houtside tasks
      η α s hs)) (hdc.trans (hle.trans (inf_le_left.trans inf_le_right)))
  have hbit : d ≤ if ε then η β.val else (η β.val)ᶜ :=
    hdc.trans (hle.trans inf_le_right)
  have hε : s β = ε := by
    apply local_decode_unique boolBound (bitName (η β.val)) hd
    · simpa only [bitName_label] using hs β
    · simpa only [bitName_label] using hbit
  have hv := (le_inf (le_inf hda hold) hz).trans
    (nativeNode_ancestorValidity hI hT x₀ t₀ F hF name a hinside houtside tasks α s β old z)
  rw [hε] at hv
  exact ⟨d, hd, hdc, hv⟩

/-- Reading a node also reads its actual projected partial-map name. -/
theorem branchMapName_computes (η : O → 𝔹_collapse.{0}) (α : O) (z : NodeData I T)
    {Γ : 𝔹_collapse.{0}}
    (hz : Γ ≤ branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (nodeBound hI hT) z)) :
    Γ ≤ branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) z.map) :=
  CollapseCatalogueMaps.map_computes (nodeBound hI hT)
    (coordinatePartialAuto_cardinal_le_continuum hI) NodeData.map
    (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α)
    (branchNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η α) z hz

/-- The projected map at every stage of the tail retains the selected
ancestor pair. This includes the insertion stage itself. -/
theorem branchMapName_tailValidity (η : O → 𝔹_collapse.{0}) (β α : O)
    (hβα : β ≤ α) (old : NodeData I T) (ε : Bool) (p : CoordinatePartialAuto I) :
    ((a ⊓ (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
      check (code (nodeBound hI hT) old))) ⊓ (if ε then η β else (η β)ᶜ)) ⊓
      (branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
        check (code (coordinatePartialAuto_cardinal_le_continuum hI) p)) ≤
      validityValue (fun _ : Unit => F (old.edge ε)) (fun _ : Unit => F old.target) p := by
  apply FiniteCheck.le_of_locally_le
  intro c hc hle
  obtain ⟨q, d, hd, hdc, hq⟩ := exists_local_decode (nodeBound hI hT)
    (branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η α) hc
    (le_top.trans (branchNode_mem hI hT x₀ t₀ F hF name a hinside houtside tasks η α))
  have hda : d ≤ a :=
    hdc.trans (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)))
  have hold : d ≤ branchNode hI hT x₀ t₀ F hF name a hinside houtside tasks η β =ᴮ
      check (code (nodeBound hI hT) old) :=
    hdc.trans (hle.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)))
  have hbit : d ≤ if ε then η β else (η β)ᶜ :=
    hdc.trans (hle.trans (inf_le_left.trans inf_le_right))
  have hp : d ≤ branchMapName hI hT x₀ t₀ F hF name a hinside houtside tasks η α =ᴮ
      check (code (coordinatePartialAuto_cardinal_le_continuum hI) p) :=
    hdc.trans (hle.trans inf_le_right)
  have hqp : q.map = p :=
    local_decode_unique (coordinatePartialAuto_cardinal_le_continuum hI) _ hd
      (branchMapName_computes hI hT x₀ t₀ F hF name a hinside houtside tasks η α q hq) hp
  have hpair : d ≤ validityValue (fun _ : Unit => F (old.edge ε))
      (fun _ : Unit => F old.target) q.map := by
    rcases lt_or_eq_of_le hβα with hlt | heq
    · exact (le_inf (le_inf (le_inf hda hold) hq) hbit).trans
        (branchNode_ancestorValidity hI hT x₀ t₀ F hF name a hinside houtside tasks
          η α ⟨β, hlt⟩ old q ε)
    · subst α
      have hqo : q = old := local_decode_unique (nodeBound hI hT) _ hd hq hold
      subst q
      exact ((le_inf hda hold).trans
        (branchNode_nodeValidity hI hT x₀ t₀ F hF name a hinside houtside tasks η β old)).trans
        (nodeValidity_le_pair F name old ε)
  exact ⟨d, hd, hdc, by simpa only [hqp] using hpair⟩

end Scotts.Cohen.RelativeCosetTreeBranchValidity
end Mod_Scotts_Cohen_RelativeCosetTreeBranchValidity

section Mod_Scotts_Forcing_BooleanCorrespondenceGraph
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A Boolean elementary correspondence is converted to an actual small set
graph. Covering the two domains up to Boolean equality gives a surjective
elementary map, even though its external relation contains many names. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanCorrespondences.Correspondence

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanPartialElementarity
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
variable {C D : Code β} {Γ : β}

noncomputable def relation (p : Correspondence C D Γ) (x y : bSet β) : β :=
  ⨆ r : p.pairs, (x =ᴮ r.val.1) ⊓ (y =ᴮ r.val.2)

theorem relation_ext_left (p : Correspondence C D Γ) (y : bSet β) :
    B_ext (fun x => p.relation x y) := B_ext_iSup (h := fun _ => B_ext_inf B_ext_bv_eq_left B_ext_const)

theorem relation_ext_right (p : Correspondence C D Γ) (x : bSet β) :
    B_ext (p.relation x) := B_ext_iSup (h := fun _ => B_ext_inf B_ext_const B_ext_bv_eq_left)

theorem relation_members (p : Correspondence C D Γ) (x y : bSet β) :
    Γ ⊓ p.relation x y ≤ (x ∈ᴮ C.domain) ⊓ (y ∈ᴮ D.domain) := by
  rw [relation, inf_iSup_eq]
  apply iSup_le; intro r
  exact le_inf
    (subst_congr_mem_left' (bv_symm (inf_le_right.trans inf_le_left))
      (inf_le_left.trans (p.members r.val r.property).1))
    (subst_congr_mem_left' (bv_symm (inf_le_right.trans inf_le_right))
      (inf_le_left.trans (p.members r.val r.property).2))

theorem exists_local_relation_tuple (p : Correspondence C D Γ) :
    ∀ {n : ℕ} (v w : Fin n → bSet β) {Δ : β}, ⊥ < Δ →
      (∀ i, Δ ≤ p.relation (v i) (w i)) →
      ∃ (a : Fin n → p.pairs) (Θ : β), ⊥ < Θ ∧ Θ ≤ Δ ∧
        ∀ i, Θ ≤ v i =ᴮ (a i).val.1 ∧ Θ ≤ w i =ᴮ (a i).val.2
  | 0, _, _, Δ, hΔ, _ => ⟨Fin.elim0, Δ, hΔ, le_rfl, fun i => Fin.elim0 i⟩
  | n + 1, v, w, Δ, hΔ, hv => by
    obtain ⟨r, hr⟩ := nonzero_inf_of_nonzero_le_supr hΔ (hv 0)
    let Λ := Δ ⊓ ((v 0 =ᴮ r.val.1) ⊓ (w 0 =ᴮ r.val.2))
    obtain ⟨a, Θ, hΘ, hΘΛ, ha⟩ := exists_local_relation_tuple p
      (v ∘ Fin.succ) (w ∘ Fin.succ) hr (fun i => inf_le_left.trans (hv i.succ))
    refine ⟨Fin.cons r a, Θ, hΘ, hΘΛ.trans inf_le_left, ?_⟩
    intro i
    exact Fin.cases ⟨hΘΛ.trans (inf_le_right.trans inf_le_left),
      hΘΛ.trans (inf_le_right.trans inf_le_right)⟩ (fun j => ha j) i

private theorem restricted_eq_of_local {Δ a b : β}
    (h : ∀ Λ : β, ⊥ < Λ → Λ ≤ Δ → ∃ Θ : β, ⊥ < Θ ∧ Θ ≤ Λ ∧ Θ ⊓ a = Θ ⊓ b) :
    Δ ⊓ a = Δ ⊓ b := by
  apply le_antisymm
  · apply FiniteCheck.le_of_locally_le
    intro Λ hΛ hle
    obtain ⟨Θ, hΘ, hΘΛ, he⟩ := h Λ hΛ (hle.trans inf_le_left)
    exact ⟨Θ, hΘ, hΘΛ, le_inf (hΘΛ.trans (hle.trans inf_le_left))
      (((le_inf le_rfl (hΘΛ.trans (hle.trans inf_le_right))).trans_eq he).trans inf_le_right)⟩
  · apply FiniteCheck.le_of_locally_le
    intro Λ hΛ hle
    obtain ⟨Θ, hΘ, hΘΛ, he⟩ := h Λ hΛ (hle.trans inf_le_left)
    exact ⟨Θ, hΘ, hΘΛ, le_inf (hΘΛ.trans (hle.trans inf_le_left))
      (((le_inf le_rfl (hΘΛ.trans (hle.trans inf_le_right))).trans_eq he.symm).trans inf_le_right)⟩

theorem relation_preserves (p : Correspondence C D Γ) {n : ℕ}
    (φ : FormulaTree) (v w : Fin n → bSet β) {Δ : β} (hΔ : Δ ≤ Γ)
    (hv : ∀ i, Δ ≤ p.relation (v i) (w i)) :
    Δ ⊓ formulaTruth C φ v = Δ ⊓ formulaTruth D φ w := by
  apply restricted_eq_of_local
  intro Λ hΛ hΛΔ
  obtain ⟨a, Θ, hΘ, hΘΛ, ha⟩ := p.exists_local_relation_tuple v w hΛ (fun i => hΛΔ.trans (hv i))
  refine ⟨Θ, hΘ, hΘΛ, ?_⟩
  exact (formula_congr C φ v (fun i => (a i).val.1) (fun i => (ha i).1)).trans
    (((p.elementary.restrict (hΘΛ.trans (hΛΔ.trans hΔ))) n φ a).trans
      (formula_congr D φ (fun i => (a i).val.2) w (fun i => bv_symm (ha i).2)))

theorem relation_unique (p : Correspondence C D Γ) (x y z : bSet β) :
    Γ ⊓ (p.relation x y ⊓ p.relation x z) ≤ y =ᴮ z := by
  let Δ := Γ ⊓ (p.relation x y ⊓ p.relation x z)
  have hr : Δ ≤ (x ∈ᴮ C.domain) ⊓ (y ∈ᴮ D.domain) :=
    (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans (p.relation_members x y)
  have heC : Δ ⊓ formulaTruth C (.equal (.var 0) (.var 1)) ![x, x] = Δ ⊓ (x =ᴮ x) :=
    InternalUltrapowerTerms.equality_value (hr.trans inf_le_left) (fun _ => rfl) (fun _ => rfl)
  have heD : Δ ⊓ formulaTruth D (.equal (.var 0) (.var 1)) ![y, z] = Δ ⊓ (y =ᴮ z) :=
    InternalUltrapowerTerms.equality_value (hr.trans inf_le_right) (fun _ => rfl) (fun _ => rfl)
  have he := p.relation_preserves (.equal (.var 0) (.var 1)) ![x, x] ![y, z]
    (show Δ ≤ Γ from inf_le_left) (by
      intro i; fin_cases i
      · exact inf_le_right.trans inf_le_left
      · exact inf_le_right.trans inf_le_right)
  exact (((le_inf le_rfl bv_refl).trans_eq heC.symm).trans_eq he).trans_eq heD |>.trans inf_le_right

noncomputable def graph (p : Correspondence C D Γ) : bSet β :=
  BooleanRelations.graph C.domain D.domain p.relation

theorem graph_function (p : Correspondence C D Γ)
    (hcover : ∀ x : bSet β, Γ ⊓ (x ∈ᴮ C.domain) ≤ ⨆ r : p.pairs, x =ᴮ r.val.1) :
    Γ ≤ is_function C.domain D.domain p.graph := by
  apply BooleanRelations.graph_is_function _ _ _ p.relation_ext_left p.relation_ext_right
  · intro x
    apply (le_inf inf_le_left (hcover x)).trans
    rw [inf_iSup_eq]
    apply iSup_le; intro r
    apply le_iSup_of_le r.val.2
    exact le_inf (inf_le_left.trans (p.members r.val r.property).2)
      (le_iSup_of_le r (le_inf inf_le_right bv_refl))
  · exact p.relation_unique

theorem graph_elementary (p : Correspondence C D Γ)
    (hcover : ∀ x : bSet β, Γ ⊓ (x ∈ᴮ C.domain) ≤ ⨆ r : p.pairs, x =ᴮ r.val.1) :
    Γ ≤ ElementaryMapValues.value C D p.graph := by
  apply ElementaryMapConstruction.value_of_tuples C D p.graph (p.graph_function hcover)
  intro n φ v w Δ hΔ _hv _hw hmap
  apply p.relation_preserves φ v w hΔ
  intro i
  exact ((hmap i).trans_eq (BooleanRelations.pair_mem_graph _ _ _
    p.relation_ext_left p.relation_ext_right _ _)).trans inf_le_right

theorem graph_surjective (p : Correspondence C D Γ)
    (hcover : ∀ y : bSet β, Γ ⊓ (y ∈ᴮ D.domain) ≤ ⨆ r : p.pairs, y =ᴮ r.val.2) :
    Γ ≤ is_surj C.domain D.domain p.graph := by
  apply le_iInf; intro y; rw [← deduction]
  apply (le_inf inf_le_left (hcover y)).trans
  rw [inf_iSup_eq]
  apply iSup_le; intro r
  apply le_iSup_of_le r.val.1
  have hx : Γ ⊓ (y =ᴮ r.val.2) ≤ r.val.1 ∈ᴮ C.domain :=
    inf_le_left.trans (p.members r.val r.property).1
  have hy : Γ ⊓ (y =ᴮ r.val.2) ≤ y ∈ᴮ D.domain := subst_congr_mem_left' (bv_symm inf_le_right)
    (inf_le_left.trans (p.members r.val r.property).2)
  apply le_inf hx
  rw [graph, BooleanRelations.pair_mem_graph _ _ _ p.relation_ext_left p.relation_ext_right]
  exact le_inf (le_inf hx hy) (le_iSup_of_le r (le_inf bv_refl inf_le_right))

end Scotts.Forcing.BooleanCorrespondences.Correspondence
end Mod_Scotts_Forcing_BooleanCorrespondenceGraph

section Mod_Scotts_Forcing_BooleanCorrespondenceUnions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Directed unions of Boolean partial elementary correspondences. Every
finite tuple is already contained in one stage; the names need not be checked. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanCorrespondences.Correspondence

open BooleanArithmeticTruth BooleanPartialElementarity

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]
variable {C D : Code β} {Γ : β}

section Directed

variable {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
variable (p : ι → Correspondence C D Γ)
variable (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))

noncomputable def directedUnion : Correspondence C D Γ where
  pairs := ⋃ i, (p i).pairs
  members := by
    intro z hz
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hz
    exact (p i).members z hi
  elementary := by
    intro n φ a
    let stage : Fin n → ι := fun i => (Set.mem_iUnion.mp (a i).property).choose
    obtain ⟨k, hk⟩ := Finite.bddAbove_range stage
    have hmem (i : Fin n) : (a i).val ∈ (p k).pairs :=
      hmono (hk ⟨i, rfl⟩) (Set.mem_iUnion.mp (a i).property).choose_spec
    exact (p k).elementary n φ (fun i => ⟨(a i).val, hmem i⟩)

theorem directedUnion_extends (i : ι) : (directedUnion p hmono).Extends (p i) :=
  fun _ hz => Set.mem_iUnion.mpr ⟨i, hz⟩

theorem directedUnion_countable [Countable ι] (hp : ∀ i, (p i).pairs.Countable) :
    (directedUnion p hmono).pairs.Countable := Set.countable_iUnion hp

end Directed

section WithBase

variable {ι : Type*} [LinearOrder ι]
variable (p₀ : Correspondence C D Γ) (p : ι → Correspondence C D Γ)
variable (hbase : ∀ i, (p i).Extends p₀)
variable (hmono : ∀ ⦃i j⦄, i ≤ j → (p j).Extends (p i))

def familyWithBase : WithBot ι → Correspondence C D Γ := WithBot.recBotCoe p₀ p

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

noncomputable def unionWithBase : Correspondence C D Γ :=
  directedUnion (familyWithBase p₀ p) (familyWithBase_monotone p₀ p hbase hmono)

theorem unionWithBase_extends_base : (unionWithBase p₀ p hbase hmono).Extends p₀ :=
  directedUnion_extends _ _ (⊥ : WithBot ι)

theorem unionWithBase_extends (i : ι) : (unionWithBase p₀ p hbase hmono).Extends (p i) :=
  directedUnion_extends _ _ (i : WithBot ι)

theorem unionWithBase_countable [Countable ι]
    (hp₀ : p₀.pairs.Countable) (hp : ∀ i, (p i).pairs.Countable) :
    (unionWithBase p₀ p hbase hmono).pairs.Countable := by
  apply directedUnion_countable
  intro i
  cases i using WithBot.recBotCoe with
  | bot => exact hp₀
  | coe i => exact hp i

end WithBase
end Scotts.Forcing.BooleanCorrespondences.Correspondence
end Mod_Scotts_Forcing_BooleanCorrespondenceUnions


