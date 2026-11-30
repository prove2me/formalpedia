-- Prove2me | Definitions.hex_dd.hex_51.Def_definable_saturated_scotts_34
-- name    : definable_saturated_scotts_34
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:25:23.703713+00:00
-- url     : https://prove2.me/theorems/dd51ac44-6098-5dba-ab16-cd57a57d0f45
-- title:
--   Definable saturated arithmetic: forcing and category library (part 34)
-- statement:
--   Part 34 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductFreshGenerics, Scotts.Cohen.RelativeConjugacyConstruction, Scotts.Cohen.RelativeCosetTreeHistory, Scotts.Cohen.RelativeTemplateFamilies, Scotts.Forcing.BooleanTypeRealization, Scotts.Forcing.ArithmeticSyntaxGrounding, Scotts.Forcing.BooleanArithmeticCodeCongruence, Scotts.Forcing.InternalLos, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_ed.hex_32.Def_definable_saturated_scotts_33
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

section Mod_Scotts_Cohen_ProductFreshGenerics
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Fresh Cohen reals over the full product base

Splitting the right coordinates also splits the actual product space while
retaining its entire left factor. The resulting rectangle presentation proves
genericity against all names for dense families in the enlarged base. No chain
condition or distributivity assumption on the left factor is used.
-/

namespace Scotts.Cohen.ProductFreshGenerics

open Set bSet Flypitch Flypitch.RegularOpens Scotts.Forcing ProductAlgebra
open ProductCoordinateFactors
open scoped Flypitch

variable {I X : Type} [TopologicalSpace X]

noncomputable def splitSpace (S : Set I) :
    X × Set I ≃ₜ (X × Set S) × Set {i : I // i ∉ S} :=
  ((Homeomorph.refl X).prodCongr (coordinateSplit S)).trans
    (Homeomorph.prodAssoc X (Set S) (Set {i : I // i ∉ S})).symm

noncomputable def splitAlgebra (S : Set I) :
    ProductAlgebra.Algebra (X × Set S) (Set {i : I // i ∉ S}) ≃o
      ProductAlgebra.Algebra X (Set I) where
  toFun := openPreimage (splitSpace S) (splitSpace S).continuous (splitSpace S).isOpenMap
  invFun := openPreimage (splitSpace S).symm
    (splitSpace S).symm.continuous (splitSpace S).symm.isOpenMap
  left_inv a := by
    apply Subtype.ext
    ext z
    exact congrArg (fun z => z ∈ a.val) ((splitSpace S).apply_symm_apply z) |>.to_iff
  right_inv a := by
    apply Subtype.ext
    ext z
    exact congrArg (fun z => z ∈ a.val) ((splitSpace S).symm_apply_apply z) |>.to_iff
  map_rel_iff' := (splitSpace S).surjective.preimage_subset_preimage_iff

@[simp] theorem splitAlgebra_rectangle (S : Set I)
    (a : ProductAlgebra.Algebra X (Set S)) (b : Scotts.Cohen.Algebra {i : I // i ∉ S}) :
    splitAlgebra S (rectangle a b) =
      embedding S a ⊓ rightHom (coordinateHom Sᶜ b) := by
  apply Subtype.ext
  rfl

variable [Nonempty X]

/-- An actual product rectangle presentation, with the complete left factor
included in the base. -/
theorem rectanglePresentation (S : Set I)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : I // i ∉ S}) :
    CohenRectanglePresentation (embedding (X := X) S)
      ((rightHom (X := X)).comp (complementCohenHom S ρ)) := by
  have hpos (q : Condition ℕ) : ⊥ < ρ q.value := by
    simpa only [map_bot] using ρ.strictMono q.value_pos
  have heq (a : ProductAlgebra.Algebra X (Set S)) (q : Condition ℕ) :
      productCondition (embedding S) (rightHom.comp (complementCohenHom S ρ)) a q =
        splitAlgebra S (rectangle a (ρ q.value)) := (splitAlgebra_rectangle S a _).symm
  constructor
  · intro a ha q
    rw [heq]
    simpa only [map_bot] using (splitAlgebra S).strictMono
      ((rectangle_pos_iff a (ρ q.value)).mpr ⟨ha, hpos q⟩)
  · intro c hc
    have hc' : ⊥ < (splitAlgebra S).symm c := by
      simpa only [map_bot] using (splitAlgebra S).symm.strictMono hc
    obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below _ hc'
    have hb' : ⊥ < ρ.symm b := by
      simpa only [map_bot] using ρ.symm.strictMono hb
    obtain ⟨q, hq⟩ := exists_condition_below hb'
    refine ⟨a, q, ha, ?_⟩
    rw [heq]
    apply (splitAlgebra S).le_symm_apply.mp
    apply le_trans (inf_le_inf_left _ (OrderHomClass.monotone rightHom ?_)) hab
    exact (ρ.monotone hq).trans_eq (ρ.apply_symm_apply b)
  · intro a b ha _ p q
    rw [heq, heq, (splitAlgebra S).le_iff_le,
      rectangle_le_iff ha (hpos p), ρ.le_iff_le]

theorem complement_real_meets_base_dense_names (S : Set I)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : I // i ∉ S}) :
    MeetsBaseDenseNames (embedding (X := X) S)
      (realName (fun n => rightHom (complementCohenHom S ρ (coordinateBit n)))) := by
  have h := product_real_meets_base_dense_names (embedding (X := X) S)
    ((rightHom (X := X)).comp (complementCohenHom S ρ)) (rectanglePresentation S ρ)
    (CompleteLatticeHom.id (ProductAlgebra.Algebra X (Set I)))
  exact h

noncomputable def freshComplementEquiv (e : ℕ ↪ I) :
    ℕ ≃ {i : I // i ∉ (Set.range e)ᶜ} :=
  Equiv.ofBijective (fun n => ⟨e n, by simp⟩) (by
    constructor
    · intro m n h
      exact e.injective (congrArg Subtype.val h)
    · rintro ⟨i, hi⟩
      have hi' : i ∈ Set.range e := by simpa using hi
      obtain ⟨n, rfl⟩ := hi'
      exact ⟨n, rfl⟩)

@[simp] theorem complement_fresh_bit (e : ℕ ↪ I) (n : ℕ) :
    complementCohenHom (Set.range e)ᶜ (cohenReindex (freshComplementEquiv e))
      (coordinateBit n) = coordinateBit (e n) := by
  change coordinateHom _ (cohenReindex _ (coordinateBit n)) = _
  rw [cohenReindex_bit, coordinateHom_coordinateBit]
  rfl

/-- The real on fresh coordinates meets every dense-family name from
`RO(X × 2^S)`, including names using arbitrary left-factor information. -/
theorem fresh_real_meets_base_dense_names (S : Set I) (e : ℕ ↪ I)
    (he : ∀ n, e n ∉ S) :
    MeetsBaseDenseNames (embedding (X := X) S)
      (realName (fun n => rightHom (coordinateBit (e n)))) := by
  have hST : S ⊆ (Set.range e)ᶜ := by
    intro i hi hir
    obtain ⟨n, rfl⟩ := hir
    exact he n hi
  have hg := complement_real_meets_base_dense_names (X := X) (Set.range e)ᶜ
    (cohenReindex (freshComplementEquiv e))
  simp only [complement_fresh_bit] at hg
  intro D
  have h := hg (homName (inclusion (X := X) hST) D)
  simpa only [densityValue_homName, homName_comp,
    ← CompleteLatticeHom.comp_apply, embedding_comp_inclusion] using h

theorem exists_fresh_real [Uncountable I] (S : Set I) (hS : S.Countable) :
    ∃ e : ℕ ↪ I, (∀ n, e n ∉ S) ∧
      MeetsBaseDenseNames (embedding (X := X) S)
        (realName (fun n => rightHom (coordinateBit (e n)))) := by
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal S hS
  exact ⟨e, he, fresh_real_meets_base_dense_names S e he⟩

end Scotts.Cohen.ProductFreshGenerics
end Mod_Scotts_Cohen_ProductFreshGenerics

section Mod_Scotts_Cohen_RelativeConjugacyConstruction
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The actual collapse-valued relative conjugacy recursion

The native algebraic invariant and the condition-sensitive local intertwining
invariant are proved separately. A scheduled coordinate is captured on every
piece of its task label, with no native decoding of the whole schedule.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeConjugacyConstruction

open Scotts.Forcing CollapsedRequirementSchedule RelativeConjugacyStep
open RelativeConjugacyKernels

variable {I ι : Type} {J : Type*} [Uncountable I] [Countable J]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

abbrev stateBound (hI : Cardinal.mk I ≤ Cardinal.continuum) :=
  coordinatePartialAuto_cardinal_le_continuum hI

def relation (p₀ : CoordinatePartialAuto I) (x y : Alphabet I) : Prop :=
  (stateOf p₀ x).Extends (stateOf p₀ y)

section Recursion

variable [LinearOrder ι] [WellFoundedLT ι] [∀ i : ι, Countable (Set.Iio i)]
variable (p₀ : CoordinatePartialAuto I) (hI : Cardinal.mk I ≤ Cardinal.continuum)
  (g h : J → RelativeGroup I) (hg : IsLocallyGenericFamily g) (hh : IsLocallyGenericFamily h)
variable (u : ι → bSet 𝔹_collapse.{0})
  (hu : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤ u i ∈ᴮ check (catalogue hI))

noncomputable def taggedInput (i : ι) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map hI (alphabetBound hI) Sum.inl (u i) (hu i)

omit [LinearOrder ι] [WellFoundedLT ι] [∀ i : ι, Countable (Set.Iio i)] in
theorem taggedInput_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    taggedInput hI u hu i ∈ᴮ check (catalogue (alphabetBound hI)) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

noncomputable def taggedState (i : ι) : bSet 𝔹_collapse.{0} :=
  (CollapseKernelRecursion.stage (alphabetBound hI)
    (taggedInput hI u hu) (taggedInput_mem hI u hu)
    (RelativeConjugacyStep.step hI p₀ g h hg hh) i).val

theorem taggedState_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    taggedState p₀ hI g h hg hh u hu i ∈ᴮ check (catalogue (alphabetBound hI)) :=
  (CollapseKernelRecursion.stage _ _ _ _ i).property

noncomputable def stateName (i : ι) : bSet 𝔹_collapse.{0} :=
  CollapseCatalogueMaps.map (alphabetBound hI) (stateBound hI) (stateOf p₀)
    (taggedState p₀ hI g h hg hh u hu i) (taggedState_mem p₀ hI g h hg hh u hu i)

theorem stateName_mem (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    stateName p₀ hI g h hg hh u hu i ∈ᴮ check (catalogue (stateBound hI)) :=
  CollapseCatalogueMaps.map_mem _ _ _ _ _

omit [WellFoundedLT ι] in
theorem kernel_preserves (i : ι) (input : Alphabet I) (prev : Set.Iio i → Alphabet I)
    (hp : CollapseKernelInvariants.Good (relation p₀) (Sum.inr p₀) prev)
    (z : Alphabet I) (a : 𝔹_collapse.{0}) (ha : ⊥ < a)
    (hz : a ≤ (RelativeConjugacyStep.step hI p₀ g h hg hh i input prev).val =ᴮ
      check (code (alphabetBound hI) z)) :
    relation p₀ z (Sum.inr p₀) ∧ ∀ j, relation p₀ z (prev j) :=
  RelativeConjugacyStep.step_spec hI p₀ g h hg hh i input prev hp z ha hz

theorem taggedState_label_base (i : ι) (z : Alphabet I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hz : a ≤ taggedState p₀ hI g h hg hh u hu i =ᴮ check (code (alphabetBound hI) z)) :
    (stateOf p₀ z).Extends p₀ :=
  CollapseKernelInvariants.stage_label_base _ _ _ _ (relation p₀) (Sum.inr p₀)
    (fun z => (stateOf p₀ z).extends_refl) (kernel_preserves p₀ hI g h hg hh) i z ha hz

theorem taggedState_labels_related {i j : ι} (hij : i ≤ j) (z w : Alphabet I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hz : a ≤ taggedState p₀ hI g h hg hh u hu i =ᴮ check (code (alphabetBound hI) z))
    (hw : a ≤ taggedState p₀ hI g h hg hh u hu j =ᴮ check (code (alphabetBound hI) w)) :
    (stateOf p₀ w).Extends (stateOf p₀ z) :=
  CollapseKernelInvariants.stage_labels_related _ _ _ _ (relation p₀) (Sum.inr p₀)
    (fun z => (stateOf p₀ z).extends_refl) (kernel_preserves p₀ hI g h hg hh) hij z w ha hz hw

theorem predecessor_good (i : ι) (prev : Set.Iio i → Alphabet I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a)
    (hp : ∀ j, a ≤ taggedState p₀ hI g h hg hh u hu j.val =ᴮ
      check (code (alphabetBound hI) (prev j))) : InitialGood p₀ i prev :=
  CollapseKernelInvariants.predecessor_reading_good _ _ _ _ (relation p₀) (Sum.inr p₀)
    (fun z => (stateOf p₀ z).extends_refl) (kernel_preserves p₀ hI g h hg hh) i prev ha hp

theorem state_extends_base (i : ι) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : {p : CoordinatePartialAuto I // p.Extends p₀},
      stateName p₀ hI g h hg hh u hu i =ᴮ check (code (stateBound hI) p.val) := by
  apply FiniteCheck.le_of_locally_le
  intro a ha _
  obtain ⟨z, d, hd, hda, hz⟩ := exists_local_decode _ _ ha
    (le_top.trans (taggedState_mem p₀ hI g h hg hh u hu i))
  have hp := taggedState_label_base p₀ hI g h hg hh u hu i z hd hz
  have he := CollapseCatalogueMaps.map_computes (alphabetBound hI) (stateBound hI) (stateOf p₀) _
    (taggedState_mem p₀ hI g h hg hh u hu i) z hz
  exact ⟨d, hd, hda, le_iSup_of_le ⟨stateOf p₀ z, hp⟩ he⟩

theorem states_coherent {i j : ι} (hij : i ≤ j) : (⊤ : 𝔹_collapse.{0}) ≤
    ⨆ p : CoordinatePartialAuto I, ⨆ q : {q : CoordinatePartialAuto I // q.Extends p},
      (stateName p₀ hI g h hg hh u hu i =ᴮ check (code (stateBound hI) p)) ⊓
      (stateName p₀ hI g h hg hh u hu j =ᴮ check (code (stateBound hI) q.val)) := by
  apply FiniteCheck.le_of_locally_le
  intro a ha _
  obtain ⟨z, d, hd, hda, hz⟩ := exists_local_decode _ _ ha
    (le_top.trans (taggedState_mem p₀ hI g h hg hh u hu i))
  obtain ⟨w, e, he, hed, hw⟩ := exists_local_decode _ _ hd
    (le_top.trans (taggedState_mem p₀ hI g h hg hh u hu j))
  have hz' := hed.trans hz
  have hp := taggedState_labels_related p₀ hI g h hg hh u hu hij z w he hz' hw
  have hez := CollapseCatalogueMaps.map_computes (alphabetBound hI) (stateBound hI) (stateOf p₀) _
    (taggedState_mem p₀ hI g h hg hh u hu i) z hz'
  have hew := CollapseCatalogueMaps.map_computes (alphabetBound hI) (stateBound hI) (stateOf p₀) _
    (taggedState_mem p₀ hI g h hg hh u hu j) w hw
  exact ⟨e, he, hed.trans hda, le_iSup_of_le (stateOf p₀ z)
    (le_iSup_of_le ⟨stateOf p₀ w, hp⟩ (le_inf hez hew))⟩

/-- The semantic invariant is dense local validity on the retained region,
not a common ground reading of the whole stage label. -/
theorem taggedState_local_good (Γ : 𝔹_collapse.{0})
    (hbase : Γ ≤ validityValue g h p₀) (i : ι) (z : Alphabet I)
    {a : 𝔹_collapse.{0}} (ha : ⊥ < a) (haΓ : a ≤ Γ)
    (hz : a ≤ taggedState p₀ hI g h hg hh u hu i =ᴮ check (code (alphabetBound hI) z)) :
    ∃ d, ⊥ < d ∧ d ≤ a ∧ Good g h (stateOf p₀ z) d := by
  apply CollapseKernelLocalInvariants.stage_local_certificate (alphabetBound hI)
    (taggedInput hI u hu) (taggedInput_mem hI u hu)
    (RelativeConjugacyStep.step hI p₀ g h hg hh)
    (fun z a => Good g h (stateOf p₀ z) a) Γ ?_ i z ha haΓ hz
  intro k input prev b hb hbΓ hprev w hw
  exact RelativeConjugacyStep.step_local_good hI p₀ g h hg hh k input prev w
    hb (hbΓ.trans hbase) hprev hw

theorem state_label_validity (Γ : 𝔹_collapse.{0})
    (hbase : Γ ≤ validityValue g h p₀) (i : ι) (p : CoordinatePartialAuto I) :
    Γ ⊓ (stateName p₀ hI g h hg hh u hu i =ᴮ check (code (stateBound hI) p)) ≤
      validityValue g h p := by
  apply le_validity_of_dense
  intro a ha hle
  obtain ⟨z, d, hd, hda, hz⟩ := exists_local_decode _ _ ha
    (le_top.trans (taggedState_mem p₀ hI g h hg hh u hu i))
  have hm := CollapseCatalogueMaps.map_computes (alphabetBound hI) (stateBound hI) (stateOf p₀) _
    (taggedState_mem p₀ hI g h hg hh u hu i) z hz
  have hp : stateOf p₀ z = p := local_decode_unique (stateBound hI)
    (stateName p₀ hI g h hg hh u hu i) hd hm ((hda.trans hle).trans inf_le_right)
  obtain ⟨e, he, hed, hgood⟩ := taggedState_local_good p₀ hI g h hg hh u hu Γ hbase i z hd
    ((hda.trans hle).trans inf_le_left) hz
  exact ⟨e, he, hed.trans hda, hp ▸ hgood⟩

/-- Every positive occurrence of a coordinate task is covered by labels of
stage maps containing that coordinate. -/
theorem stage_captures (i : ι) (x : I) :
    (u i =ᴮ check (code hI x)) ≤
      ⨆ p : {p : CoordinatePartialAuto I // x ∈ p.coordinates},
        stateName p₀ hI g h hg hh u hu i =ᴮ check (code (stateBound hI) p.val) := by
  apply FiniteCheck.le_of_locally_le
  intro a ha htask
  obtain ⟨input, prev, d, hd, hda, hi, hp, hc⟩ :=
    CollapseKernelRecursion.exists_local_computation (alphabetBound hI)
      (taggedInput hI u hu) (taggedInput_mem hI u hu)
      (RelativeConjugacyStep.step hI p₀ g h hg hh) i ha
  have hin : input = Sum.inl x := local_decode_unique _ _ hd hi
    (CollapseCatalogueMaps.map_computes hI (alphabetBound hI) Sum.inl (u i) (hu i) x
      (hda.trans htask))
  subst input
  have hgood := predecessor_good p₀ hI g h hg hh u hu i prev hd hp
  obtain ⟨z, e, he, hed, hz⟩ := exists_local_decode _ _ hd
    (le_top.trans (taggedState_mem p₀ hI g h hg hh u hu i))
  have hk := bv_trans (bv_symm (hed.trans hc)) hz
  have hx := RelativeConjugacyStep.step_capture hI p₀ g h hg hh i x prev hgood z he hk
  have hm := CollapseCatalogueMaps.map_computes (alphabetBound hI) (stateBound hI) (stateOf p₀) _
    (taggedState_mem p₀ hI g h hg hh u hu i) z hz
  exact ⟨e, he, hed.trans hda, le_iSup_of_le ⟨stateOf p₀ z, hx⟩ hm⟩

end Recursion
end Scotts.Cohen.RelativeConjugacyConstruction
end Mod_Scotts_Cohen_RelativeConjugacyConstruction

section Mod_Scotts_Cohen_RelativeCosetTreeHistory
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Native predecessor histories for the relative coset tree

Coherence and row injectivity are purely algebraic properties of the native
history. Semantic validity is separate: each pair is required only from its
insertion stage onward. Cofinal-tail completion and countable tuple assembly
then give validity of the exact completed predecessor union.
-/

open collapse_algebra

namespace Scotts.Cohen.RelativeCosetTree

open RelativeConjugacyKernels

variable {I T : Type} {K : Type*}

def historySource (n : K → NodeData I T) (bits : K → Bool) (k : K) : T :=
  (n k).edge (bits k)

def historyTarget (n : K → NodeData I T) (k : K) : T := (n k).target

/-- Native partial maps increase, independently of all semantic assertions. -/
def CoherentHistory [Preorder K] (n : K → NodeData I T) : Prop :=
  ∀ ⦃β γ : K⦄, β ≤ γ → (n γ).map.Extends (n β).map

/-- The predecessor invariant used by a new algebraic splitting step. -/
def GoodHistory [Preorder K] (n : K → NodeData I T) (bits : K → Bool) : Prop :=
  CoherentHistory n ∧ Function.Injective (historySource n bits) ∧
    Function.Injective (historyTarget n)

namespace GoodHistory

variable [Preorder K] {n : K → NodeData I T} {bits : K → Bool}

theorem coherent (h : GoodHistory n bits) : CoherentHistory n := h.1

theorem source_injective (h : GoodHistory n bits) :
    Function.Injective (historySource n bits) := h.2.1

theorem target_injective (h : GoodHistory n bits) :
    Function.Injective (historyTarget n) := h.2.2

end GoodHistory

section Union

variable [LinearOrder K] [Countable K]
variable (n : K → NodeData I T) (hcoh : CoherentHistory n)

/-- The exact native union, with an empty initial map so that an empty
predecessor family is included without a separate choice of a stage. -/
noncomputable def historyUnion : CoordinatePartialAuto I :=
  CoordinatePartialAuto.unionWithBase (CoordinatePartialAuto.empty I)
    (fun k => (n k).map) (fun k => (n k).map.extends_empty) hcoh

theorem historyUnion_extends (k : K) : (historyUnion n hcoh).Extends (n k).map :=
  CoordinatePartialAuto.unionWithBase_extends _ _ _ _ k

theorem historyUnion_extends_empty :
    (historyUnion n hcoh).Extends (CoordinatePartialAuto.empty I) :=
  CoordinatePartialAuto.unionWithBase_extends_base _ _ _ _

local instance cosetTreeHistoryTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Actual singleton certificates on each pair's cofinal tail give a full
tuple certificate on the same positive condition. -/
theorem good_historyUnion (F : T → RelativeGroup I) (bits : K → Bool)
    (Γ : 𝔹_collapse.{0}) (hΓ : ⊥ < Γ)
    (hpair : ∀ β γ : K, β ≤ γ →
      Good (fun _ : Unit => F (historySource n bits β))
        (fun _ : Unit => F (historyTarget n β)) (n γ).map Γ) :
    Good (fun β => F (historySource n bits β))
      (fun β => F (historyTarget n β)) (historyUnion n hcoh) Γ := by
  apply good_of_singletons
  intro β
  exact RelativeIntertwinerTailUnions.good_unionWithBase_tail
    (fun _ : Unit => F (historySource n bits β))
    (fun _ : Unit => F (historyTarget n β))
    (CoordinatePartialAuto.empty I) (fun k => (n k).map)
    (fun k => (n k).map.extends_empty) hcoh β hΓ (hpair β)

/-- Boolean validity from each pair's insertion stage onward passes to
the exact completed predecessor union and assembles for the entire tuple.
This asserts dense local validity, not a common certificate on all of Γ. -/
theorem validity_historyUnion (F : T → RelativeGroup I) (bits : K → Bool)
    (Γ : 𝔹_collapse.{0})
    (hpair : ∀ β γ : K, β ≤ γ → Γ ≤
      validityValue (fun _ : Unit => F (historySource n bits β))
        (fun _ : Unit => F (historyTarget n β)) (n γ).map) :
    Γ ≤ validityValue (fun β => F (historySource n bits β))
      (fun β => F (historyTarget n β)) (historyUnion n hcoh) := by
  apply validity_of_singletons
  intro β
  exact RelativeIntertwinerTailUnions.validity_unionWithBase_tail
    (fun _ : Unit => F (historySource n bits β))
    (fun _ : Unit => F (historyTarget n β))
    (CoordinatePartialAuto.empty I) (fun k => (n k).map)
    (fun k => (n k).map.extends_empty) hcoh β Γ (hpair β)

end Union
end Scotts.Cohen.RelativeCosetTree
end Mod_Scotts_Cohen_RelativeCosetTreeHistory

section Mod_Scotts_Cohen_RelativeTemplateFamilies
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local ground-template generic families in the full relative product group

The collapse-valued omega-one schedule and the actual relative resolving
kernels supply coherent partial-state names. Their completed relative actions
extend the prescribed native base maps exactly and satisfy every ground
requirement on a positive left refinement. No ambient CH or preexisting task
schedule is assumed. The templates are ground objects; no claim about arbitrary
internally presented factors is included.
-/

open bSet Flypitch Flypitch.RegularOpens collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeTemplateFamilies

open CollapsedRequirementSchedule CollapsedRequirementPrefixes
open CollapsedOmegaOneSchedule CollapsedPartialAutoActions CountableRowStates
open RelativeGenericConstruction

variable {I R L : Type} [Uncountable I]

local instance : TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Full relative multipliers extending every prescribed base factor exactly,
with local satisfaction of all native requirements for the given matrix. -/
theorem exists_locally_satisfying_extensions
    (p₀ : R → CoordinatePartialAuto I)
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hL : Cardinal.mk L ≤ Cardinal.continuum)
    (Q : R → L → RelativeGroup I) :
    ∃ g : R → RelativeGroup I,
      (∀ r (b : coordinateFactor (p₀ r).coordinates),
        (g r).val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.cohenEmbedding I ((p₀ r).iso b).val) ∧
      LocallySatisfiesMatrix Q g := by
  classical
  let : ∀ i : OmegaOne, Countable (Set.Iio i) := initialSegment_countable
  let : Nonempty OmegaOne := Cardinal.mk_ne_zero_iff.mp (by
    change Cardinal.mk ((Cardinal.aleph 1 : Cardinal.{0}).ord.ToType) ≠ 0
    rw [Cardinal.mk_ord_toType]
    exact ne_of_gt (Cardinal.aleph_pos 1))
  let : Nonempty (GenericRequirement I R L) := ⟨GenericRequirement.empty⟩
  obtain ⟨u, hu, hcover⟩ := exists_schedule_values (taskBound hI hR hL)
  let v := stateName p₀ hI hR hL Q u hu
  have hv : ∀ i, (⊤ : 𝔹_collapse.{0}) ≤
      v i ∈ᴮ check (catalogue (stateBound hI hR p₀)) :=
    stateName_mem p₀ hI hR hL Q u hu
  have hcoh : ∀ i j, i ≤ j → (⊤ : 𝔹_collapse.{0}) ≤
      ⨆ p : State p₀, ⨆ s : {s : State p₀ // Extends s p},
        (v i =ᴮ check (code (stateBound hI hR p₀) p)) ⊓
        (v j =ᴮ check (code (stateBound hI hR p₀) s.val)) :=
    fun _ _ hij => states_coherent p₀ hI hR hL Q u hu hij
  obtain ⟨g, hg⟩ := CollapsedStateLimits.exists_family_completion hI hR p₀ v hv hcoh
  refine ⟨g, ?_, ?_⟩
  · intro r b
    let i : OmegaOne := Classical.choice inferInstance
    have hbcover := state_extends_base p₀ hI hR hL Q u hu i
    have he : CollapseCohen.collapseEmbedding I ⊤ ⊓
          (g r).val (CollapseCohen.cohenEmbedding I b.val) =
        CollapseCohen.collapseEmbedding I ⊤ ⊓
          CollapseCohen.cohenEmbedding I ((p₀ r).iso b).val := by
      apply CollapsedStateCoherence.cut_eq_of_cover ⊤
        (fun p : {p : State p₀ // Extends p (base p₀)} =>
          v i =ᴮ check (code (stateBound hI hR p₀) p.val)) hbcover
      intro p
      let b' : coordinateFactor (p.val.val r).coordinates :=
        includeCoordinateFactor (p.property r).coordinates b
      have hp : ⊤ ⊓ (v i =ᴮ check (code (stateBound hI hR p₀) p.val)) ≤
          CollapsedStateLimits.stateLabel hI hR p₀ v i p.val := inf_le_right
      have hmap := hg r i p.val _ hp b'
      have hvalue : ((p.val.val r).iso b').val = ((p₀ r).iso b).val :=
        (p.property r).apply b b'.property
      rw [hvalue] at hmap
      simpa only [b', includeCoordinateFactor] using hmap
    simpa only [map_top, top_inf_eq] using he
  · intro d a ha
    let a₀ : 𝔹_collapse.{0} := a
    have ha₀ : (⊥ : 𝔹_collapse.{0}) < a₀ := ha
    have hpos : (⊥ : 𝔹_collapse.{0}) <
        a₀ ⊓ (⨆ i, u i =ᴮ check (code (taskBound hI hR hL) d)) := by
      rw [inf_eq_left.mpr (show a₀ ≤ ⨆ i, u i =ᴮ check (code (taskBound hI hR hL) d)
        from le_top.trans (hcover d))]
      exact ha₀
    rw [inf_iSup_eq] at hpos
    obtain ⟨i, hi⟩ := bot_lt_iSup.mp hpos
    obtain ⟨s, δ, hδ, hδa, hs, hres⟩ :=
      stage_local_resolves p₀ hI hR hL Q u hu i d hi inf_le_right
    refine ⟨δ, hδ, hδa.trans inf_le_left, ?_⟩
    exact hres.satisfied d Q δ hδ g (fun r b => hg r i s δ hs b)

/-- Every native column selection gives a locally generic relative family.
The selector is arbitrary and need not be injective. -/
theorem exists_locally_generic_matrix_extensions
    (p₀ : R → CoordinatePartialAuto I)
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hR : Cardinal.mk R ≤ Cardinal.continuum)
    (hL : Cardinal.mk L ≤ Cardinal.continuum)
    (Q : R → L → RelativeGroup I) :
    ∃ g : R → RelativeGroup I,
      (∀ r (b : coordinateFactor (p₀ r).coordinates),
        (g r).val (CollapseCohen.cohenEmbedding I b.val) =
          CollapseCohen.cohenEmbedding I ((p₀ r).iso b).val) ∧
      ∀ f : R → L, IsLocallyGenericFamily (fun r => g r * Q r (f r)) := by
  obtain ⟨g, hg, hlocal⟩ := exists_locally_satisfying_extensions p₀ hI hR hL Q
  exact ⟨g, hg, hlocal.generic_selection⟩

end Scotts.Cohen.RelativeTemplateFamilies
end Mod_Scotts_Cohen_RelativeTemplateFamilies

section Mod_Scotts_Forcing_BooleanTypeRealization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Countable complete-type realization extends a Boolean partial elementary
correspondence. The realization hypothesis is isolated for instantiation by the
literal internal saturation predicate. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanTypeRealization

open BooleanArithmeticTruth BooleanPartialElementarity BooleanArithmeticRenaming
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def SignedRealization (C : Code β) (Γ : β) : Prop :=
  ∀ (n : ℕ → ℕ) (p : ℕ → FormulaTree) (v : (i : ℕ) → Fin (n i) → bSet β) (b : ℕ → β),
    (∀ i j, Γ ≤ v i j ∈ᴮ C.domain) →
    (∀ K : ℕ, Γ ≤ ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓
      ⨅ i : Fin K, _root_.biimp (b i.val)
        (formulaTruth C (p i.val) (Fin.snoc (α := fun _ => bSet β) (v i.val) x))) →
    ∃ y : bSet β, Γ ≤ y ∈ᴮ C.domain ∧
      ∀ i, Γ ⊓ formulaTruth C (p i) (Fin.snoc (α := fun _ => bSet β) (v i) y) = Γ ⊓ b i

theorem complete_type_realized (C D : Code β) {ι : Type*} [Countable ι]
    (v w : ι → bSet β) {Γ : β} (h : Preserves C D v w Γ)
    (hw : ∀ i, Γ ≤ w i ∈ᴮ D.domain) (hD : SignedRealization D Γ)
    (x : bSet β) (hx : Γ ≤ x ∈ᴮ C.domain) :
    ∃ y : bSet β, Γ ≤ y ∈ᴮ D.domain ∧
      ∀ (n : ℕ) (p : FormulaTree) (a : Fin n → ι),
        Γ ⊓ formulaTruth C p (Fin.snoc (α := fun _ => bSet β) (v ∘ a) x) =
          Γ ⊓ formulaTruth D p (Fin.snoc (α := fun _ => bSet β) (w ∘ a) y) := by
  classical
  let T := (n : ℕ) × (FormulaTree × (Fin n → ι))
  let : Nonempty T := ⟨⟨0, .falsum, Fin.elim0⟩⟩
  obtain ⟨e, he⟩ := exists_surjective_nat T
  let n : ℕ → ℕ := fun i => (e i).1
  let p : ℕ → FormulaTree := fun i => (e i).2.1
  let a : (i : ℕ) → Fin (n i) → ι := fun i => (e i).2.2
  let b : ℕ → β := fun i => formulaTruth C (p i)
    (Fin.snoc (α := fun _ => bSet β) (v ∘ a i) x)
  have hf (K : ℕ) : Γ ≤ ⨆ y : bSet β, (y ∈ᴮ D.domain) ⊓
      ⨅ i : Fin K, _root_.biimp (b i.val)
        (formulaTruth D (p i.val) (Fin.snoc (α := fun _ => bSet β) (w ∘ a i.val) y)) :=
    finite_complete_type_realizable C D v w h (fun i : Fin K => n i.val)
      (fun i => p i.val) (fun i => a i.val) x hx
  obtain ⟨y, hy, hreal⟩ := hD n p (fun i => w ∘ a i) b (fun i j => hw (a i j)) hf
  refine ⟨y, hy, ?_⟩
  intro m q c
  obtain ⟨i, hi⟩ := he ⟨m, q, c⟩
  have hr := (hreal i).symm
  dsimp only [n, p, a, b] at hr
  rw [hi] at hr
  exact hr

theorem preserves_option (C D : Code β) {ι : Type*} [Nonempty ι]
    (v w : ι → bSet β) (x y : bSet β) {Γ : β}
    (h : ∀ (n : ℕ) (p : FormulaTree) (a : Fin n → ι),
      Γ ⊓ formulaTruth C p (Fin.snoc (α := fun _ => bSet β) (v ∘ a) x) =
        Γ ⊓ formulaTruth D p (Fin.snoc (α := fun _ => bSet β) (w ∘ a) y)) :
    Preserves C D (fun i : Option ι => i.elim x v) (fun i : Option ι => i.elim y w) Γ := by
  classical
  intro n p a
  let c : Fin n → ι := fun i => (a i).getD (Classical.choice ‹Nonempty ι›)
  let ρ : Fin n → Fin (n + 1) := fun i => if a i = none then Fin.last n else i.castSucc
  have hc (z : ι → bSet β) (b : bSet β) :
      (Fin.snoc (α := fun _ => bSet β) (z ∘ c) b) ∘ ρ =
        (fun i : Option ι => i.elim b z) ∘ a := by
    funext i
    cases hai : a i with
    | none => simp [Function.comp_def, ρ, hai]
    | some j => simp [Function.comp_def, ρ, c, hai]
  have hr := h n (formulaRename ρ p) c
  rw [formulaRename_truth, formulaRename_truth, hc, hc] at hr
  exact hr

/-- One-point extension, including every formula with repeated occurrences of
the new point and arbitrary old parameters. -/
theorem exists_extension (C D : Code β) {ι : Type*} [Countable ι] [Nonempty ι]
    (v w : ι → bSet β) {Γ : β} (h : Preserves C D v w Γ)
    (hw : ∀ i, Γ ≤ w i ∈ᴮ D.domain) (hD : SignedRealization D Γ)
    (x : bSet β) (hx : Γ ≤ x ∈ᴮ C.domain) :
    ∃ y : bSet β, Γ ≤ y ∈ᴮ D.domain ∧
      Preserves C D (fun i : Option ι => i.elim x v) (fun i : Option ι => i.elim y w) Γ := by
  obtain ⟨y, hy, htype⟩ := complete_type_realized C D v w h hw hD x hx
  exact ⟨y, hy, preserves_option C D v w x y htype⟩

end Scotts.Forcing.BooleanTypeRealization
end Mod_Scotts_Forcing_BooleanTypeRealization

section Mod_Scotts_Forcing_ArithmeticSyntaxGrounding
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The literal arithmetic syntax predicate recognizes precisely ground finite
formula trees, locally under arbitrary Boolean conditions. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticSyntaxGrounding

open ArithmeticCheckSets ArithmeticCertificateValues ArithmeticTermCertificates
open ArithmeticFormulaValues ArithmeticFormulaCertificates SyntaxGrounding FiniteCheck
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

noncomputable def termConstructor (T : bSet β) : β :=
  (⨅ i : bSet β, imp (i ∈ᴮ omega) (varCode i ∈ᴮ T)) ⊓
    ((zeroCode ∈ᴮ T) ⊓ ((oneCode ∈ᴮ T) ⊓
      ((⨅ t : bSet β, imp (t ∈ᴮ T) (⨅ s : bSet β, imp (s ∈ᴮ T) (binaryB 3 t s ∈ᴮ T))) ⊓
        (⨅ t : bSet β, imp (t ∈ᴮ T) (⨅ s : bSet β, imp (s ∈ᴮ T) (binaryB 4 t s ∈ᴮ T))))))

noncomputable def formulaConstructor (T F : bSet β) : β :=
  (botCode ∈ᴮ F) ⊓
    ((⨅ t : bSet β, imp (t ∈ᴮ T) (⨅ s : bSet β, imp (s ∈ᴮ T) (binaryB 6 t s ∈ᴮ F))) ⊓
      ((⨅ p : bSet β, imp (p ∈ᴮ F) (⨅ q : bSet β, imp (q ∈ᴮ F) (binaryB 7 p q ∈ᴮ F))) ⊓
        (⨅ p : bSet β, imp (p ∈ᴮ F) (allCode p ∈ᴮ F))))

noncomputable def formulaCodeValue (p : bSet β) : β :=
  ⨅ T : bSet β, ⨅ F : bSet β, imp (termConstructor T ⊓ formulaConstructor T F) (p ∈ᴮ F)

private theorem binary_clause {D T : bSet β} {k : ℕ} {Γ : β}
    (h : Γ ≤ ⨅ x : bSet β, imp (x ∈ᴮ T)
      (⨅ y : bSet β, imp (y ∈ᴮ T) (binaryB k x y ∈ᴮ D)))
    {x y : bSet β} (hx : Γ ≤ x ∈ᴮ T) (hy : Γ ≤ y ∈ᴮ T) : Γ ≤ binaryB k x y ∈ᴮ D :=
  (le_inf (((le_inf (h.trans (iInf_le _ x)) hx).trans bv_imp_elim).trans (iInf_le _ y)) hy).trans bv_imp_elim

theorem term_mem_constructor (T : bSet β) (t : TermTree) : termConstructor T ≤ termName t ∈ᴮ T := by
  induction t with
  | var i => exact (le_inf (inf_le_left.trans (iInf_le _ (check (PSet.ofNat i))))
      (le_top.trans (ArithmeticOperations.numeral_mem_omega i))).trans bv_imp_elim
  | zero => exact inf_le_right.trans inf_le_left
  | one => exact inf_le_right.trans (inf_le_right.trans inf_le_left)
  | add t s ht hs => exact binary_clause (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))) ht hs
  | mul t s ht hs => exact binary_clause (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))) ht hs

theorem formula_mem_constructor (T F : bSet β) (p : FormulaTree) :
    termConstructor T ⊓ formulaConstructor T F ≤ formulaName p ∈ᴮ F := by
  induction p with
  | falsum => exact inf_le_right.trans inf_le_left
  | equal t s =>
    exact binary_clause (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (inf_le_left.trans (term_mem_constructor T t)) (inf_le_left.trans (term_mem_constructor T s))
  | imp p q hp hq => exact binary_clause (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))) hp hq
  | all p hp => exact (le_inf (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans
      (iInf_le _ (formulaName p)))))) hp).trans bv_imp_elim

private theorem binary_name_closed (D E F : ZFSet.{0}) (f : bSet β → bSet β → bSet β)
    (hc : ∀ {Γ x x' y y'}, Γ ≤ x =ᴮ x' → Γ ≤ y =ᴮ y' → Γ ≤ f x y =ᴮ f x' y')
    (hf : ∀ (a : D) (b : E), (⊤ : β) ≤ f (name a.val) (name b.val) ∈ᴮ name F) :
    (⊤ : β) ≤ ⨅ x : bSet β, imp (x ∈ᴮ name D)
      (⨅ y : bSet β, imp (y ∈ᴮ name E) (f x y ∈ᴮ name F)) := by
  apply le_iInf; intro x; rw [← deduction]
  apply le_iInf; intro y; rw [← deduction]
  apply le_of_locally_le; intro Γ hΓ hle
  obtain ⟨a, Δ, hΔ, hΔΓ, hx⟩ := exists_local_name D x hΓ (hle.trans (inf_le_left.trans inf_le_right))
  obtain ⟨b, Θ, hΘ, hΘΔ, hy⟩ := exists_local_name E y hΔ (hΔΓ.trans (hle.trans inf_le_right))
  exact ⟨Θ, hΘ, hΘΔ.trans hΔΓ, subst_congr_mem_left'
    (bv_symm (hc (hΘΔ.trans hx) hy)) (le_top.trans (hf a b))⟩

theorem term_catalogue_constructor : (⊤ : β) ≤ termConstructor (name Scotts.Arithmetic.TermEvaluation.allTermCodes) := by
  refine le_inf ?_ (le_inf (termName_mem_catalogue .zero) (le_inf (termName_mem_catalogue .one) (le_inf ?_ ?_)))
  · apply le_iInf; intro i; rw [← deduction]
    apply le_of_locally_le; intro Γ hΓ hle
    obtain ⟨n, Δ, hΔ, hΔΓ, hn⟩ := eq_check_of_mem_check hΓ (hle.trans inf_le_right)
    exact ⟨Δ, hΔ, hΔΓ, subst_congr_mem_left' (bv_symm (pair_congr bv_refl hn))
      (le_top.trans (termName_mem_catalogue (.var n.down)))⟩
  · apply binary_name_closed _ _ _ (binaryB 3) (fun hx hy => pair_congr bv_refl (pair_congr hx hy))
    intro a b
    obtain ⟨t, ht⟩ := ZFSet.mem_range.mp a.property
    obtain ⟨s, hs⟩ := ZFSet.mem_range.mp b.property
    rw [← ht, ← hs]
    exact subst_congr_mem_left' (pair_congr bv_refl (pair_congr (termName_code t) (termName_code s)))
      (termName_mem_catalogue (.add t s))
  · apply binary_name_closed _ _ _ (binaryB 4) (fun hx hy => pair_congr bv_refl (pair_congr hx hy))
    intro a b
    obtain ⟨t, ht⟩ := ZFSet.mem_range.mp a.property
    obtain ⟨s, hs⟩ := ZFSet.mem_range.mp b.property
    rw [← ht, ← hs]
    exact subst_congr_mem_left' (pair_congr bv_refl (pair_congr (termName_code t) (termName_code s)))
      (termName_mem_catalogue (.mul t s))

theorem formula_catalogue_constructor : (⊤ : β) ≤ formulaConstructor
    (name Scotts.Arithmetic.TermEvaluation.allTermCodes) (name Scotts.Arithmetic.Satisfaction.allFormulaCodes) := by
  refine le_inf (formulaName_mem_catalogue .falsum) (le_inf ?_ (le_inf ?_ ?_))
  · apply binary_name_closed _ _ _ (binaryB 6) (fun hx hy => pair_congr bv_refl (pair_congr hx hy))
    intro a b
    obtain ⟨t, ht⟩ := ZFSet.mem_range.mp a.property
    obtain ⟨s, hs⟩ := ZFSet.mem_range.mp b.property
    rw [← ht, ← hs]
    exact subst_congr_mem_left' (pair_congr bv_refl (pair_congr (termName_code t) (termName_code s)))
      (formulaName_mem_catalogue (.equal t s))
  · apply binary_name_closed _ _ _ (binaryB 7) (fun hx hy => pair_congr bv_refl (pair_congr hx hy))
    intro a b
    obtain ⟨p, hp⟩ := ZFSet.mem_range.mp a.property
    obtain ⟨q, hq⟩ := ZFSet.mem_range.mp b.property
    rw [← hp, ← hq]
    exact subst_congr_mem_left' (pair_congr bv_refl (pair_congr (formulaName_code p) (formulaName_code q)))
      (formulaName_mem_catalogue (.imp p q))
  · apply le_iInf; intro x; rw [← deduction]
    apply le_of_locally_le; intro Γ hΓ hle
    obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_name Scotts.Arithmetic.Satisfaction.allFormulaCodes x hΓ
      (hle.trans inf_le_right)
    obtain ⟨p, hp⟩ := ZFSet.mem_range.mp a.property
    rw [← hp] at ha
    have he := bv_trans ha (le_top.trans (bv_symm (formulaName_code p)))
    exact ⟨Δ, hΔ, hΔΓ, subst_congr_mem_left' (bv_symm (pair_congr bv_refl he))
      (le_top.trans (formulaName_mem_catalogue (.all p)))⟩

theorem formulaCodeValue_eq_catalogue (p : bSet β) :
    formulaCodeValue p = p ∈ᴮ name Scotts.Arithmetic.Satisfaction.allFormulaCodes := by
  apply le_antisymm
  · exact (le_inf ((iInf_le _ (name Scotts.Arithmetic.TermEvaluation.allTermCodes)).trans
      (iInf_le _ (name Scotts.Arithmetic.Satisfaction.allFormulaCodes)))
      (le_top.trans (le_inf term_catalogue_constructor formula_catalogue_constructor))).trans bv_imp_elim
  · apply le_iInf; intro T
    apply le_iInf; intro F; rw [← deduction]
    apply le_of_locally_le; intro Γ hΓ hle
    obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_name Scotts.Arithmetic.Satisfaction.allFormulaCodes p hΓ
      (hle.trans inf_le_left)
    obtain ⟨q, hq⟩ := ZFSet.mem_range.mp a.property
    rw [← hq] at ha
    exact ⟨Δ, hΔ, hΔΓ, subst_congr_mem_left' (bv_symm (bv_trans ha
      (le_top.trans (bv_symm (formulaName_code q)))))
      ((hΔΓ.trans (hle.trans inf_le_right)).trans (formula_mem_constructor T F q))⟩

theorem exists_local_formula (p : bSet β) {Γ : β} (hΓ : ⊥ < Γ) (hp : Γ ≤ formulaCodeValue p) :
    ∃ (q : FormulaTree) (Δ : β), ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ p =ᴮ formulaName q := by
  obtain ⟨a, Δ, hΔ, hΔΓ, ha⟩ := exists_local_name Scotts.Arithmetic.Satisfaction.allFormulaCodes p hΓ
    (hp.trans_eq (formulaCodeValue_eq_catalogue p))
  obtain ⟨q, hq⟩ := ZFSet.mem_range.mp a.property
  rw [← hq] at ha
  exact ⟨q, Δ, hΔ, hΔΓ, bv_trans ha (le_top.trans (bv_symm (formulaName_code q)))⟩

section Formula

open Fol Erdos501.FOL Scotts.Arithmetic.TermEvaluation Scotts.Arithmetic.SyntaxRecognition
open Scotts.Arithmetic.Satisfaction

set_option backward.isDefEq.respectTransparency false

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem termConstructorFormula_realize (T : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons T .nil)
      (tr Scotts.Arithmetic.TermEvaluation.constructorClosedFormula) .nil = termConstructor T := by
  simp only [constructorClosedFormula, Scotts.Arithmetic.TermEvaluation.constructorClosedF,
    varT', zeroT, oneT, addT, mulT, andsF, allIn, allF, andF, impF, memF,
    varT, pairT, omT, empT, powT, Scotts.FOL.Satisfaction.tagT,
    tr_inf, tr, trT, FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall]
  rfl

private theorem context_surjective {α : Type*} {n : ℕ} (v : DVec α n) :
    ∃ xs : Fin n → α, dvecOfCtx xs = v := by
  induction v with
  | nil => exact ⟨Fin.elim0, rfl⟩
  | @cons n x v ih => obtain ⟨xs, rfl⟩ := ih; exact ⟨Fin.snoc xs x, dvecOfCtx_snoc xs x⟩

private theorem termConstructorPredicate_realize {n : ℕ} (t : Tm) (v : DVec (bSet β) n) :
    boolean_realize_bounded_formula (S := V β) v
      (tr (termConstructorClosedF t n)) .nil =
        termConstructor (boolean_realize_bounded_term (S := V β) v (trT (t n)) .nil) := by
  obtain ⟨xs, rfl⟩ := context_surjective v
  rw [termConstructorClosedF, BooleanComposition.predicateF_one_realize]
  exact termConstructorFormula_realize _

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem formulaCodeFormula_realize (p : bSet β) :
    boolean_realize_bounded_formula (S := V β) (.cons p .nil)
      (tr formulaCodeFormula) .nil = formulaCodeValue p := by
  simp only [formulaCodeFormula, formulaCodeF, allF, impF, andF, tr_all, tr_imp, tr_inf,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula,
    termConstructorPredicate_realize]
  simp only [Scotts.Arithmetic.SyntaxRecognition.constructorClosedF, botT, equalT, impT, allT,
    andsF, allIn, allF, andF, impF, memF, varT, pairT, empT, powT, Scotts.FOL.Satisfaction.tagT,
    tr_inf, tr, trT, FirstOrder.Language.Relations.boundedFormula₂,
    FirstOrder.Language.Relations.boundedFormula,
    Nat.reduceAdd, Nat.reduceSub, Nat.reduceLT, dif_pos, Matrix.cons_val_zero, Matrix.cons_val_one,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_mem',
    boolean_realize_bounded_formula, boolean_realize_bounded_term, DVec.nth, V_forall]
  rfl

end Formula
end Scotts.Forcing.ArithmeticSyntaxGrounding
end Mod_Scotts_Forcing_ArithmeticSyntaxGrounding

section Mod_Scotts_Forcing_BooleanArithmeticCodeCongruence
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Changing the five actual set names of an arithmetic presentation by local
Boolean equality preserves its recursively defined truth. The bridge uses the
proved literal certificate formulas and the genuine first-order congruence
theorem. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanArithmeticCodeCongruence

set_option backward.isDefEq.respectTransparency false

open BooleanArithmeticTruth ArithmeticCheckSets AssignmentLocalization
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

structure EqualFields (Γ : β) (C D : Code β) : Prop where
  domain : Γ ≤ C.domain =ᴮ D.domain
  zero : Γ ≤ C.zero =ᴮ D.zero
  one : Γ ≤ C.one =ᴮ D.one
  add : Γ ≤ C.add =ᴮ D.add
  mul : Γ ≤ C.mul =ᴮ D.mul

theorem formula_restricted {n} (φ : bounded_formula L_ZFC n) (v w : DVec (bSet β) n)
    {Γ : β} (h : ∀ i : Fin n, Γ ≤ v.nth i.val i.isLt =ᴮ w.nth i.val i.isLt) :
    Γ ⊓ boolean_realize_bounded_formula (S := V β) v φ .nil =
      Γ ⊓ boolean_realize_bounded_formula (S := V β) w φ .nil := by
  apply le_antisymm
  · apply le_inf inf_le_left
    exact (inf_le_inf_right _ (le_iInf h)).trans
      (boolean_realize_bounded_formula_congr (S := V β) inferInstance v w φ .nil)
  · apply le_inf inf_le_left
    exact (inf_le_inf_right _ (le_iInf (fun i => bv_symm (h i)))).trans
      (boolean_realize_bounded_formula_congr (S := V β) inferInstance w v φ .nil)

theorem term_equalFields (C D : Code β) (t : TermTree) {n}
    (v : Fin n → bSet β) (z : bSet β) {Γ : β} (h : EqualFields Γ C D)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) (hz : Γ ≤ z ∈ᴮ C.domain) :
    Γ ⊓ termValue C t v z = Γ ⊓ termValue D t v z := by
  have hv' (i) : Γ ≤ v i ∈ᴮ D.domain := subst_congr_mem_right' h.domain (hv i)
  have hz' : Γ ≤ z ∈ᴮ D.domain := subst_congr_mem_right' h.domain hz
  rw [← BooleanArithmeticTermConstruction.evaluationFormula_eq_termValue C t v z hv hz,
    ← BooleanArithmeticTermConstruction.evaluationFormula_eq_termValue D t v z hv' hz']
  apply formula_restricted
  intro i
  fin_cases i
  · exact bv_refl
  · exact bv_refl
  · exact bv_refl
  · exact bv_refl
  · exact h.mul
  · exact h.add
  · exact h.one
  · exact h.zero
  · exact h.domain

theorem formula_equalFields (C D : Code β) (p : FormulaTree) {n}
    (v : Fin n → bSet β) {Γ : β} (h : EqualFields Γ C D)
    (hv : ∀ i, Γ ≤ v i ∈ᴮ C.domain) :
    Γ ⊓ formulaTruth C p v = Γ ⊓ formulaTruth D p v := by
  have hv' (i) : Γ ≤ v i ∈ᴮ D.domain := subst_congr_mem_right' h.domain (hv i)
  rw [← BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth C p v hv,
    ← BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth D p v hv']
  apply formula_restricted
  intro i
  fin_cases i
  · exact bv_refl
  · exact bv_refl
  · exact bv_refl
  · exact h.mul
  · exact h.add
  · exact h.one
  · exact h.zero
  · exact h.domain

end Scotts.Forcing.BooleanArithmeticCodeCongruence
end Mod_Scotts_Forcing_BooleanArithmeticCodeCongruence

section Mod_Scotts_Forcing_InternalLos
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Łoś's theorem for the actual internal ultrapower of natural arithmetic.
Both the quantified witnesses and the ultrafilter are internal set names.
The final theorem uses the original literal satisfaction formula. -/

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.InternalLos

open ArithmeticOperations InternalUltrapowerRelations InternalUltrapowerCode InternalUltrapowerTerms
open InternalUltrapowerCoordinates InternalUltrapowerTruthSets InternalUltrafilterLogic
open BooleanArithmeticTruth BooleanArithmeticCongruence ArithmeticFormulaSoundness
open Scotts.Arithmetic.SyntaxTrees
variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem class_snoc (U : bSet β) {n : ℕ} (v : Fin n → bSet β) (f : bSet β) :
    (fun i : Fin (n + 1) => className U (Fin.snoc (α := fun _ => bSet β) v f i)) = Fin.snoc (fun i => className U (v i)) (className U f) := by
  funext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp only [Fin.snoc_last, Fin.snoc_castSucc]

theorem snoc_functions {n : ℕ} {v : Fin n → bSet β} {f : bSet β} {Γ : β}
    (hv : ∀ i, Γ ≤ is_function omega omega (v i)) (hf : Γ ≤ is_function omega omega f) :
    ∀ i, Γ ≤ is_function omega omega (Fin.snoc (α := fun _ => bSet β) v f i) := by
  intro i; refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa only [Fin.snoc_last] using hf
  · simpa only [Fin.snoc_castSucc] using hv j

/-- Full internal Łoś, including quantification over every member of the actual
quotient domain, with arbitrary internal parameter sequences. -/
theorem los (U : bSet β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hv : ∀ i, Γ ≤ is_function omega omega (v i)) :
    Γ ⊓ formulaTruth (ultrapower U) p (fun i => className U (v i)) =
      Γ ⊓ (formulaSet p v ∈ᴮ U) := by
  induction p generalizing n v Γ with
  | falsum =>
    apply le_antisymm
    · simp only [formulaTruth, inf_bot_eq, bot_le]
    · change Γ ⊓ (formulaSet .falsum v ∈ᴮ U) ≤ Γ ⊓ ⊥
      rw [inf_bot_eq]
      exact bv_absurd _ (subst_congr_mem_left' (le_top.trans (falsum_formulaSet v)) inf_le_right)
        (inf_le_left.trans (InternalUltrafilter.empty_not_mem hU))
  | equal t s =>
    exact (atomic_los U t s v hU hv).trans (restricted_mem_congr (atomic_formulaSet v hv)).symm
  | imp p q ihp ihq =>
    exact (restricted_imp (ihp v hU hv) (ihq v hU hv)).trans
      ((implication_value hU (le_top.trans (formulaSet_subset p v))
        (le_top.trans (formulaSet_subset q v))).symm.trans
          (restricted_mem_congr (le_top.trans (imp_formulaSet p q v))).symm)
  | all p ih =>
    apply le_antisymm
    · obtain ⟨f, hf, hw⟩ := all_witness p v
      have hinst : Γ ⊓ formulaTruth (ultrapower U) (.all p) (fun i => className U (v i)) ≤
          formulaTruth (ultrapower U) p (fun i => className U (Fin.snoc (α := fun _ => bSet β) v f i)) := by
        rw [class_snoc]
        exact (le_inf (inf_le_right.trans (iInf_le _ (className U f)))
          (le_top.trans (class_mem_quotient hf))).trans bv_imp_elim
      have hmem := ((le_inf inf_le_left hinst).trans_eq
        (ih (Fin.snoc v f) hU (snoc_functions hv (le_top.trans hf)))).trans inf_le_right
      have he : (⊤ : β) ≤ formulaSet p (Fin.snoc v f) =ᴮ formulaSet (.all p) v :=
        truthName_congr (fun m => by rw [hw m])
      exact le_inf inf_le_left (subst_congr_mem_left' (le_top.trans he) hmem)
    · apply le_inf inf_le_left
      apply le_iInf; intro x; rw [← deduction]
      let Δ := (Γ ⊓ (formulaSet (.all p) v ∈ᴮ U)) ⊓ (x ∈ᴮ quotientDomain U)
      have hΔΓ : Δ ≤ Γ := inf_le_left.trans inf_le_left
      obtain ⟨f, hf, hx⟩ := quotient_representative
        (show Δ ≤ x ∈ᴮ quotientDomain U from inf_le_right)
      have hff := mem_functions_iff.mp hf
      have hsmall : Δ ≤ formulaSet p (Fin.snoc v f) ∈ᴮ U :=
        InternalFreeFilters.upward_of_free (hΔΓ.trans (hU.trans inf_le_left))
          (inf_le_left.trans inf_le_right) (le_top.trans (formulaSet_subset p _))
          (all_subset_instance p v hff)
      have hchild : Δ ≤ formulaTruth (ultrapower U) p (fun i => className U (Fin.snoc (α := fun _ => bSet β) v f i)) :=
        ((le_inf le_rfl hsmall).trans_eq
          (ih (Fin.snoc v f) (hΔΓ.trans hU) (snoc_functions (fun i => hΔΓ.trans (hv i)) hff)).symm).trans inf_le_right
      rw [class_snoc] at hchild
      have he := formula_congr (ultrapower U) p
        (Fin.snoc (fun i => className U (v i)) (className U f))
        (Fin.snoc (fun i => className U (v i)) x) (Γ := Δ) (by
          intro i; refine Fin.lastCases ?_ (fun j => ?_) i
          · simpa only [Fin.snoc_last] using bv_symm hx
          · simp only [Fin.snoc_castSucc]; exact bv_refl)
      exact ((le_inf le_rfl hchild).trans_eq he).trans inf_le_right

open ArithmeticCheckSets FiniteCheck TupleAssignments AssignmentLocalization

/-- The actual first-order satisfaction formula satisfies Łoś for the new
internal quotient structure, rather than merely for checked ground structures. -/
theorem literal_los (U : bSet β) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet β) {Γ : β}
    (hU : Γ ≤ InternalUltrafilter.value U) (hv : ∀ i, Γ ≤ is_function omega omega (v i)) :
    Γ ⊓ Fol.boolean_realize_bounded_formula (S := V β)
      (.cons (tupleGraph (fun i => className U (v i))) (.cons (check (domainP n)) (.cons (name p.code)
        (.cons (ultrapower U).mul (.cons (ultrapower U).add (.cons (ultrapower U).one
          (.cons (ultrapower U).zero (.cons (ultrapower U).domain .nil))))))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Satisfaction.satisfactionFormula) .nil =
      Γ ⊓ (formulaSet p v ∈ᴮ U) :=
  (BooleanArithmeticFormulaConstruction.satisfactionFormula_eq_formulaTruth (ultrapower U) p
    (fun i => className U (v i)) (fun i => class_mem_quotient (hv i))).trans (los U p v hU hv)

end Scotts.Forcing.InternalLos
end Mod_Scotts_Forcing_InternalLos

section Mod_Scotts_Forcing_HereditaryZFBase
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The elementary membership-only axiom sentences in the actual hereditary
Boolean structure.  Pairing, infinity, and the schemes are assembled in the
Cohen specialization, where the required finite-parameter closure is proved. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.HereditaryZFBase

set_option backward.isDefEq.respectTransparency false

open GroundRealHereditary HereditaryBooleanModel PureBooleanSyntax

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem members_hereditary (a : Carrier β) (x : bSet β) :
    x ∈ᴮ a.val ≤ hereditary x := by
  have h := hereditary_transitive a.val x
  simpa only [a.property, top_inf_eq] using h

theorem exists_mem_eq (a : Carrier β) (P : bSet β → β) (hP : B_ext P) :
    (⨆ x : Carrier β, (x.val ∈ᴮ a.val) ⊓ P x.val) =
      ⨆ x : bSet β, (x ∈ᴮ a.val) ⊓ P x := by
  rw [exists_eq _ (B_ext_inf B_ext_mem_left hP)]
  apply iSup_congr; intro x
  apply le_antisymm inf_le_right
  exact le_inf (inf_le_left.trans (members_hereditary a x)) le_rfl

theorem forall_mem_eq (a : Carrier β) (P : bSet β → β) (hP : B_ext P) :
    (⨅ x : Carrier β, imp (x.val ∈ᴮ a.val) (P x.val)) =
      ⨅ x : bSet β, imp (x ∈ᴮ a.val) (P x) := by
  rw [all_eq _ (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := hP))]
  apply le_antisymm
  · apply le_iInf; intro x
    rw [← _root_.deduction]
    have hh : (⨅ y : bSet β, imp (hereditary y) (imp (y ∈ᴮ a.val) (P y))) ⊓
        (x ∈ᴮ a.val) ≤ imp (x ∈ᴮ a.val) (P x) :=
      (le_inf (inf_le_left.trans (iInf_le _ x))
        (inf_le_right.trans (members_hereditary a x))).trans bv_imp_elim
    exact (le_inf hh inf_le_right).trans bv_imp_elim
  · apply le_iInf; intro x
    rw [← _root_.deduction]
    exact inf_le_left.trans (iInf_le _ x)

theorem subset_eq (a b : Carrier β) :
    (⨅ x : Carrier β, imp (x.val ∈ᴮ a.val) (x.val ∈ᴮ b.val)) = a.val ⊆ᴮ b.val := by
  rw [forall_mem_eq a _ B_ext_mem_left, subset_unfold']

theorem truth_empty : (⊤ : β) ≤ truth PureZFTheory.empty Fin.elim0 := by
  simp only [PureZFTheory.empty, PureZFTheory.isEmpty, truth_ex, truth_neg, truth,
    Fin.cons_zero, Fin.cons_one]
  apply le_iSup_of_le HereditaryBooleanModel.empty
  apply le_iInf; intro x
  exact empty_spec

theorem truth_extensionality : (⊤ : β) ≤ truth PureZFTheory.extensionality Fin.elim0 := by
  simp only [PureZFTheory.extensionality, truth, truth_iff, Fin.cons_zero, Fin.cons_one]
  apply le_iInf; intro a
  apply le_iInf; intro b
  rw [← _root_.deduction, top_inf_eq]
  change (⨅ x : Carrier β, (x.val ∈ᴮ b.val ⇔ x.val ∈ᴮ a.val)) ≤ b.val =ᴮ a.val
  have hP : B_ext (fun x : bSet β => (x ∈ᴮ b.val ⇔ x ∈ᴮ a.val)) :=
    B_ext_inf (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := B_ext_mem_left))
      (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := B_ext_mem_left))
  rw [all_eq _ hP]
  have h := HereditaryBasicAxioms.extensionality b.val a.val
  simpa only [a.property, b.property, inf_top_eq, top_inf_eq] using h

noncomputable def union (a : Carrier β) : Carrier β :=
  ⟨bv_union a.val, le_antisymm le_top (a.property.ge.trans (HereditaryAxioms.hereditary_union a.val))⟩

theorem mem_union (a x : Carrier β) :
    x.val ∈ᴮ (union a).val = ⨆ y : Carrier β, (y.val ∈ᴮ a.val) ⊓ (x.val ∈ᴮ y.val) := by
  rw [exists_mem_eq a _ B_ext_mem_right]
  exact le_antisymm ((bv_union_spec_split _ _).mp le_rfl) ((bv_union_spec_split _ _).mpr le_rfl)

theorem truth_union : (⊤ : β) ≤ truth PureZFTheory.union Fin.elim0 := by
  simp only [PureZFTheory.union, truth, truth_ex, truth_iff, truth_conj,
    Fin.cons_zero, Fin.cons_one]
  apply le_iInf; intro a
  apply le_iSup_of_le (union a)
  apply le_iInf; intro x
  change (⊤ : β) ≤ (x.val ∈ᴮ (union a).val ⇔ ⨆ y : Carrier β,
    (y.val ∈ᴮ a.val) ⊓ (x.val ∈ᴮ y.val))
  rw [mem_union]
  simp only [_root_.biimp, ba_imp_self, inf_top_eq, le_top]

noncomputable def powerset (a : Carrier β) : Carrier β :=
  ⟨HereditaryAxioms.internalPowerset a.val, le_antisymm le_top
    (a.property.ge.trans (HereditaryAxioms.hereditary_internalPowerset a.val))⟩

theorem mem_powerset (a x : Carrier β) :
    x.val ∈ᴮ (powerset a).val = x.val ⊆ᴮ a.val := by
  change x.val ∈ᴮ HereditaryAxioms.internalPowerset a.val = _
  rw [HereditaryAxioms.mem_internalPowerset, x.property, inf_top_eq]

theorem truth_powerset : (⊤ : β) ≤ truth PureZFTheory.powerset Fin.elim0 := by
  simp only [PureZFTheory.powerset, truth, truth_ex, truth_iff,
    Fin.cons_zero, Fin.cons_one]
  apply le_iInf; intro a
  apply le_iSup_of_le (powerset a)
  apply le_iInf; intro x
  change (⊤ : β) ≤ (x.val ∈ᴮ (powerset a).val ⇔
    ⨅ y : Carrier β, imp (y.val ∈ᴮ x.val) (y.val ∈ᴮ a.val))
  rw [mem_powerset, subset_eq]
  simp only [_root_.biimp, ba_imp_self, inf_top_eq, le_top]

theorem truth_foundation : (⊤ : β) ≤ truth PureZFTheory.foundation Fin.elim0 := by
  simp only [PureZFTheory.foundation, truth, truth_ex, truth_conj, truth_neg,
    Fin.cons_zero, Fin.cons_one]
  apply le_iInf; intro a
  rw [← _root_.deduction, top_inf_eq]
  change (⨆ x : Carrier β, x.val ∈ᴮ a.val) ≤ ⨆ x : Carrier β,
    (x.val ∈ᴮ a.val) ⊓ ⨅ y : Carrier β, imp (y.val ∈ᴮ a.val) (y.val ∈ᴮ x.val)ᶜ
  let P : bSet β → β := fun x => (x ∈ᴮ a.val) ⊓
    ⨅ y : bSet β, imp (hereditary y ⊓ (y ∈ᴮ a.val)) (y ∈ᴮ x)ᶜ
  have hP : B_ext P := B_ext_inf B_ext_mem_left (B_ext_iInf (h := fun y =>
    B_ext_imp (h₁ := B_ext_const) (h₂ := B_ext_neg (h := B_ext_mem_right))))
  have hr : (⨆ x : Carrier β, (x.val ∈ᴮ a.val) ⊓
      ⨅ y : Carrier β, imp (y.val ∈ᴮ a.val) (y.val ∈ᴮ x.val)ᶜ) =
      ⨆ x : bSet β, hereditary x ⊓ P x := by
    rw [← exists_eq P hP]
    apply iSup_congr; intro x
    congr 1
    rw [all_eq _ (B_ext_imp (h₁ := B_ext_mem_left) (h₂ := B_ext_neg (h := B_ext_mem_left)))]
    apply iInf_congr; intro y
    simp only [imp, compl_inf, sup_assoc]
  rw [hr]
  apply le_trans _ (HereditaryBasicAxioms.foundation_axiom a.val)
  rw [a.property, top_inf_eq]
  apply nonempty_iff_exists_mem.mpr
  apply iSup_le; intro x
  exact le_iSup (fun x : bSet β => x ∈ᴮ a.val) x.val

end Scotts.Forcing.HereditaryZFBase
end Mod_Scotts_Forcing_HereditaryZFBase

section Mod_Scotts_Cohen_BooleanCategoryReading
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Computing Boolean category nullity from an actual all-generic open
reading. The input relation is extensional on names; its open coefficients
belong to an actual countably supported base homomorphism. The proof uses
fresh coordinate reals, also fresh from each proposed countercondition.
Thus it treats the Boolean existential over bases, not only top-valued cases. -/

namespace Scotts.Cohen

open Set bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {α β : Type} [NontrivialCompleteBooleanAlgebra α]
  [NontrivialCompleteBooleanAlgebra β]

/-- Top-generic test names suffice for an extensional relation when one such
real exists: mix with that real on the complement of local genericity. -/
theorem le_nullOverValue_of_top_tests (j : CompleteLatticeHom α β)
    (E : bSet β → β) (hE : B_ext E) (c : bSet β)
    (hc : (⊤ : β) ≤ c ⊆ᴮ omega) (hcg : MeetsBaseDenseNames j c)
    (Γ : β) (h : ∀ r : bSet β, (⊤ : β) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames j r → Γ ≤ (E r)ᶜ) :
    Γ ≤ nullOverValue j E := by
  apply (le_nullOverValue_iff j E Γ).mpr
  intro r
  let δ := (r ⊆ᴮ omega) ⊓ baseGenericValue j r
  let r' := two_term_mixture δ δᶜ inf_compl_eq_bot r c
  have hmix := mixing_lemma_two_term δ δᶜ inf_compl_eq_bot r c
  have hr' : (⊤ : β) ≤ r' ⊆ᴮ omega := by
    rw [← sup_compl_eq_top (x := δ)]
    exact sup_le
      ((le_inf (bv_symm hmix.1) inf_le_left).trans (B_ext_subset_left r r'))
      ((le_inf (bv_symm hmix.2) (le_top.trans hc)).trans (B_ext_subset_left c r'))
  have hg' : MeetsBaseDenseNames j r' := by
    apply (baseGenericValue_top_iff j r').mp
    rw [← sup_compl_eq_top (x := δ)]
    exact sup_le
      ((le_inf (bv_symm hmix.1) inf_le_right).trans (baseGenericValue_ext j r r'))
      ((le_inf (bv_symm hmix.2) (le_top.trans ((baseGenericValue_top_iff j c).mpr hcg))).trans
        (baseGenericValue_ext j c r'))
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have heq := ext_inf_eq_of_eq hE r' r δ hmix.1
  change (Γ ⊓ δ) ⊓ E r ≤ ⊥
  rw [inf_assoc, ← heq]
  exact (inf_le_inf (h r' hr' hg') inf_le_right).trans_eq compl_inf_eq_bot

variable {I : Type}

theorem baseGenericValue_le_supportedHom (j : CompleteLatticeHom α (Algebra I))
    (s : Set I) (hs : ∀ a, Supports s (j a).val) (r : bSet (Algebra I)) :
    baseGenericValue (coordinateHom s) r ≤ baseGenericValue j r := by
  let e := supportedHom s j hs
  have he : (coordinateHom s).comp e = j := by
    apply CompleteLatticeHom.ext
    intro a
    exact coordinateEmbed_supportedHom s j hs a
  rw [← he]
  exact baseGenericValue_comp_le e (coordinateHom s) r

/-- A countably supported base open reading computes the full category
nullity value. Every base in the existential is accounted for. -/
theorem categoryNullValue_eq_compl_of_reading [Uncountable I]
    (j : CompleteLatticeHom α (Algebra I)) (s : Set I) (hs : s.Countable)
    (hj : ∀ a, Supports s (j a).val) (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (d : Condition ℕ → α)
    (hread : ∀ r : bSet (Algebra I), (⊤ : Algebra I) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames j r → E r = ⨆ q, j (d q) ⊓ bitPattern (nameBits r) q) :
    categoryNullValue E = (⨆ q, j (d q))ᶜ := by
  classical
  let A := ⨆ q, j (d q)
  apply le_antisymm
  · apply iSup_le
    intro t
    let Γ := nullOverValue (coordinateHom t.val) E
    obtain ⟨u, hu, hΓ⟩ := exists_countable_support Γ
    obtain ⟨e, he, hreal, _⟩ := exists_fresh_coordinateReal ((s ∪ t.val) ∪ u)
      ((hs.union t.property).union hu)
    have hgs : MeetsBaseDenseNames (coordinateHom s) (coordinateReal e) :=
      relativeGenericOver_coordinateReal s e (fun n hn => he n (Or.inl (Or.inl hn)))
    have hgj : MeetsBaseDenseNames j (coordinateReal e) :=
      (baseGenericValue_top_iff _ _).mp
        (((baseGenericValue_top_iff _ _).mpr hgs).trans (baseGenericValue_le_supportedHom j s hj _))
    have hgt : (⊤ : Algebra I) ≤ baseGenericValue (coordinateHom t.val) (coordinateReal e) :=
      (baseGenericValue_top_iff _ _).mpr
        (relativeGenericOver_coordinateReal t.val e (fun n hn => he n (Or.inl (Or.inr hn))))
    have havoid : Γ ≤ (E (coordinateReal e))ᶜ :=
      (le_inf le_rfl (le_top.trans (le_inf hreal hgt))).trans
        ((le_nullOverValue_iff (coordinateHom t.val) E Γ).mp le_rfl _)
    have hzero : ∀ q : Condition ℕ, Γ ⊓ j (d q) ≤ ⊥ := by
      intro q
      by_contra hpos
      have hpositive : ⊥ < Γ ⊓ j (d q) := bot_lt_iff_ne_bot.mpr (fun hz => hpos hz.le)
      have hpat : bitPattern (nameBits (coordinateReal e)) q = coordinateRealHom e q.value := by
        rw [← patternValue_eq_bitPattern]
        exact patternValue_of_hom_bits (coordinateRealHom e) (coordinateReal e)
          (fun n => by rw [coordinateReal, nameBits_realName, coordinateRealHom_coordinateBit]) q
      have hp : ⊥ < coordinateRealHom e q.value := by
        apply bot_lt_iff_ne_bot.mpr
        intro hz
        exact (ne_of_gt q.value_pos) ((coordinateRealHom_injective e)
          (hz.trans (map_bot (coordinateRealHom e)).symm))
      have hdisj : Disjoint (u ∪ s) (Set.range e) := by
        apply Set.disjoint_left.mpr
        rintro i hi ⟨n, rfl⟩
        rcases hi with hi | hi
        · exact he n (Or.inr hi)
        · exact he n (Or.inl (Or.inl hi))
      have hprod := supported_inf_pos hdisj
        ((hΓ.mono Set.subset_union_left).inter ((hj (d q)).mono Set.subset_union_right))
        (coordinateProjection_preimage_supported _ _) hpositive hp
      have hinside : (Γ ⊓ j (d q)) ⊓ coordinateRealHom e q.value ≤ E (coordinateReal e) := by
        rw [hread _ hreal hgj]
        apply le_iSup_of_le q
        rw [hpat]
        exact le_inf (inf_le_left.trans inf_le_right) inf_le_right
      exact not_le_of_gt hprod
        ((le_inf ((inf_le_left.trans inf_le_left).trans havoid) hinside).trans_eq compl_inf_eq_bot)
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    rw [inf_iSup_eq]
    exact iSup_le hzero
  · obtain ⟨e, he, hreal, _⟩ := exists_fresh_coordinateReal s hs
    apply le_trans _ (nullOverValue_le_categoryNullValue s hs E)
    apply le_nullOverValue_of_top_tests (coordinateHom s) E hE (coordinateReal e) hreal
      (relativeGenericOver_coordinateReal s e he)
    intro r hr hg
    have hgj : MeetsBaseDenseNames j r := (baseGenericValue_top_iff j r).mp
      (((baseGenericValue_top_iff _ _).mpr hg).trans (baseGenericValue_le_supportedHom j s hj r))
    apply compl_le_compl
    rw [hread r hr hgj]
    exact iSup_le fun q => inf_le_left.trans (le_iSup (fun q => j (d q)) q)

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanCategoryReading

section Mod_Scotts_Cohen_ProductAllGenericTruth
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Uniform truth readings over the enlarged product base

The joint map of the entire left factor, the retained right coordinates, and
an arbitrary base-generic real is a genuine complete Boolean homomorphism.
Dense local relative automorphisms transfer full expanded-language truth.
Only the reference truth value's membership in the chosen product factor is
an explicit reading premise; no elementarity of an arbitrary homomorphism or
descent of arbitrary-rank parameters into that factor is assumed.
-/

namespace Scotts.Cohen.ProductAllGenericTruth

set_option backward.isDefEq.respectTransparency false

open Set bSet Fol Flypitch Flypitch.RegularOpens Scotts.Forcing
open ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open GroundStructure OpenReading
open scoped Flypitch

variable {I X : Type} [Uncountable I] [TopologicalSpace X] [Nonempty X]

theorem truth_transfer {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable)
    (j : CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set I)))
    (hj : ∀ a : RegularOpens X, j (leftHom a) = leftHom a)
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (x : bSet (ProductAlgebra.Algebra X (Set S)))
    (w : DVec (bSet (ProductAlgebra.Algebra X (Set I))) n)
    (hw : ∀ σ : leftFixer X (Set I),
      (∀ b : Scotts.Cohen.Algebra S,
        j (rightHom b) = rightHom (coordinateHom S b) →
        σ.val (rightHom (coordinateHom S b)) = rightHom (coordinateHom S b)) →
      ∀ i : Fin n, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤
        mapName σ.val (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : realize φ (.cons (homName (embedding S) x) w) = embedding S b) :
    realize φ (.cons (homName j x) w) = j b := by
  apply eq_of_dense_local_agreement
  intro Γ hΓ
  obtain ⟨q, σ, hq, hqΓ, hlocal, hcommon⟩ :=
    ProductLocalConjugacy.exists_local_conjugacy hD S hS j hj Γ hΓ
  have hn := mapName_homName_eq_of_local_agreement σ.val (embedding S) j q hlocal x
  have henv : ∀ i : Fin (n + 1),
      q ≤ (DVec.map (mapName σ.val) (.cons (homName (embedding S) x) w)).nth i.val i.isLt =ᴮ
        (DVec.cons (homName j x) w).nth i.val i.isLt := by
    intro ⟨i, hi⟩
    cases i with
    | zero => exact hn
    | succ i =>
        change q ≤ (DVec.map (mapName σ.val) w).nth i (by omega) =ᴮ w.nth i (by omega)
        rw [DVec.map_nth]
        exact le_top.trans (hw σ hcommon ⟨i, by omega⟩)
  refine ⟨q, hq, hqΓ, ?_⟩
  calc
    q ⊓ realize φ (.cons (homName j x) w) =
        q ⊓ realize φ (DVec.map (mapName σ.val) (.cons (homName (embedding S) x) w)) :=
      (realize_congr_below φ _ _ q henv).symm
    _ = q ⊓ σ.val (realize φ (.cons (homName (embedding S) x) w)) := by rw [realize_covariance]
    _ = q ⊓ σ.val (embedding S b) := by rw [hb]
    _ = q ⊓ j b := hlocal b

omit [Uncountable I] in
noncomputable def baseHom (S : Set I) (t : Set S) :
    CompleteLatticeHom (ProductAlgebra.Algebra X (Set t)) (ProductAlgebra.Algebra X (Set I)) :=
  (embedding S).comp (embedding t)

omit [Uncountable I] in
noncomputable def realHom {S : Set I} (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t}) :
    CompleteLatticeHom (Scotts.Cohen.Algebra ℕ) (ProductAlgebra.Algebra X (Set S)) :=
  rightHom.comp (complementCohenHom t ρ)

omit [Uncountable I] in
noncomputable def jointHom (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r) :
    CompleteLatticeHom (ProductAlgebra.Algebra X (Set S)) (ProductAlgebra.Algebra X (Set I)) :=
  productReadingHom (embedding t) (realHom t ρ)
    (ProductFreshGenerics.rectanglePresentation t ρ) (baseHom S t) (nameBits r)
    (MeetsBaseDenseNames.meets_coefficients _ r hr)

omit [Uncountable I] in
theorem jointHom_apply (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r)
    (b : ProductAlgebra.Algebra X (Set S)) :
    jointHom S t ρ r hr b = productReading (embedding t) (realHom t ρ)
      (baseHom S t) (nameBits r) b := rfl

omit [Uncountable I] in
theorem jointHom_base (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r)
    (a : ProductAlgebra.Algebra X (Set t)) :
    jointHom S t ρ r hr (embedding t a) = baseHom S t a := by
  rw [jointHom_apply]
  exact productReading_base (embedding (X := X) t) (realHom (X := X) t ρ)
    (ProductFreshGenerics.rectanglePresentation (X := X) t ρ)
    (baseHom (X := X) S t) (nameBits r) a

omit [Uncountable I] in
theorem jointHom_left (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r)
    (a : RegularOpens X) : jointHom S t ρ r hr (leftHom a) = leftHom a := by
  have h := jointHom_base S t ρ r hr (leftHom a)
  simpa only [baseHom, CompleteLatticeHom.comp_apply, embedding_leftHom] using h

omit [Uncountable I] in
theorem jointHom_bit (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r)
    (n : ℕ) : jointHom S t ρ r hr (realHom t ρ (coordinateBit n)) = nameBits r n := by
  rw [jointHom_apply]
  exact productReading_real_bit (embedding (X := X) t) (realHom (X := X) t ρ)
    (ProductFreshGenerics.rectanglePresentation (X := X) t ρ)
    (baseHom (X := X) S t) (nameBits r) n

omit [Uncountable I] in
theorem jointHom_real (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r)
    (hreal : (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega) :
    (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ homName (jointHom S t ρ r hr)
      (realName (fun n => realHom t ρ (coordinateBit n))) =ᴮ r := by
  rw [homName_realName]
  simp only [jointHom_bit]
  exact bv_symm (eq_realName_of_subset_omega hreal)

omit [Uncountable I] in
theorem jointHom_open_reading (S : Set I) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (r : bSet (ProductAlgebra.Algebra X (Set I))) (hr : MeetsBaseDenseNames (baseHom S t) r)
    (b : ProductAlgebra.Algebra X (Set S)) :
    jointHom S t ρ r hr b = openValue
      (homName (baseHom S t) (productOpenName (embedding t) (realHom t ρ) b)) r := by
  rw [jointHom_apply]
  exact (productOpenName_reading (embedding (X := X) t) (realHom (X := X) t ρ)
    (baseHom (X := X) S t) r b).symm

/-- One actual open-code name in the enlarged base reads the full formula
at every real generic over that base. Reference truth in the source factor
is the sole reading premise; the comparison automorphisms are constructed. -/
theorem all_generic_open_reading {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    {n : ℕ} (φ : bounded_formula language (n + 1))
    (w : DVec (bSet (ProductAlgebra.Algebra X (Set I))) n)
    (hw : ∀ σ : leftFixer X (Set I),
      (∀ a : ProductAlgebra.Algebra X (Set t), σ.val (baseHom S t a) = baseHom S t a) →
      ∀ i : Fin n, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤
        mapName σ.val (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt)
    (b : ProductAlgebra.Algebra X (Set S))
    (hb : realize φ (.cons (homName (embedding S)
      (realName (fun n => realHom t ρ (coordinateBit n)))) w) = embedding S b) :
    ∀ r : bSet (ProductAlgebra.Algebra X (Set I)),
      (⊤ : ProductAlgebra.Algebra X (Set I)) ≤ r ⊆ᴮ omega →
      MeetsBaseDenseNames (baseHom S t) r →
      realize φ (.cons r w) = openValue
        (homName (baseHom S t) (productOpenName (embedding t) (realHom t ρ) b)) r := by
  intro r hreal hr
  let j := jointHom S t ρ r hr
  let x : bSet (ProductAlgebra.Algebra X (Set S)) :=
    realName (fun n => realHom t ρ (coordinateBit n))
  have hw' : ∀ σ : leftFixer X (Set I),
      (∀ c : Scotts.Cohen.Algebra S,
        j (rightHom c) = rightHom (coordinateHom S c) →
        σ.val (rightHom (coordinateHom S c)) = rightHom (coordinateHom S c)) →
      ∀ i : Fin n, (⊤ : ProductAlgebra.Algebra X (Set I)) ≤
        mapName σ.val (w.nth i.val i.isLt) =ᴮ w.nth i.val i.isLt := by
    intro σ hcommon
    apply hw σ
    intro a
    have heq := ProductLocalConjugacy.cut_eq_of_factor_agreement
      ((CompleteLatticeHom.OrderIso.toCompleteLatticeHom σ.val).comp (baseHom S t))
      (baseHom S t) ⊤ (fun c => by
        change ⊤ ⊓ σ.val (embedding S (embedding t (leftHom c))) =
          ⊤ ⊓ embedding S (embedding t (leftHom c))
        simp only [embedding_leftHom, top_inf_eq]
        exact σ.property c) (fun c => by
        change ⊤ ⊓ σ.val (embedding S (embedding t (rightHom c))) =
          ⊤ ⊓ embedding S (embedding t (rightHom c))
        simp only [embedding_rightHom, top_inf_eq]
        apply hcommon (coordinateHom t c)
        have hc := jointHom_base S t ρ r hr (rightHom c)
        simpa only [baseHom, CompleteLatticeHom.comp_apply, embedding_rightHom] using hc) a
    change ⊤ ⊓ σ.val (baseHom S t a) = ⊤ ⊓ baseHom S t a at heq
    simpa only [top_inf_eq] using heq
  have ht := truth_transfer hD S hS j (jointHom_left S t ρ r hr) φ x w hw' b hb
  have he := ext_inf_eq_of_eq (realize_first_ext φ w) (homName j x) r ⊤
    (jointHom_real S t ρ r hr hreal)
  simp only [top_inf_eq] at he
  exact he.symm.trans (ht.trans (jointHom_open_reading S t ρ r hr b))

end Scotts.Cohen.ProductAllGenericTruth
end Mod_Scotts_Cohen_ProductAllGenericTruth


