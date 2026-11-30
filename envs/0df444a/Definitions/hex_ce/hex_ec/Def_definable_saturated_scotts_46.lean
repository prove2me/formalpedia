-- Prove2me | Definitions.hex_ce.hex_ec.Def_definable_saturated_scotts_46
-- name    : definable_saturated_scotts_46
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:51:50.060744+00:00
-- url     : https://prove2.me/theorems/ceec0307-5882-5440-920c-0bb5a8d0411f
-- title:
--   Definable saturated arithmetic: forcing and category library (part 46)
-- statement:
--   Part 46 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Forcing.BooleanPrefixComparison, Scotts.Cohen.ProductUniformizationGenericWitnesses, Scotts.Cohen.ProductArithmeticGraphRegularity, Scotts.Cohen.ProductDefinitionCodeFormula, Scotts.Cohen.ProductSupportedComprehension, Scotts.Cohen.ProductUniformizationGraph, Scotts.Forcing.ArithmeticLowerQueriesLocality, Scotts.Forcing.BooleanCommonPosition, ... (9 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_fa.hex_c4.Def_definable_saturated_scotts_45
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
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Pairing
import Mathlib.Data.PFun
import Mathlib.Data.Set.Card
import Mathlib.Data.Set.Countable
import Mathlib.Data.Set.Prod
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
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
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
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

section Mod_Scotts_Forcing_BooleanPrefixComparison
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Localized prefix bounds retain the originally selected standard image.
Agreement and disagreement comparisons are actual Boolean bit relations. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanPrefixComparison

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanPowerTwoPositions BooleanInitialAgreement BooleanPrefixRelation
open BooleanBitAt ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees
open ArithmeticCheckSets ArithmeticTermSoundness ArithmeticFormulaSoundness

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem naturalImage_eq_below {C : Code β} {f : bSet β} {Γ Δ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (hΔ : Δ ≤ Γ) (n : ℕ) :
    Δ ≤ naturalImage C f (hΔ.trans hf) n =ᴮ naturalImage C f hf n :=
  eq_of_is_function_of_eq
    (((hΔ.trans hf).trans inf_le_left).trans (AssignmentLocalization.assignmentValue_le_is_function _ _ _))
    bv_refl (naturalImage_pair C f (hΔ.trans hf) n) (hΔ.trans (naturalImage_pair C f hf n))

theorem relation_position_congr (agree : Bool) (C : Code β) (a b t u : bSet β) {Γ : β}
    (h : Γ ≤ t =ᴮ u) : Γ ⊓ relation agree C a b t = Γ ⊓ relation agree C a b u := by
  have he := formula_congr C (relationTree agree (0 : Fin 3) 1 2) ![a, b, t] ![a, b, u]
    (Γ := Γ) (by intro i; fin_cases i; exact bv_refl; exact bv_refl; exact h)
  rw [relationTree_truth, relationTree_truth] at he
  exact he

/-- Localizing the forcing condition does not change the named standard
elements in the conclusion. This is the form needed for conull domains. -/
theorem exists_prefix_bound_below {C : Code β} {f : bSet β} {Γ Δ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (hΔ : Δ ≤ Γ) (agree : Bool)
    (a b : bSet β) (ha : Δ ≤ a ∈ᴮ C.domain) (hb : Δ ≤ b ∈ᴮ C.domain) (n : ℕ)
    (hstd : ∀ k, n < k → Δ ≤ relation agree C a b (naturalImage C f hf (2 ^ k))) :
    ∃ H : bSet β, Δ ≤ position C (naturalImage C f hf) H ∧
      Δ ≤ prefixValue agree C (naturalImage C f hf (2 ^ n)) H a b := by
  have hs (k : ℕ) (hk : n < k) :
      Δ ≤ relation agree C a b (naturalImage C f (hΔ.trans hf) (2 ^ k)) :=
    ((le_inf le_rfl (hstd k hk)).trans_eq
      (relation_position_congr agree C a b _ _ (naturalImage_eq_below hf hΔ (2 ^ k))).symm).trans inf_le_right
  obtain ⟨H, hH, hp⟩ := exists_prefix_bound (hΔ.trans hf) (hΔ.trans hsat) agree a b ha hb n hs
  have hH' : Δ ≤ position C (naturalImage C f hf) H := by
    apply le_inf (hH.trans inf_le_left)
    apply le_inf (hH.trans (inf_le_right.trans inf_le_left))
    apply le_iInf
    intro k
    have he := formula_congr C (lessAt (0 : Fin 2) 1)
      ![naturalImage C f (hΔ.trans hf) k, H] ![naturalImage C f hf k, H]
      (Γ := Δ) (by intro i; fin_cases i; exact naturalImage_eq_below hf hΔ k; exact bv_refl)
    exact ((le_inf le_rfl (hH.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ k))))).trans_eq he).trans inf_le_right
  refine ⟨H, hH', ?_⟩
  exact ((le_inf le_rfl hp).trans_eq
    (prefix_congr agree C _ H a b _ H a b (naturalImage_eq_below hf hΔ (2 ^ n))
      bv_refl bv_refl bv_refl)).trans inf_le_right

theorem complement_restricted {Γ p q : β} (h : Γ ⊓ p = Γ ⊓ q) :
    Γ ⊓ pᶜ = Γ ⊓ qᶜ := by
  simpa only [imp, sup_bot_eq] using
    restricted_imp h (show Γ ⊓ (⊥ : β) = Γ ⊓ ⊥ from rfl)

/-- Below agreement of the first two Boolean bits, comparison with a third
bit has the same truth value for either one. -/
theorem biimp_comparison_restricted {Γ p q : β} (h : Γ ≤ _root_.biimp p q) (r : β) :
    Γ ⊓ _root_.biimp p r = Γ ⊓ _root_.biimp q r :=
  restricted_and (restricted_imp (restricted_of_biimp h) rfl)
    (restricted_imp rfl (restricted_of_biimp h))

theorem biimp_complement_comparison_restricted {Γ p q : β}
    (h : Γ ≤ _root_.biimp p q) (r : β) :
    Γ ⊓ (_root_.biimp p r)ᶜ = Γ ⊓ (_root_.biimp q r)ᶜ :=
  complement_restricted (biimp_comparison_restricted h r)

theorem agreement_disagreement_eq (p q r : β) :
    _root_.biimp p q ⊓ (_root_.biimp p r)ᶜ =
      _root_.biimp p q ⊓ (_root_.biimp q r)ᶜ :=
  biimp_complement_comparison_restricted le_rfl r

/-- This equality supplies both directions, for agreement or disagreement,
rather than assuming the flipped output bits have classical truth values. -/
theorem relation_comparison_restricted {C : Code β} {a b c t : bSet β} {Γ : β}
    (hab : Γ ≤ relation true C a b t) (agree : Bool) :
    Γ ⊓ relation agree C a c t = Γ ⊓ relation agree C b c t := by
  cases agree
  · exact biimp_complement_comparison_restricted hab (bit C c t)
  · exact biimp_comparison_restricted hab (bit C c t)

theorem relation_disagreement_iff {C : Code β} {a b c t : bSet β} {Γ : β}
    (hab : Γ ≤ relation true C a b t) :
    (Γ ≤ relation false C a c t) ↔ (Γ ≤ relation false C b c t) := by
  have he := relation_comparison_restricted (c := c) hab false
  constructor
  · intro h; exact ((le_inf le_rfl h).trans_eq he).trans inf_le_right
  · intro h; exact ((le_inf le_rfl h).trans_eq he.symm).trans inf_le_right

theorem relation_true_false {C : Code β} {a b c t : bSet β} {Γ : β}
    (hab : Γ ≤ relation true C a b t) (hac : Γ ≤ relation false C a c t) :
    Γ ≤ relation false C b c t := (relation_disagreement_iff hab).mp hac

theorem relation_true_false_absurd {C : Code β} {a b c t : bSet β} {Γ : β}
    (hab : Γ ≤ relation true C a b t) (hac : Γ ≤ relation false C a c t)
    (hbc : Γ ≤ relation true C b c t) : Γ ≤ ⊥ :=
  bv_absurd (_root_.biimp (bit C b t) (bit C c t)) hbc (relation_true_false hab hac)

/-- The two prefix hypotheses force disagreement of the two flipped-output
codes at every common power position between the cutoffs and bounds. -/
theorem prefixes_force_disagreement {C : Code β}
    {cutoffFinite cutoffInfinite Hfinite Hinfinite a b c t : bSet β} {Γ : β}
    (hp : Γ ≤ prefixValue true C cutoffFinite Hfinite a b)
    (hq : Γ ≤ prefixValue false C cutoffInfinite Hinfinite a c)
    (ht : Γ ≤ t ∈ᴮ C.domain) (hpow : Γ ≤ power C t)
    (hcutF : Γ ≤ less C cutoffFinite t) (hcutI : Γ ≤ less C cutoffInfinite t)
    (hboundF : Γ ≤ less C t Hfinite) (hboundI : Γ ≤ less C t Hinfinite) :
    Γ ≤ relation false C b c t :=
  relation_true_false (prefix_elim hp ht hpow hcutF hboundF)
    (prefix_elim hq ht hpow hcutI hboundI)

theorem prefixes_incompatible {C : Code β}
    {cutoffFinite cutoffInfinite Hfinite Hinfinite a b c t : bSet β} {Γ : β}
    (hp : Γ ≤ prefixValue true C cutoffFinite Hfinite a b)
    (hq : Γ ≤ prefixValue false C cutoffInfinite Hinfinite a c)
    (ht : Γ ≤ t ∈ᴮ C.domain) (hpow : Γ ≤ power C t)
    (hcutF : Γ ≤ less C cutoffFinite t) (hcutI : Γ ≤ less C cutoffInfinite t)
    (hboundF : Γ ≤ less C t Hfinite) (hboundI : Γ ≤ less C t Hinfinite)
    (hbits : Γ ≤ _root_.biimp (bit C b t) (bit C c t)) : Γ ≤ ⊥ :=
  bv_absurd (_root_.biimp (bit C b t) (bit C c t)) hbits
    (prefixes_force_disagreement hp hq ht hpow hcutF hcutI hboundF hboundI)

theorem prefixes_incompatible_of_equal_bits {C : Code β}
    {cutoffFinite cutoffInfinite Hfinite Hinfinite a b c t : bSet β} {Γ : β}
    (hp : Γ ≤ prefixValue true C cutoffFinite Hfinite a b)
    (hq : Γ ≤ prefixValue false C cutoffInfinite Hinfinite a c)
    (ht : Γ ≤ t ∈ᴮ C.domain) (hpow : Γ ≤ power C t)
    (hcutF : Γ ≤ less C cutoffFinite t) (hcutI : Γ ≤ less C cutoffInfinite t)
    (hboundF : Γ ≤ less C t Hfinite) (hboundI : Γ ≤ less C t Hinfinite)
    (hbits : Γ ⊓ bit C b t = Γ ⊓ bit C c t) : Γ ≤ ⊥ :=
  prefixes_incompatible hp hq ht hpow hcutF hcutI hboundF hboundI (biimp_of_restricted hbits)

/-- Finite-prefix agreement is covered by failure of the infinite prefix or
failure of agreement between the flipped output bits. -/
theorem prefix_agreement_cover {C : Code β}
    {cutoffFinite cutoffInfinite Hfinite Hinfinite a b c t : bSet β} {Γ : β}
    (ht : Γ ≤ t ∈ᴮ C.domain) (hpow : Γ ≤ power C t)
    (hcutF : Γ ≤ less C cutoffFinite t) (hcutI : Γ ≤ less C cutoffInfinite t)
    (hboundF : Γ ≤ less C t Hfinite) (hboundI : Γ ≤ less C t Hinfinite) :
    Γ ⊓ prefixValue true C cutoffFinite Hfinite a b ≤
      (prefixValue false C cutoffInfinite Hinfinite a c)ᶜ ⊔
        (_root_.biimp (bit C b t) (bit C c t))ᶜ := by
  change Γ ⊓ prefixValue true C cutoffFinite Hfinite a b ≤
    imp (prefixValue false C cutoffInfinite Hinfinite a c) (relation false C b c t)
  rw [← deduction]
  exact prefixes_force_disagreement (inf_le_left.trans inf_le_right) inf_le_right
    ((inf_le_left.trans inf_le_left).trans ht) ((inf_le_left.trans inf_le_left).trans hpow)
    ((inf_le_left.trans inf_le_left).trans hcutF) ((inf_le_left.trans inf_le_left).trans hcutI)
    ((inf_le_left.trans inf_le_left).trans hboundF) ((inf_le_left.trans inf_le_left).trans hboundI)

end Scotts.Forcing.BooleanPrefixComparison
end Mod_Scotts_Forcing_BooleanPrefixComparison

section Mod_Scotts_Cohen_ProductUniformizationGenericWitnesses
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local witness recipes at every enlarged-base generic input

The countable recipes are selected only after refining a left condition.
Actual local conjugacies transport both the reference input and its describing
real, preserving the original product condition. Their Boolean cover transfers
as well; no global countable selection or homomorphism elementarity is used.
-/

open Fol bSet Lattice Flypitch Flypitch.RegularOpens collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationGenericWitnesses

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open ProductAllGenericTruth ProductReferenceCoordinates GroundStructure OpenReading
open ProductUniformizationSelection ProductUniformizationWitnesses ProductSupportFilterCodes

variable {I : Type} [Uncountable I]

section Cover

variable {X : Type} [TopologicalSpace X] [Nonempty X]

/-- A retained cover transfers through the actual joint homomorphism when
the condition is fixed by the retained-base fixers. -/
theorem joint_cover_below {D : Set (RegularOpens X)} (hD : DenseOmegaClosed D)
    (S : Set I) (hS : S.Countable) (t : Set S)
    (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
    (Δ : ProductAlgebra.Algebra X (Set I))
    (hfixed : ∀ σ : leftFixer X (Set I),
      (∀ z : ProductAlgebra.Algebra X (Set t),
        σ.val (baseHom S t z) = baseHom S t z) → σ.val Δ = Δ)
    (c : ProductAlgebra.Algebra X (Set S)) (hc : Δ ≤ embedding S c)
    (r : bSet (ProductAlgebra.Algebra X (Set I)))
    (hr : MeetsBaseDenseNames (baseHom S t) r) :
    Δ ≤ jointHom S t ρ r hr c := by
  have hb : Δ ⊓ embedding S cᶜ ≤ ⊥ := by
    rw [map_compl']
    exact (le_inf (inf_le_left.trans hc) inf_le_right).trans_eq inf_compl_eq_bot
  have ht := ProductUniformizationTransport.joint_two_predicate_transfer_le_below
    hD S hS t ρ Δ (fun _ _ => ⊥) (fun _ => B_ext_const) (fun _ => B_ext_const)
    (fun σ hσ => ⟨hfixed σ hσ, fun _ _ => by rw [map_bot]⟩)
    ∅ ∅ cᶜ hb r hr
  have hh := le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr ht)
  simpa only [map_compl', compl_compl] using hh

end Cover

local instance productUniformizationGenericWitnessesTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

local notation "X₀" => (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)

/-- Countably many original unique-definition recipes cover every actual
real generic over the retained product base, on the original retained cut.
The empty recipe family is permitted when that cut is zero. -/
theorem exists_local_generic_witness_readings
    (Y R : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hY : Γ ≤ ProductHereditary.hereditary Y)
    (hR : Γ ≤ ProductHereditary.hereditary R)
    (ht : Γ ≤ ⨅ x : bSet (CollapseCohen.Algebra I), imp (x ⊆ᴮ omega)
      (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair x y ∈ᴮ R)))
    (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ W : Set (Witness I), W.Countable ∧
        ∃ T : Set I, T.Countable ∧ ∃ (t : Set T)
          (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : T // i ∉ t})
          (b : W → ℕ → ProductAlgebra.Algebra X₀ (Set T)),
          ∀ x : bSet (CollapseCohen.Algebra I), (⊤ : CollapseCohen.Algebra I) ≤ x ⊆ᴮ omega →
            MeetsBaseDenseNames (baseHom T t) x →
            CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ ⨆ w : W,
              goodValue w.val.2.2.2 w.val.2.2.1 (leftGeneric I) Y R x
                (ProductUniformizationReading.read t ρ (baseHom T t) (b w) x) := by
  classical
  let params : Bool → bSet (CollapseCohen.Algebra I) := fun k => if k then R else Y
  have hp : ∀ k, Γ ≤ ProductMemberDefinitions.definitionValue (params k) := by
    intro k
    cases k
    · exact hY.trans (ProductHereditary.hereditary_le_definitionValue Y)
    · exact hR.trans (ProductHereditary.hereditary_le_definitionValue R)
  obtain ⟨d₀, hd₀, hd₀a, S, hS, hfix⟩ :=
    ProductCountableDefinability.exists_local_simultaneous_support params Γ hp a ha
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal S hS
  let ref : bSet (CollapseCohen.Algebra I) :=
    realName (fun n => CollapseCohen.cohenEmbedding I (coordinateBit (e n)))
  have hrefreal : (⊤ : CollapseCohen.Algebra I) ≤ ref ⊆ᴮ omega := realName_subset_omega _
  have hrefw : Γ ≤ ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ Y) ⊓ (pair ref y ∈ᴮ R) :=
    (le_inf (ht.trans (iInf_le _ ref)) (le_top.trans hrefreal)).trans bv_imp_elim
  obtain ⟨y, hyH, hy, hRy⟩ := exists_reference_witness Y R ref hY hrefw
  obtain ⟨d, hd, hdd₀, W, hW, T, hT, hST, c, b, hcover, hcodes⟩ :=
    exists_local_reading_cover y Γ (hyH.trans (ProductHereditary.hereditary_le_definitionValue y))
      (S ∪ Set.range e) (hS.union (Set.countable_range e)) d₀ hd₀
  let t := retained T e
  let hE : Set.range e ⊆ T := Set.subset_union_right.trans hST
  let ρ := complementIso T e hE
  let b' : W → ℕ → ProductAlgebra.Algebra X₀ (Set T) := fun w n => rightHom (b w n)
  let Δ : CollapseCohen.Algebra I := CollapseCohen.collapseEmbedding I d ⊓ Γ
  have hcut : CollapseCohen.collapseEmbedding I d ⊓ Γ =
      CollapseCohen.collapseEmbedding I d ⊓ (CollapseCohen.collapseEmbedding I d₀ ⊓ Γ) := by
    rw [← inf_assoc, inf_eq_left.mpr
      (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hdd₀)]
  have hfixed : ∀ σ : leftFixer X₀ (Set I),
      (∀ z : ProductAlgebra.Algebra X₀ (Set t),
        σ.val (baseHom T t z) = baseHom T t z) →
      σ.val Δ = Δ ∧ Δ ≤ mapName σ.val Y =ᴮ Y ∧ Δ ≤ mapName σ.val R =ᴮ R := by
    intro σ hσ
    obtain ⟨hΓ, hp'⟩ := hfix σ (fun z =>
      fixes_old_factor (Set.subset_union_left.trans hST) e he σ hσ z)
    refine ⟨?_, ?_, ?_⟩
    · change σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
        CollapseCohen.collapseEmbedding I d ⊓ Γ
      calc
        _ = σ.val (CollapseCohen.collapseEmbedding I d ⊓
            (CollapseCohen.collapseEmbedding I d₀ ⊓ Γ)) := congrArg σ.val hcut
        _ = CollapseCohen.collapseEmbedding I d ⊓
            (CollapseCohen.collapseEmbedding I d₀ ⊓ Γ) := by
          have hdσ : σ.val (CollapseCohen.collapseEmbedding I d) =
              CollapseCohen.collapseEmbedding I d := σ.property d
          rw [map_inf, hdσ, hΓ]
        _ = _ := hcut.symm
    · exact (inf_le_inf_right Γ
        (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hdd₀)).trans (hp' false)
    · exact (inf_le_inf_right Γ
        (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hdd₀)).trans (hp' true)
  have hleft (σ : leftFixer X₀ (Set I)) : Δ ≤ mapName σ.val (leftGeneric I) =ᴮ leftGeneric I := by
    unfold leftGeneric
    rw [fixes_lifted_name (CollapseCohen.collapseEmbedding I) σ.val σ.property]
    exact bv_refl
  have hsource (w : W) : homName (embedding (X := X₀) T) (realName (b' w)) =
      homName ((CollapseCohen.cohenEmbedding I).comp (coordinateHom T)) (realName (b w)) := by
    rw [homName_realName, homName_realName]
    congr 1
  have hcov (w : W) : ∀ σ : leftFixer X₀ (Set I),
      (∀ z : ProductAlgebra.Algebra X₀ (Set t),
        σ.val (baseHom T t z) = baseHom T t z) →
      σ.val Δ = Δ ∧ ∀ x r,
        Δ ⊓ goodValue w.val.2.2.2 w.val.2.2.1 (leftGeneric I) Y R
          (mapName σ.val x) (mapName σ.val r) =
        Δ ⊓ σ.val (goodValue w.val.2.2.2 w.val.2.2.1 (leftGeneric I) Y R x r) := by
    intro σ hσ
    obtain ⟨hΔ, hY', hR'⟩ := hfixed σ hσ
    exact ⟨hΔ, goodValue_covariance_below σ.val _ _ _ _ _ Δ (hleft σ) hY' hR'⟩
  have href (w : W) : Δ ⊓ embedding (X := X₀) T (rightHom (c w)) ≤
      goodValue w.val.2.2.2 w.val.2.2.1 (leftGeneric I) Y R
        (homName (embedding T) (realName (fun n => realHom t ρ (coordinateBit n))))
        (homName (embedding T) (realName (b' w))) := by
    rw [show homName (embedding (X := X₀) T)
        (realName (fun n => realHom t ρ (coordinateBit n))) = ref from reference_name T e hE,
      hsource w, embedding_rightHom]
    have hsel : Δ ⊓ CollapseCohen.cohenEmbedding I (coordinateHom T (c w)) ≤
        CollapseCohen.collapseEmbedding I d ⊓
          CollapseCohen.cohenEmbedding I (coordinateHom T (c w)) :=
      le_inf (inf_le_left.trans inf_le_left) inf_le_right
    exact goodValue_of_witness _ _ _ _ _ _ _ y
      ((inf_le_left.trans inf_le_right).trans hy)
      ((inf_le_left.trans inf_le_right).trans hRy) (hsel.trans (hcodes w).2)
  have hsourceCover : Δ ≤ embedding (X := X₀) T (⨆ w : W, rightHom (c w)) := by
    rw [map_iSup]
    simp only [embedding_rightHom]
    exact hcover.symm.le.trans inf_le_right
  refine ⟨d, hd, hdd₀.trans hd₀a, W, hW, T, hT, t, ρ, b', ?_⟩
  intro x hx hg
  have hcover' := joint_cover_below Flypitch.principalOpens_denseOmegaClosed
    T hT t ρ Δ (fun σ hσ => (hfixed σ hσ).1) (⨆ w : W, rightHom (c w)) hsourceCover x hg
  have hle (w : W) : Δ ⊓ jointHom T t ρ x hg (rightHom (c w)) ≤
      goodValue w.val.2.2.2 w.val.2.2.1 (leftGeneric I) Y R x
        (ProductUniformizationReading.read t ρ (baseHom T t) (b' w) x) := by
    rw [ProductUniformizationReading.read_eq_joint]
    exact ProductUniformizationTransport.generic_input_two_predicate_le_below
      Flypitch.principalOpens_denseOmegaClosed T hT t ρ Δ
      (goodValue w.val.2.2.2 w.val.2.2.1 (leftGeneric I) Y R)
      (goodValue_ext_input _ _ _ _ _) (goodValue_ext_real _ _ _ _ _) (hcov w)
      (realName (b' w)) (rightHom (c w)) (href w) x hx hg
  change Δ ≤ _
  calc
    Δ = Δ ⊓ jointHom T t ρ x hg (⨆ w : W, rightHom (c w)) := (inf_eq_left.mpr hcover').symm
    _ = ⨆ w : W, Δ ⊓ jointHom T t ρ x hg (rightHom (c w)) := by rw [map_iSup, inf_iSup_eq]
    _ ≤ _ := iSup_mono hle

end Scotts.Cohen.ProductUniformizationGenericWitnesses
end Mod_Scotts_Cohen_ProductUniformizationGenericWitnesses

section Mod_Scotts_Cohen_ProductArithmeticGraphRegularity
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Product category regularity of actual arithmetic graph queries

The arithmetic query definitions quantify over all actual Boolean names.
Their checked covariance and local congruence give conditional readings from
the genuine product definition predicates of their parameters. The same
enlarged-base decision and null-section machinery used for literal formulas
then applies, without changing the ground predicate or introducing an
ordinary quotient model. No functionality or global support is assumed.
-/

open Fol bSet Lattice Flypitch Flypitch.RegularOpens collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductArithmeticGraphRegularity

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductRelativeAutomorphisms ProductCoordinateFactors
open ProductAllGenericTruth ProductReferenceCoordinates GroundStructure OpenReading
open ProductCategoryIdeal BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open BooleanArithmeticCodeCongruence BooleanArithmeticAutomorphisms
open Scotts.Arithmetic.SyntaxTrees

variable {I : Type} [Uncountable I]

local instance productArithmeticGraphRegularityTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

local notation "X₀" => (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
local notation "B₀" => CollapseCohen.Algebra I

section ParameterReadings

variable {J : Type} [Countable J]

/-- Countably many genuinely definable parameters supply the entire local
reading construction for an extensional, conditionally covariant predicate. -/
theorem exists_local_reading
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (E : bSet B₀ → B₀) (hE : B_ext E)
    (hcov : ∀ (σ : leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r))
    (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∃ (t : Set S)
        (ρ : Scotts.Cohen.Algebra ℕ ≃o Scotts.Cohen.Algebra {i : S // i ∉ t})
        (c : ProductAlgebra.Algebra X₀ (Set S)),
        ∀ r : bSet B₀, (⊤ : B₀) ≤ r ⊆ᴮ omega →
          MeetsBaseDenseNames (baseHom S t) r →
          (leftHom d ⊓ Γ) ⊓ E r = (leftHom d ⊓ Γ) ⊓
            ⨆ q : Condition ℕ, baseHom S t
              (productSection (embedding t) (realHom t ρ) c q) ⊓ bitPattern (nameBits r) q := by
  classical
  obtain ⟨d₀, hd₀, hd₀a, T, hT, hfix⟩ :=
    ProductCountableDefinability.exists_local_simultaneous_support v Γ hv a ha
  obtain ⟨e, he, _, _⟩ := exists_fresh_coordinateReal T hT
  obtain ⟨d, _hdD, hd, hdd₀, S, hS, hTS, hEcoord, c, href⟩ :=
    ProductEquivariantReading.exists_local_reference_presentation
      Flypitch.principalOpens_denseOmegaClosed T hT e E d₀ hd₀
  let Δ : B₀ := leftHom d ⊓ Γ
  have hcut : leftHom (Y := Set I) d ⊓ Γ = leftHom d ⊓ (leftHom d₀ ⊓ Γ) := by
    rw [← inf_assoc, inf_eq_left.mpr (OrderHomClass.monotone leftHom hdd₀)]
  have hc : ∀ σ : leftFixer X₀ (Set I),
      (∀ z : ProductAlgebra.Algebra X₀ (Set (retained S e)),
        σ.val (baseHom S (retained S e) z) = baseHom S (retained S e) z) →
      σ.val Δ = Δ ∧ ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r) := by
    intro σ hσ
    obtain ⟨hΓ, hp⟩ := hfix σ (fun z => fixes_old_factor hTS e he σ hσ z)
    change σ.val (leftHom d₀ ⊓ Γ) = leftHom d₀ ⊓ Γ at hΓ
    refine ⟨?_, hcov σ Δ (fun j =>
      (inf_le_inf_right Γ (OrderHomClass.monotone leftHom hdd₀)).trans (hp j))⟩
    change σ.val (leftHom d ⊓ Γ) = leftHom d ⊓ Γ
    calc
      _ = σ.val (leftHom d ⊓ (leftHom d₀ ⊓ Γ)) := congrArg σ.val hcut
      _ = leftHom d ⊓ (leftHom d₀ ⊓ Γ) := by rw [map_inf, σ.property d, hΓ]
      _ = _ := hcut.symm
  have hrefΔ : Δ ⊓ E (homName (embedding S)
      (realName (fun n => realHom (retained S e) (complementIso S e hEcoord)
        (coordinateBit n)))) = Δ ⊓ embedding S c := by
    have hh := congrArg (fun z => Γ ⊓ z) href
    simpa only [Δ, inf_assoc, inf_left_comm] using hh
  refine ⟨d, hd, hdd₀.trans hd₀a, S, hS, retained S e, complementIso S e hEcoord, c, ?_⟩
  exact ProductEquivariantReading.all_generic_section_reading_below
    Flypitch.principalOpens_denseOmegaClosed S hS (retained S e) (complementIso S e hEcoord)
    Δ E hE hc c hrefΔ

theorem local_decision_of_parameters
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (E : bSet B₀ → B₀) (hE : B_ext E)
    (hcov : ∀ (σ : leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r)) :
    Γ ⊓ (nullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ) := by
  apply FiniteCheck.le_of_locally_le
  intro Z hZ hZΓ
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Z hZ
  obtain ⟨d, hd, hda, S, hS, t, ρ, c, hread⟩ := exists_local_reading v Γ hv E hE hcov a ha
  have hh := local_decision_of_factor_reading_below S hS (embedding t) E hE
    (productSection (embedding t) (realHom t ρ) c) (leftHom d ⊓ Γ) (by
      intro r hr hg
      simpa only [baseHom, CompleteLatticeHom.comp_apply] using hread r hr hg)
  let Q : B₀ := rectangle d b
  have hQ : ⊥ < Q := (rectangle_pos_iff d b).mpr ⟨hd, hb⟩
  have hQZ : Q ≤ Z := (inf_le_inf (OrderHomClass.monotone leftHom hda) le_rfl).trans hab
  refine ⟨Q, hQ, hQZ, ?_⟩
  exact (le_inf (le_inf inf_le_left (hQZ.trans (hZΓ.trans inf_le_left)))
    (hQZ.trans (hZΓ.trans inf_le_right))).trans hh

theorem null_of_null_sections_of_parameters
    (v : J → bSet B₀) (Γ : B₀)
    (hv : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (v j))
    (R : bSet B₀ → bSet B₀ → B₀)
    (hl : ∀ y, B_ext (fun x => R x y)) (hr : ∀ x, B_ext (R x))
    (hcov : ∀ (σ : leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ x y, Δ ⊓ R (mapName σ.val x) (mapName σ.val y) = Δ ⊓ σ.val (R x y))
    (hsections : ∀ x : bSet B₀, (⊤ : B₀) ≤ x ⊆ᴮ omega → Γ ≤ nullValue (R x)) :
    Γ ≤ nullValue (ProductRealPairGenerics.pairPredicate R) := by
  let E := ProductRealPairGenerics.pairPredicate R
  have hE : B_ext E := ProductRealPairGenerics.pairPredicate_ext R hl hr
  have hc : ∀ (σ : leftFixer X₀ (Set I)) (Δ : B₀),
      (∀ j, Δ ≤ mapName σ.val (v j) =ᴮ v j) →
      ∀ r, Δ ⊓ E (mapName σ.val r) = Δ ⊓ σ.val (E r) := by
    intro σ Δ hp
    exact ProductEquivariantReading.pairPredicate_covariance_below R σ.val Δ (hcov σ Δ hp)
  apply FiniteCheck.le_of_locally_le
  intro Z hZ hZΓ
  obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Z hZ
  obtain ⟨d, hd, hda, S, hS, t, ρ, c, hread⟩ := exists_local_reading v Γ hv E hE hc a ha
  have hn : leftHom d ⊓ Γ ≤ nullValue E := by
    apply null_of_null_sections_of_factor_reading_below Flypitch.principalOpens_denseOmegaClosed
      S hS (embedding t) R hl hr (productSection (embedding t) (realHom t ρ) c)
      (leftHom d ⊓ Γ) ?_ ?_
    · intro r hr' hg
      simpa only [baseHom, CompleteLatticeHom.comp_apply] using hread r hr' hg
    · intro x hx
      exact inf_le_right.trans (hsections x hx)
  let Q : B₀ := rectangle d b
  have hQ : ⊥ < Q := (rectangle_pos_iff d b).mpr ⟨hd, hb⟩
  have hQZ : Q ≤ Z := (inf_le_inf (OrderHomClass.monotone leftHom hda) le_rfl).trans hab
  exact ⟨Q, hQ, hQZ, (le_inf inf_le_left (hQZ.trans hZΓ)).trans hn⟩

end ParameterReadings

section Queries

def fields {β : Type} [NontrivialCompleteBooleanAlgebra β] (C : Code β) : Fin 5 → bSet β :=
  ![C.domain, C.zero, C.one, C.add, C.mul]

noncomputable def parameters (C : Code B₀) (F : bSet B₀) {n : ℕ} (v : Fin n → bSet B₀) :
    Fin 5 ⊕ Option (Fin n) → bSet B₀ :=
  Sum.elim (fields C) (fun i => i.elim F v)

omit [Uncountable I] in
theorem parameters_definable (C : Code B₀) (F : bSet B₀) {n : ℕ} (v : Fin n → bSet B₀)
    (Γ : B₀) (hC : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i))
    (hF : Γ ≤ ProductMemberDefinitions.definitionValue F)
    (hv : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (v i)) :
    ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (parameters C F v j) := by
  intro j
  cases j with
  | inl i => exact hC i
  | inr i => cases i with
    | none => exact hF
    | some i => exact hv i

omit [Uncountable I] in
theorem graphQuery_covariance_below (C : Code B₀) (F : bSet B₀) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet B₀) (σ : leftFixer X₀ (Set I)) (Δ : B₀)
    (h : ∀ j, Δ ≤ mapName σ.val (parameters C F v j) =ᴮ parameters C F v j) (r : bSet B₀) :
    Δ ⊓ graphQuery C F p v (mapName σ.val r) = Δ ⊓ σ.val (graphQuery C F p v r) := by
  have he := graphQuery_congr (mapCode σ.val C) C (mapName σ.val F) F p
    (fun i => mapName σ.val (v i)) v (mapName σ.val r)
    ⟨h (.inl 0), h (.inl 1), h (.inl 2), h (.inl 3), h (.inl 4)⟩
    (h (.inr none)) (fun i => h (.inr (some i)))
  exact he.symm.trans (congrArg (Δ ⊓ ·) (graphQuery_covariance σ.val C F p v r).symm)

omit [Uncountable I] in
theorem binaryGraphQuery_covariance_below (C : Code B₀) (F : bSet B₀) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet B₀) (σ : leftFixer X₀ (Set I)) (Δ : B₀)
    (h : ∀ j, Δ ≤ mapName σ.val (parameters C F v j) =ᴮ parameters C F v j)
    (r t : bSet B₀) :
    Δ ⊓ binaryGraphQuery C F p v (mapName σ.val r) (mapName σ.val t) =
      Δ ⊓ σ.val (binaryGraphQuery C F p v r t) := by
  have he := binaryGraphQuery_congr (mapCode σ.val C) C (mapName σ.val F) F p
    (fun i => mapName σ.val (v i)) v (mapName σ.val r) (mapName σ.val t)
    ⟨h (.inl 0), h (.inl 1), h (.inl 2), h (.inl 3), h (.inl 4)⟩
    (h (.inr none)) (fun i => h (.inr (some i)))
  exact he.symm.trans (congrArg (Δ ⊓ ·) (binaryGraphQuery_covariance σ.val C F p v r t).symm)

/-- The actual unary arithmetic graph query has local category decision on
the original condition, with no extra support or reading hypothesis. -/
theorem graphQuery_local_decision (C : Code B₀) (F : bSet B₀) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet B₀) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i))
    (hF : Γ ≤ ProductMemberDefinitions.definitionValue F)
    (hv : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (v i)) :
    Γ ⊓ (nullValue (graphQuery C F p v))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (graphQuery C F p v r)ᶜ) :=
  local_decision_of_parameters (parameters C F v) Γ (parameters_definable C F v Γ hC hF hv)
    (graphQuery C F p v) (graphQuery_ext_real C F p v) (graphQuery_covariance_below C F p v)

/-- Null sections of the actual binary graph query give a null coded pair
relation. All real-name quantifiers remain in the actual product universe. -/
theorem binaryGraphQuery_null_of_null_sections (C : Code B₀) (F : bSet B₀) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet B₀) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (fields C i))
    (hF : Γ ≤ ProductMemberDefinitions.definitionValue F)
    (hv : ∀ i, Γ ≤ ProductMemberDefinitions.definitionValue (v i))
    (hsections : ∀ x : bSet B₀, (⊤ : B₀) ≤ x ⊆ᴮ omega →
      Γ ≤ nullValue (binaryGraphQuery C F p v x)) :
    Γ ≤ nullValue (ProductRealPairGenerics.pairPredicate (binaryGraphQuery C F p v)) :=
  null_of_null_sections_of_parameters (parameters C F v) Γ
    (parameters_definable C F v Γ hC hF hv) (binaryGraphQuery C F p v)
    (binaryGraphQuery_ext_left C F p v) (binaryGraphQuery_ext_right C F p v)
    (binaryGraphQuery_covariance_below C F p v) hsections

theorem graphQuery_local_decision_of_hereditary (C : Code B₀) (F : bSet B₀) (p : FormulaTree)
    {n : ℕ} (v : Fin n → bSet B₀) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductHereditary.hereditary (fields C i))
    (hF : Γ ≤ ProductHereditary.hereditary F)
    (hv : ∀ i, Γ ≤ ProductHereditary.hereditary (v i)) :
    Γ ⊓ (nullValue (graphQuery C F p v))ᶜ ≤ ⨆ q : Condition ℕ,
      nullValue (fun r => bitPattern (nameBits r) q ⊓ (graphQuery C F p v r)ᶜ) :=
  graphQuery_local_decision C F p v Γ
    (fun i => (hC i).trans (ProductHereditary.hereditary_le_definitionValue _))
    (hF.trans (ProductHereditary.hereditary_le_definitionValue _))
    (fun i => (hv i).trans (ProductHereditary.hereditary_le_definitionValue _))

theorem binaryGraphQuery_null_of_null_sections_of_hereditary
    (C : Code B₀) (F : bSet B₀) (p : FormulaTree) {n : ℕ} (v : Fin n → bSet B₀) (Γ : B₀)
    (hC : ∀ i, Γ ≤ ProductHereditary.hereditary (fields C i))
    (hF : Γ ≤ ProductHereditary.hereditary F)
    (hv : ∀ i, Γ ≤ ProductHereditary.hereditary (v i))
    (hsections : ∀ x : bSet B₀, (⊤ : B₀) ≤ x ⊆ᴮ omega →
      Γ ≤ nullValue (binaryGraphQuery C F p v x)) :
    Γ ≤ nullValue (ProductRealPairGenerics.pairPredicate (binaryGraphQuery C F p v)) :=
  binaryGraphQuery_null_of_null_sections C F p v Γ
    (fun i => (hC i).trans (ProductHereditary.hereditary_le_definitionValue _))
    (hF.trans (ProductHereditary.hereditary_le_definitionValue _))
    (fun i => (hv i).trans (ProductHereditary.hereditary_le_definitionValue _)) hsections

end Queries

end Scotts.Cohen.ProductArithmeticGraphRegularity
end Mod_Scotts_Cohen_ProductArithmeticGraphRegularity

section Mod_Scotts_Cohen_ProductDefinitionCodeFormula
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Literal product definition-code decoding

The formula has the original-ground predicate and an explicit fixed left
parameter. Heights, syntax, lengths, ground assignment graphs, and real
parameters are all quantified internally. Its interpretation is the actual
functional decoding relation, without a semantic decoding primitive.
-/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing GroundStructure RelativeDefinitionEquivalence

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Context: object, real, ground graph, length, syntax, height, fixed left
parameter. The auxiliary pair is constructed by a literal set term. -/
def pairedRankFormula : bounded_formula L_ZFC 7 :=
  bd_ex (bd_and (bd_equal (bd_var 0) (pair' (bd_var 7) (bd_var 2)))
    (NativeRenaming.formula rankClauseFormula ![1, 0, 3, 4, 5, 6]))

theorem pairedRankFormula_realize (ℓ θ c N g r x : bSet β) :
    boolean_realize_bounded_formula (S := V β)
      (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ (.cons ℓ .nil)))))))
      pairedRankFormula .nil = rankClauseValue θ c N g (pair ℓ r) x := by
  have hbody (t : bSet β) : boolean_realize_bounded_formula (S := V β)
      (.cons t (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ (.cons ℓ .nil))))))))
      (bd_and (bd_equal (bd_var 0) (pair' (bd_var 7) (bd_var 2)))
        (NativeRenaming.formula rankClauseFormula ![1, 0, 3, 4, 5, 6])) .nil =
      (t =ᴮ pair ℓ r) ⊓ rankClauseValue θ c N g t x := by
    erw [boolean_realize_bounded_formula_and]
    have hr := NativeRenaming.formula_realize (S := V β) rankClauseFormula ![1, 0, 3, 4, 5, 6]
      (.cons t (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ (.cons ℓ .nil))))))))
      (.cons x (.cons t (.cons g (.cons N (.cons c (.cons θ .nil)))))) .nil
      (fun i => by fin_cases i <;> rfl)
    erw [hr, rankClauseFormula_realize]
    rfl
  unfold pairedRankFormula
  erw [boolean_realize_bounded_formula_ex]
  simp only [hbody]
  apply le_antisymm
  · apply iSup_le
    intro t
    exact RelativeCodeUniqueness.rankClause_congr ![θ, c, N, g, t]
      ![θ, c, N, g, pair ℓ r] x (fun i => by
        fin_cases i
        all_goals first | exact bv_refl | exact le_rfl)
  · exact le_iSup_of_le (pair ℓ r) (le_inf bv_refl le_rfl)

private theorem and_realize {n : ℕ} (φ ψ : bounded_formula language n)
    (v : DVec (bSet β) n) : realize (bd_and φ ψ) v = realize φ v ⊓ realize ψ v :=
  boolean_realize_bounded_formula_and

/-- Context: object, real, ground graph, length, syntax, height, fixed left
parameter. The fifth recorded field is the real itself, not the pair. -/
def witnessFormula : bounded_formula language 7 :=
  bd_and (NativeRenaming.formula (HereditaryStructure.realFormula (n := 0)) ![1])
    (bd_and (embedPureFormula (NativeRenaming.formula Ord_f ![5]))
      (bd_and (embedPureFormula (NativeRenaming.formula
        (Erdos501.FOL.tr Scotts.FOL.Satisfaction.treeCodeFormula) ![4]))
        (bd_and (embedPureFormula (mem' (bd_var 3) (.bd_func .ω)))
          (bd_and (.bd_apprel (.bd_rel .ground) (.bd_var 2))
            (embedPureFormula pairedRankFormula)))))

theorem witnessFormula_realize (ℓ θ c N g r x : bSet β) :
    realize witnessFormula
      (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ (.cons ℓ .nil))))))) =
      witness ℓ θ c N g r x := by
  let v : DVec (bSet β) 7 :=
    .cons x (.cons r (.cons g (.cons N (.cons c (.cons θ (.cons ℓ .nil))))))
  have hr := NativeRenaming.formula_realize (S := model β)
    (HereditaryStructure.realFormula (n := 0)) ![1] v (.cons r .nil) .nil
    (fun i => by fin_cases i; rfl)
  have ho := NativeRenaming.formula_realize (S := V β) Ord_f ![5]
    v (.cons θ .nil) .nil (fun i => by fin_cases i; rfl)
  have ht := NativeRenaming.formula_realize (S := V β)
    (Erdos501.FOL.tr Scotts.FOL.Satisfaction.treeCodeFormula) ![4]
    v (.cons c .nil) .nil (fun i => by fin_cases i; rfl)
  have hoG := (embedPureFormula_realize (β := β)
    (NativeRenaming.formula Ord_f ![5]) v .nil).trans (ho.trans (@Ord_f_is_Ord β _ θ))
  have htG := (embedPureFormula_realize (β := β)
    (NativeRenaming.formula (Erdos501.FOL.tr Scotts.FOL.Satisfaction.treeCodeFormula) ![4]) v .nil).trans
    (ht.trans (SyntaxGrounding.treeCodeFormula_realize (β := β) c))
  have hN := embedPureFormula_realize (β := β) (mem' (bd_var 3) (.bd_func .ω)) v .nil
  have hcl := (embedPureFormula_realize (β := β) pairedRankFormula v .nil).trans
    (pairedRankFormula_realize ℓ θ c N g r x)
  have hr' := HereditaryStructure.realFormula_realize (β := β) .nil r
  unfold realize at hr'
  change realize witnessFormula v = _
  simp only [witnessFormula, and_realize, witness]
  exact congrArg₂ (· ⊓ ·) (hr.trans hr')
    (congrArg₂ (· ⊓ ·) hoG (congrArg₂ (· ⊓ ·) htG
      (congrArg₂ (· ⊓ ·) hN (congrArg₂ (· ⊓ ·) rfl hcl))))

/-- Under the five existential quantifiers the context is ground graph,
length, syntax, height, real, code, object, fixed left parameter. -/
def decodingBody : bounded_formula language 8 :=
  bd_and (embedPureFormula (bd_equal (bd_var 5)
    (pair' (bd_var 3) (pair' (bd_var 2) (pair' (bd_var 1) (pair' (bd_var 0) (bd_var 4)))))))
    (NativeRenaming.formula witnessFormula ![6, 4, 0, 1, 2, 3, 7])

/-- Free context: code, object, fixed left parameter. -/
def decodingFormula : bounded_formula language 3 :=
  bd_ex (bd_ex (bd_ex (bd_ex (bd_ex decodingBody))))

theorem decodingBody_realize (ℓ θ c N g r q x : bSet β) :
    realize decodingBody
      (.cons g (.cons N (.cons c (.cons θ (.cons r (.cons q (.cons x (.cons ℓ .nil)))))))) =
      (q =ᴮ code θ c N g r) ⊓ witness ℓ θ c N g r x := by
  unfold decodingBody realize
  erw [boolean_realize_bounded_formula_and, embedPureFormula_realize]
  have hw := NativeRenaming.formula_realize (S := model β) witnessFormula ![6, 4, 0, 1, 2, 3, 7]
    (.cons g (.cons N (.cons c (.cons θ (.cons r (.cons q (.cons x (.cons ℓ .nil))))))))
    (.cons x (.cons r (.cons g (.cons N (.cons c (.cons θ (.cons ℓ .nil))))))) .nil
    (fun i => by fin_cases i <;> rfl)
  erw [hw]
  exact congrArg ((q =ᴮ code θ c N g r) ⊓ ·) (witnessFormula_realize ℓ θ c N g r x)

theorem decodingFormula_realize (ℓ q x : bSet β) :
    realize decodingFormula (.cons q (.cons x (.cons ℓ .nil))) = decodes ℓ q x := by
  unfold decodingFormula realize decodes
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro r
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro θ
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro c
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro N
  erw [boolean_realize_bounded_formula_ex]
  apply iSup_congr; intro g
  exact decodingBody_realize ℓ θ c N g r q x

theorem decodes_code_ext (ℓ x : bSet β) : B_ext (fun q => decodes ℓ q x) := by
  intro q q'
  change (q =ᴮ q') ⊓ decodes ℓ q x ≤ decodes ℓ q' x
  rw [← decodingFormula_realize, ← decodingFormula_realize]
  exact realize_first_ext decodingFormula (.cons x (.cons ℓ .nil)) q q'

theorem decodes_object_ext (ℓ q : bSet β) : B_ext (decodes ℓ q) := by
  intro x y
  rw [← decodingFormula_realize, ← decodingFormula_realize]
  exact realize_second_ext decodingFormula (.cons ℓ .nil) q x y

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductDefinitionCodeFormula

section Mod_Scotts_Cohen_ProductSupportedComprehension
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Conditional comprehension from actual countable product parameters.
The predicate's local covariance is proved by the caller; no internal truth
predicate or hereditary-model fullness is assumed. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductSupportedComprehension

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing

section Boolean

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem comprehend_fixed_below (σ : β ≃o β) (A : bSet β) (P : bSet β → β)
    (hP : B_ext P) {Γ : β} (hA : Γ ≤ mapName σ A =ᴮ A)
    (hcov : ∀ x, Γ ⊓ P (mapName σ x) = Γ ⊓ σ (P x)) :
    Γ ≤ mapName σ (comprehend P A) =ᴮ comprehend P A := by
  apply le_trans _ (bSet_axiom_of_extensionality _ _)
  apply le_iInf
  intro z
  obtain ⟨x, rfl⟩ := (nameEquiv σ).surjective z
  have hm : Γ ⊓ (mapName σ x ∈ᴮ mapName σ (comprehend P A)) =
      Γ ⊓ (mapName σ x ∈ᴮ comprehend P A) := by
    rw [mapName_mem, BooleanRelations.mem_comprehend_eq P hP,
      BooleanRelations.mem_comprehend_eq P hP, map_inf]
    have ha := ArithmeticCheckSets.restricted_extensional
      (B_ext_mem_right (x := mapName σ x)) hA
    rw [mapName_mem] at ha
    exact ArithmeticTermSoundness.restricted_and ha (hcov x).symm
  exact le_inf (_root_.deduction.mp (hm.le.trans inf_le_right))
    (_root_.deduction.mp (hm.symm.le.trans inf_le_right))

end Boolean

variable {I : Type} {J : Type*} [Countable J]

theorem hereditary_comprehend_of_countable_parameters
    (e : J → bSet (CollapseCohen.Algebra I))
    (A : bSet (CollapseCohen.Algebra I)) (P : bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I)
    (hP : B_ext P) {Γ : CollapseCohen.Algebra I}
    (hA : Γ ≤ ProductHereditary.hereditary A)
    (he : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (e j))
    (hcov : ∀ σ : ProductRelativeAutomorphisms.fixer (CollapseCohen.collapseEmbedding I),
      σ.val Γ = Γ → Γ ≤ mapName σ.val A =ᴮ A →
      (∀ j, Γ ≤ mapName σ.val (e j) =ᴮ e j) →
      ∀ x, Γ ⊓ P (mapName σ.val x) = Γ ⊓ σ.val (P x)) :
    Γ ≤ ProductHereditary.hereditary (comprehend P A) := by
  let params : Option J → bSet (CollapseCohen.Algebra I) := fun j => j.elim A e
  have hp : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (params j) := by
    intro j
    cases j with
    | none => exact hA.trans (ProductHereditary.hereditary_le_definitionValue A)
    | some j => exact he j
  apply ProductHereditarySeparation.hereditary_of_definable_subset A (comprehend P A) hA
  · apply ProductCountableDefinability.definitionValue_of_countable_parameters params _ hp
    intro σ hΓ hf
    exact comprehend_fixed_below σ.val A P hP (hf none)
      (hcov σ hΓ (hf none) (fun j => hf (some j)))
  · exact comprehend_subset A

end Scotts.Cohen.ProductSupportedComprehension
end Mod_Scotts_Cohen_ProductSupportedComprehension

section Mod_Scotts_Cohen_ProductUniformizationGraph
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual recipe graphs belong to the product hereditary class. The
definability proof uses conditional covariance of the countable parameters;
no globally fixed names or full hereditary-model axioms are required. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductUniformizationGraph

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductAlgebra ProductCoordinateFactors ProductRelativeAutomorphisms
open ProductSupportFilterCodes ProductUniformizationRecipes

variable {I : Type}

local instance productUniformizationGraphTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem embedding_name_definitionValue (T : Set I) (hT : T.Countable)
    (x : bSet (CollapseCohen.Algebra T)) :
    (⊤ : CollapseCohen.Algebra I) ≤
      ProductMemberDefinitions.definitionValue (homName (embedding T) x) := by
  apply le_trans ?_ (ProductMemberDefinitions.filter_definition_le T hT _)
  apply ProductSupportDefinitions.supported_pureGroundRealValue T
  intro σ hσ
  let τ : leftFixer (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (Set I) :=
    ⟨σ.val, σ.property⟩
  have hfix := ProductLocalConjugacy.fixes_embedding_of_right τ T (fun b =>
    hσ ⟨coordinateHom T b, coordinateProjection_preimage_supported T b.val⟩)
  exact mapName_homName_eq_of_local_agreement σ.val (embedding T) (embedding T) ⊤
    (fun b => congrArg (⊤ ⊓ ·) (hfix b)) x

theorem base_name_definitionValue (T : Set I) (hT : T.Countable) (t : Set T)
    (x : bSet (CollapseCohen.Algebra t)) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue
      (homName (ProductAllGenericTruth.baseHom T t) x) := by
  rw [ProductAllGenericTruth.baseHom, ← homName_comp]
  exact embedding_name_definitionValue T hT (homName (embedding t) x)

noncomputable def recipes (n : ℕ → ℕ)
    (φ : ∀ k, bounded_formula L_ZFC (n k + 2)) (p : ∀ k, DVec PSet (n k))
    (O : ℕ → ℕ → bSet (CollapseCohen.Algebra I)) (Y R : bSet (CollapseCohen.Algebra I)) :
    ℕ → bSet (CollapseCohen.Algebra I) → bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I :=
  fun k => witnessValue (φ k) (p k) (leftGeneric I) (O k) Y R

noncomputable def graph (n : ℕ → ℕ)
    (φ : ∀ k, bounded_formula L_ZFC (n k + 2)) (p : ∀ k, DVec PSet (n k))
    (O : ℕ → ℕ → bSet (CollapseCohen.Algebra I)) (Y R : bSet (CollapseCohen.Algebra I)) :
    bSet (CollapseCohen.Algebra I) := PartialUniformizationGraph.graph R (recipes n φ p O Y R)

theorem graph_subset (n : ℕ → ℕ)
    (φ : ∀ k, bounded_formula L_ZFC (n k + 2)) (p : ∀ k, DVec PSet (n k))
    (O : ℕ → ℕ → bSet (CollapseCohen.Algebra I)) (Y R : bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ graph n φ p O Y R ⊆ᴮ R :=
  PartialUniformizationGraph.subset_relation _ _

theorem graph_functional (n : ℕ → ℕ)
    (φ : ∀ k, bounded_formula L_ZFC (n k + 2)) (p : ∀ k, DVec PSet (n k))
    (O : ℕ → ℕ → bSet (CollapseCohen.Algebra I)) (Y R : bSet (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤ is_func (graph n φ p O Y R) :=
  PartialUniformizationGraph.functional R (recipes n φ p O Y R)
    (fun _k y => witnessValue_ext_left _ _ _ _ _ _ y)
    (fun _k x => witnessValue_ext_right _ _ _ _ _ _ x)
    (fun _k x y => witnessValue_relation _ _ _ _ _ _ x y)
    (fun _k x y z => witnessValue_unique _ _ _ _ _ _ x y z)

theorem graph_domain (n : ℕ → ℕ)
    (φ : ∀ k, bounded_formula L_ZFC (n k + 2)) (p : ∀ k, DVec PSet (n k))
    (O : ℕ → ℕ → bSet (CollapseCohen.Algebra I)) (Y R x : bSet (CollapseCohen.Algebra I)) :
    (⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ graph n φ p O Y R) =
      (x ⊆ᴮ omega) ⊓ ⨆ k, ProductUniformizationWitnesses.goodValue
        (φ k) (p k) (leftGeneric I) Y R x (readTable (O k) x) :=
  PartialUniformizationGraph.domain_value R (recipes n φ p O Y R)
    (fun _k y => witnessValue_ext_left _ _ _ _ _ _ y)
    (fun _k x => witnessValue_ext_right _ _ _ _ _ _ x)
    (fun _k x y => witnessValue_relation _ _ _ _ _ _ x y) x

theorem graph_definitionValue (n : ℕ → ℕ)
    (φ : ∀ k, bounded_formula L_ZFC (n k + 2)) (p : ∀ k, DVec PSet (n k))
    (O : ℕ → ℕ → bSet (CollapseCohen.Algebra I)) (Y R : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hY : Γ ≤ ProductMemberDefinitions.definitionValue Y)
    (hR : Γ ≤ ProductMemberDefinitions.definitionValue R)
    (hO : ∀ k m, Γ ≤ ProductMemberDefinitions.definitionValue (O k m)) :
    Γ ≤ ProductMemberDefinitions.definitionValue (graph n φ p O Y R) := by
  let e : Bool ⊕ (ℕ × ℕ) → bSet (CollapseCohen.Algebra I) :=
    Sum.elim (fun b => if b then Y else R) (fun v => O v.1 v.2)
  have he : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (e j) := by
    intro j
    rcases j with b | v
    · cases b
      · exact hR
      · exact hY
    · exact hO v.1 v.2
  apply ProductCountableDefinability.definitionValue_of_countable_parameters e
    (graph n φ p O Y R) he
  intro σ _ hf
  have hℓ : Γ ≤ mapName σ.val (leftGeneric I) =ᴮ leftGeneric I := by
    unfold leftGeneric
    rw [ProductRelativeAutomorphisms.fixes_lifted_name
      (CollapseCohen.collapseEmbedding I) σ.val σ.property]
    exact bv_refl
  exact PartialUniformizationLocality.graph_fixed_below σ.val R (recipes n φ p O Y R)
    (hf (Sum.inl false)) (fun k x y => witnessValue_covariance_below σ.val
      (φ k) (p k) (leftGeneric I) (O k) Y R Γ hℓ
      (fun m => hf (Sum.inr (k, m))) (hf (Sum.inl true)) (hf (Sum.inl false)) x y)

theorem graph_hereditary (n : ℕ → ℕ)
    (φ : ∀ k, bounded_formula L_ZFC (n k + 2)) (p : ∀ k, DVec PSet (n k))
    (O : ℕ → ℕ → bSet (CollapseCohen.Algebra I)) (Y R : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (hY : Γ ≤ ProductMemberDefinitions.definitionValue Y)
    (hR : Γ ≤ ProductHereditary.hereditary R)
    (hO : ∀ k m, Γ ≤ ProductMemberDefinitions.definitionValue (O k m)) :
    Γ ≤ ProductHereditary.hereditary (graph n φ p O Y R) :=
  ProductHereditarySeparation.hereditary_of_definable_subset R _ hR
    (graph_definitionValue n φ p O Y R hY
      (hR.trans (ProductHereditary.hereditary_le_definitionValue R)) hO)
    (le_top.trans (graph_subset n φ p O Y R))

end Scotts.Cohen.ProductUniformizationGraph
end Mod_Scotts_Cohen_ProductUniformizationGraph

section Mod_Scotts_Forcing_ArithmeticLowerQueriesLocality
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Lower-query covariance on arbitrary Boolean conditions

All quantified values are actual names. Equality of presentation fields and
graph parameters is needed only on the retained condition, and the guarded
arithmetic predicates are unchanged. The automorphism need not fix that
condition for these covariance equalities.
-/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.ArithmeticLowerQueriesLocality

open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance BooleanArithmeticCodeCongruence
open BooleanArithmeticAutomorphisms BooleanOrderTypes ArithmeticTermSoundness ArithmeticCheckSets
open Scotts.Cohen Scotts.Cohen.ArithmeticLowerQueries
open Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem guardedTruth_covariance_below (σ : β ≃o β) (C : Code β) (p : FormulaTree)
    {n : ℕ} (v w : Fin n → bSet β) (Δ : β)
    (hC : EqualFields Δ (mapCode σ C) C)
    (hv : ∀ i, Δ ≤ mapName σ (v i) =ᴮ w i) :
    Δ ⊓ guardedTruth C p w = Δ ⊓ σ (guardedTruth C p v) := by
  have hc := guardedTruth_equalFields (mapCode σ C) C p (fun i => mapName σ (v i)) hC
  have he := guardedTruth_congr C p (fun i => mapName σ (v i)) w hv
  exact he.symm.trans (hc.symm.trans (congrArg (Δ ⊓ ·) (guardedTruth_covariance σ C p v).symm))

theorem guardedLess_covariance_below (σ : β ≃o β) (C : Code β) (Δ : β)
    (hC : EqualFields Δ (mapCode σ C) C) (a b : bSet β) :
    Δ ⊓ guardedLess C (mapName σ a) (mapName σ b) = Δ ⊓ σ (guardedLess C a b) :=
  guardedTruth_covariance_below σ C _ ![a, b] ![mapName σ a, mapName σ b] Δ hC
    (by intro i; fin_cases i <;> exact bv_refl)

/-- Conditional covariance passes through actual existential graph lookup. -/
theorem pull_covariance_below (σ : β ≃o β) (F : bSet β) (E T : bSet β → β) (Δ : β)
    (hF : Δ ≤ mapName σ F =ᴮ F)
    (hE : ∀ y, Δ ⊓ T (mapName σ y) = Δ ⊓ σ (E y)) (r : bSet β) :
    Δ ⊓ (⨆ y : bSet β, (pair (mapName σ r) y ∈ᴮ F) ⊓ T y) =
      Δ ⊓ σ (⨆ y : bSet β, (pair r y ∈ᴮ F) ⊓ E y) := by
  rw [map_iSup, ← (nameEquiv σ).iSup_comp, inf_iSup_eq, inf_iSup_eq]
  apply iSup_congr
  intro y
  change Δ ⊓ ((pair (mapName σ r) (mapName σ y) ∈ᴮ F) ⊓ T (mapName σ y)) = _
  have hm : Δ ⊓ (pair (mapName σ r) (mapName σ y) ∈ᴮ F) = Δ ⊓ σ (pair r y ∈ᴮ F) := by
    rw [← Expanded.mapName_pair, ← mapName_mem]
    exact (restricted_extensional B_ext_mem_right hF).symm
  simpa only [map_inf] using restricted_and hm (hE y)

theorem half_covariance_below (σ : β ≃o β) (C : Code β) (D : bSet β) (Δ : β)
    (hC : EqualFields Δ (mapCode σ C) C) (hD : Δ ≤ mapName σ D =ᴮ D)
    (u v : bSet β) :
    Δ ⊓ half C D (mapName σ u) (mapName σ v) = Δ ⊓ σ (half C D u v) :=
  pull_covariance_below σ D (fun a => guardedLess C a v)
    (fun a => guardedLess C a (mapName σ v)) Δ hD
    (fun a => guardedLess_covariance_below σ C Δ hC a v) u

/-- The same retained condition handles both graph outputs. -/
theorem graphImage_covariance_below (σ : β ≃o β) (F : bSet β)
    (R : bSet β → bSet β → β) (Δ : β) (hF : Δ ≤ mapName σ F =ᴮ F)
    (hR : ∀ x y, Δ ⊓ R (mapName σ x) (mapName σ y) = Δ ⊓ σ (R x y)) (r t : bSet β) :
    Δ ⊓ GraphImageRelation.value F R (mapName σ r) (mapName σ t) =
      Δ ⊓ σ (GraphImageRelation.value F R r t) := by
  unfold GraphImageRelation.value
  apply pull_covariance_below σ F _ _ Δ hF _ r
  intro x
  exact pull_covariance_below σ F (R x) (R (mapName σ x)) Δ hF (hR x) t

theorem comparison_covariance_below (σ : β ≃o β) (C : Code β) (h D : bSet β) (Δ : β)
    (hC : EqualFields Δ (mapCode σ C) C)
    (hh : Δ ≤ mapName σ h =ᴮ h) (hD : Δ ≤ mapName σ D =ᴮ D)
    (p : Condition ℕ) (r t : bSet β) :
    Δ ⊓ comparison C h D p (mapName σ r) (mapName σ t) = Δ ⊓ σ (comparison C h D p r t) := by
  unfold comparison
  rw [map_inf]
  apply restricted_and _ (graphImage_covariance_below σ h _ Δ hh
    (half_covariance_below σ C D Δ hC hD) r t)
  rw [bitPattern_mapName, bitPattern_mapName, map_inf]

theorem level_covariance_below (σ : β ≃o β) (C : Code β) (h a : bSet β) (Δ : β)
    (hC : EqualFields Δ (mapCode σ C) C)
    (hh : Δ ≤ mapName σ h =ᴮ h) (ha : Δ ≤ mapName σ a =ᴮ a)
    (p : Condition ℕ) (r : bSet β) :
    Δ ⊓ level C h p a (mapName σ r) = Δ ⊓ σ (level C h p a r) := by
  have he (v : bSet β) : Δ ⊓ guardedLess C a (mapName σ v) = Δ ⊓ σ (guardedLess C a v) :=
    (restricted_extensional (guardedLess_ext_left C (mapName σ v)) ha).symm.trans
      (guardedLess_covariance_below σ C Δ hC a v)
  unfold level
  rw [map_inf]
  apply restricted_and _ (pull_covariance_below σ h _ _ Δ hh he r)
  rw [bitPattern_mapName]

end Scotts.Forcing.ArithmeticLowerQueriesLocality
end Mod_Scotts_Forcing_ArithmeticLowerQueriesLocality

section Mod_Scotts_Forcing_BooleanCommonPosition
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Common nonstandard power positions below two specified bounds. All
conclusions retain the original standard image when the condition is reduced. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanCommonPosition

set_option backward.isDefEq.respectTransparency false

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanPowerTwoPositions ElementaryMapExtraction

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

/-- Two actual nonstandard power positions have a common smaller position
below every local condition, using the globally fixed standard names. -/
theorem exists_common_position_below {C : Code β} {f : bSet β} {Γ Δ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (hΔ : Δ ≤ Γ)
    (d H : bSet β)
    (hd : Δ ≤ position C (naturalImage C f hf) d)
    (hH : Δ ≤ position C (naturalImage C f hf) H) :
    ∃ m : bSet β, Δ ≤ position C (naturalImage C f hf) m ∧
      Δ ≤ less C m d ∧ Δ ≤ less C m H := by
  let c (i : ℕ) := if i = 0 then d else H
  have hc (i : ℕ) : Δ ≤ c i ∈ᴮ C.domain := by
    by_cases hi : i = 0
    · simpa only [c, if_pos hi] using hd.trans inf_le_left
    · simpa only [c, if_neg hi] using hH.trans inf_le_left
  have habove (i n : ℕ) : Δ ≤ less C (naturalImage C f hf n) (c i) := by
    by_cases hi : i = 0
    · simpa only [c, if_pos hi] using hd.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ n)))
    · simpa only [c, if_neg hi] using hH.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ n)))
  obtain ⟨m, hm, hbelow⟩ := exists_position_below_sequence_of_standard C (naturalImage C f hf) c
    (hΔ.trans hsat) (fun n => hΔ.trans (naturalImage_mem C f hf n))
    (fun i j hij => hΔ.trans (naturalImage_less hf i j hij))
    (fun n => hΔ.trans (naturalImage_power hf _ ⟨n, rfl⟩)) hc habove
  exact ⟨m, hm, by simpa only [c, ite_true] using hbelow 0,
    by simpa only [c, show ¬ (1 : ℕ) = 0 by omega, ite_false] using hbelow 1⟩

theorem less_left_ext (C : Code β) (t : bSet β) : B_ext (fun cutoff => less C cutoff t) := by
  intro c d
  have he := formula_congr C (lessAt (0 : Fin 2) 1) ![c, t] ![d, t]
    (Γ := c =ᴮ d) (by intro i; fin_cases i; exact le_rfl; exact bv_refl)
  exact he.le.trans inf_le_right

/-- Any name equal to a standard cutoff lies below every nonstandard
position, with no global choice of a cutoff representative required. -/
theorem standard_cutoff_less (C : Code β) (e : ℕ → bSet β) (cutoff t : bSet β) (n : ℕ)
    {Δ : β} (hcut : Δ ≤ cutoff =ᴮ e (2 ^ n)) (ht : Δ ≤ position C e t) :
    Δ ≤ less C cutoff t :=
  bv_rw' hcut (h_congr := less_left_ext C t)
    (H_new := ht.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ (2 ^ n)))))

theorem standard_cutoff_less_below (C : Code β) (e : ℕ → bSet β) (cutoff t : bSet β) (n : ℕ)
    {Γ Δ : β} (hΔ : Δ ≤ Γ) (hcut : Γ ≤ cutoff =ᴮ e (2 ^ n))
    (ht : Δ ≤ position C e t) : Δ ≤ less C cutoff t :=
  standard_cutoff_less C e cutoff t n (hΔ.trans hcut) ht

end Scotts.Forcing.BooleanCommonPosition
end Mod_Scotts_Forcing_BooleanCommonPosition

section Mod_Scotts_Forcing_BooleanPrefixGraphQuery
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Prefix monotonicity and extraction for actual two-input graph queries.
Monotonicity preserves the tuple guards and does not require functionality
of the graph. Functionality is used only to evaluate selected outputs. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanPrefixGraphQuery

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance BooleanOrderTypes
open BooleanPowerTwoPositions BooleanInitialAgreement BooleanPrefixRelation
open BooleanPrefixComparison BooleanOrderLaws

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem guarded_prefix_eq (agree : Bool) (C : Code β) (cutoff H a b : bSet β) :
    guardedTruth C (prefixTree agree) (Fin.snoc (Fin.snoc ![cutoff, H] a) b) =
      tupleMember C ![cutoff, H, a, b] ⊓ prefixValue agree C cutoff H a b := by
  have he : Fin.snoc (Fin.snoc ![cutoff, H] a) b = ![cutoff, H, a, b] := by
    funext i; fin_cases i <;> rfl
  rw [he, guardedTruth, prefixTree_truth]

theorem guarded_prefix_antitone_of_not_less {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (cutoff c d a b : bSet β) (hc : Γ ≤ c ∈ᴮ C.domain) (hd : Γ ≤ d ∈ᴮ C.domain)
    (hcd : Γ ≤ (less C c d)ᶜ) :
    Γ ⊓ guardedTruth C (prefixTree agree) (Fin.snoc (Fin.snoc ![cutoff, c] a) b) ≤
      guardedTruth C (prefixTree agree) (Fin.snoc (Fin.snoc ![cutoff, d] a) b) := by
  rw [guarded_prefix_eq, guarded_prefix_eq]
  apply le_inf
  · apply le_iInf
    intro i
    fin_cases i
    · exact inf_le_right.trans (inf_le_left.trans (iInf_le _ (0 : Fin 4)))
    · exact inf_le_left.trans hd
    · exact inf_le_right.trans (inf_le_left.trans (iInf_le _ (2 : Fin 4)))
    · exact inf_le_right.trans (inf_le_left.trans (iInf_le _ (3 : Fin 4)))
  · exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      (antitone_of_not_less hf agree cutoff c d a b hc hd hcd)

/-- No graph-function assumption occurs in this theorem. Every pair of
existentially selected outputs is kept unchanged when the bound decreases. -/
theorem query_antitone_of_not_less {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (F cutoff c d r s : bSet β) (hc : Γ ≤ c ∈ᴮ C.domain) (hd : Γ ≤ d ∈ᴮ C.domain)
    (hcd : Γ ≤ (less C c d)ᶜ) :
    Γ ⊓ binaryGraphQuery C F (prefixTree agree) ![cutoff, c] r s ≤
      binaryGraphQuery C F (prefixTree agree) ![cutoff, d] r s := by
  unfold binaryGraphQuery graphQuery
  rw [inf_iSup_eq]
  apply iSup_le
  intro a
  rw [← inf_assoc, inf_iSup_eq]
  apply iSup_le
  intro b
  apply le_iSup_of_le a
  apply le_inf (inf_le_left.trans inf_le_right)
  apply le_iSup_of_le b
  apply le_inf (inf_le_right.trans inf_le_left)
  exact (le_inf (inf_le_left.trans inf_le_left) (inf_le_right.trans inf_le_right)).trans
    (guarded_prefix_antitone_of_not_less hf agree cutoff c d a b hc hd hcd)

theorem query_antitone_not_less_guarded {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (F cutoff c d r s : bSet β) :
    (Γ ⊓ ((c ∈ᴮ C.domain) ⊓ ((d ∈ᴮ C.domain) ⊓ (less C c d)ᶜ))) ⊓
      binaryGraphQuery C F (prefixTree agree) ![cutoff, c] r s ≤
        binaryGraphQuery C F (prefixTree agree) ![cutoff, d] r s :=
  query_antitone_of_not_less (inf_le_left.trans hf) agree F cutoff c d r s
    (inf_le_right.trans inf_le_left) (inf_le_right.trans (inf_le_right.trans inf_le_left))
    (inf_le_right.trans (inf_le_right.trans inf_le_right))

theorem query_antitone_positions {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (e : ℕ → bSet β) (F cutoff c d r s : bSet β) :
    (((Γ ⊓ position C e c) ⊓ position C e d) ⊓ (less C c d)ᶜ) ⊓
      binaryGraphQuery C F (prefixTree agree) ![cutoff, c] r s ≤
        binaryGraphQuery C F (prefixTree agree) ![cutoff, d] r s :=
  query_antitone_of_not_less ((inf_le_left.trans (inf_le_left.trans inf_le_left)).trans hf)
    agree F cutoff c d r s
    (inf_le_left.trans (inf_le_left.trans (inf_le_right.trans inf_le_left)))
    (inf_le_left.trans (inf_le_right.trans inf_le_left)) inf_le_right

theorem query_antitone_of_less {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (agree : Bool)
    (F cutoff c d r s : bSet β) (hc : Γ ≤ c ∈ᴮ C.domain) (hd : Γ ≤ d ∈ᴮ C.domain)
    (hcd : Γ ≤ less C c d) :
    Γ ⊓ binaryGraphQuery C F (prefixTree agree) ![cutoff, d] r s ≤
      binaryGraphQuery C F (prefixTree agree) ![cutoff, c] r s :=
  query_antitone_of_not_less hf agree F cutoff d c r s hd hc
    ((le_inf (less_asymmetric hf c d hc hd) hcd).trans bv_imp_elim)

/-- At specified outputs of a genuine function graph, a prefix query implies
the actual prefix value; its internal tuple guard needs no extra hypothesis. -/
theorem query_le_prefix {C : Code β} {F cutoff H r s a b : bSet β} {Γ : β}
    (agree : Bool) (hF : Γ ≤ is_func F)
    (ha : Γ ≤ pair r a ∈ᴮ F) (hb : Γ ≤ pair s b ∈ᴮ F) :
    Γ ⊓ binaryGraphQuery C F (prefixTree agree) ![cutoff, H] r s ≤
      prefixValue agree C cutoff H a b := by
  have he := binaryGraphQuery_eq_guardedTruth C F (prefixTree agree) ![cutoff, H] r s a b hF ha hb
  rw [guarded_prefix_eq] at he
  exact he.le.trans (inf_le_right.trans inf_le_right)

theorem query_eq_prefix {C : Code β} {F cutoff H r s a b : bSet β} {Γ : β}
    (agree : Bool) (hF : Γ ≤ is_func F)
    (ha : Γ ≤ pair r a ∈ᴮ F) (hb : Γ ≤ pair s b ∈ᴮ F)
    (hcut : Γ ≤ cutoff ∈ᴮ C.domain) (hH : Γ ≤ H ∈ᴮ C.domain)
    (ham : Γ ≤ a ∈ᴮ C.domain) (hbm : Γ ≤ b ∈ᴮ C.domain) :
    Γ ⊓ binaryGraphQuery C F (prefixTree agree) ![cutoff, H] r s =
      Γ ⊓ prefixValue agree C cutoff H a b := by
  have he := binaryGraphQuery_eq_formulaTruth C F (prefixTree agree) ![cutoff, H] r s a b hF ha hb
    (by intro i; fin_cases i; exact hcut; exact hH) ham hbm
  rw [prefixTree_truth_snoc] at he
  exact he

theorem query_prefix_elim {C : Code β} {F cutoff H r s a b t : bSet β} {Γ : β}
    (agree : Bool) (hF : Γ ≤ is_func F)
    (ha : Γ ≤ pair r a ∈ᴮ F) (hb : Γ ≤ pair s b ∈ᴮ F)
    (hq : Γ ≤ binaryGraphQuery C F (prefixTree agree) ![cutoff, H] r s)
    (ht : Γ ≤ t ∈ᴮ C.domain) (hpow : Γ ≤ power C t)
    (hcut : Γ ≤ less C cutoff t) (hbound : Γ ≤ less C t H) :
    Γ ≤ relation agree C a b t :=
  prefix_elim ((le_inf le_rfl hq).trans (query_le_prefix agree hF ha hb)) ht hpow hcut hbound

end Scotts.Forcing.BooleanPrefixGraphQuery
end Mod_Scotts_Forcing_BooleanPrefixGraphQuery


