-- Prove2me | Definitions.hex_ff.hex_26.Def_definable_saturated_scotts_44
-- name    : definable_saturated_scotts_44
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T04:49:59.294994+00:00
-- url     : https://prove2.me/theorems/ff26bcc8-8eda-5115-b7a0-e8538bfdfec0
-- title:
--   Definable saturated arithmetic: forcing and category library (part 44)
-- statement:
--   Part 44 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductDefinitionSupport, Scotts.Cohen.ProductHereditary, Scotts.Cohen.RelativeLocalMemberSupport, Scotts.Cohen.BooleanSubpatternBounds, Scotts.Forcing.BooleanFullStandardSystem, Scotts.Forcing.BooleanInitialAgreement, Scotts.Cohen.ProductRealDefinitions, Scotts.Cohen.ProductCountableDefinability, ... (11 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_b2.hex_28.Def_definable_saturated_scotts_43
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

section Mod_Scotts_Cohen_ProductDefinitionSupport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Local support of the full supported-filter definition predicate

The product need not be CCC. Its closed-by-CCC local subcover theorem first
selects countably many actual definition witnesses on a refined left region.
A further common reading supports their truth values and the original
condition, and one native countable union supports all their filter parameters.
Thus the full definition join, not just one preselected formula, has local
countable-coordinate support.
-/

open Fol bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionSupport

open Scotts.Forcing ProductRelativeAutomorphisms GroundStructure
open ProductSupportDefinitions

variable {I : Type}

local instance productDefinitionSupportTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

def Witness (I : Type) :=
  Σ _S : {S : Set I // S.Countable}, Σ n : ℕ,
    DVec PSet n × bounded_formula L_ZFC (n + 2)

noncomputable def Witness.value (w : Witness I) (x : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.Algebra I :=
  pureUniqueDefinitionValue w.2.2.2 (.cons (supportFilter w.1.val) (w.2.2.1.map check)) x

theorem definitionValue_eq_witness_join (x : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue x = ⨆ w : Witness I, w.value x := by
  simp only [ProductMemberDefinitions.definitionValue, pureGroundRealValue,
    Witness, Witness.value, iSup_sigma, iSup_prod]

theorem Witness.fixed (w : Witness I) (x : bSet (CollapseCohen.Algebra I))
    (d : 𝔹_collapse.{0}) (σ : fixer (CollapseCohen.collapseEmbedding I))
    (hfilter : ∀ b : coordinateFactor w.1.val,
      σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val)
    (hcut : σ.val (CollapseCohen.collapseEmbedding I d ⊓ w.value x) =
      CollapseCohen.collapseEmbedding I d ⊓ w.value x) :
    CollapseCohen.collapseEmbedding I d ⊓ w.value x ≤ mapName σ.val x =ᴮ x := by
  apply Expanded.uniquely_defined_fixed_of_forced_parameters σ.val w.2.2.2
    (.cons (supportFilter w.1.val) (w.2.2.1.map check)) x hcut ?_ inf_le_right
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change _ ≤ mapName σ.val (supportFilter w.1.val) =ᴮ supportFilter w.1.val
    rw [mapName_supportFilter w.1.val σ hfilter]
    exact bv_refl
  · change _ ≤ mapName σ.val ((w.2.2.1.map check).nth j.val j.isLt) =ᴮ
      (w.2.2.1.map check).nth j.val j.isLt
    rw [DVec.map_nth, mapName_check]
    exact bv_refl

/-- A definition need hold only on an arbitrary product condition. On a
refined left region, one native countable support fixes that condition and
the name locally. No global CCC or native global support is asserted. -/
theorem exists_local_support (x : bSet (CollapseCohen.Algebra I))
    (Γ : CollapseCohen.Algebra I) (hx : Γ ≤ ProductMemberDefinitions.definitionValue x)
    (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
        (∀ b : coordinateFactor S,
          σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
        σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
          CollapseCohen.collapseEmbedding I d ⊓ Γ ∧
        CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ mapName σ.val x =ᴮ x := by
  classical
  let U : Witness I → CollapseCohen.Algebra I := fun w => Γᶜ ⊔ w.value x
  have hcover : (⨆ w, U w) = ⊤ := by
    apply top_unique
    rw [← sup_compl_eq_top (x := Γ)]
    apply sup_le
    · rw [definitionValue_eq_witness_join] at hx
      exact hx.trans (iSup_mono (fun _ => le_sup_right))
    · let w₀ : Witness I := ⟨⟨∅, Set.countable_empty⟩, 0, .nil, .bd_falsum⟩
      exact le_iSup_of_le w₀ le_sup_left
  obtain ⟨d₀, _hd₀D, hd₀, hd₀a, T, hT, hselected⟩ :=
    ProductAlgebra.exists_countable_subcover Flypitch.principalOpens_denseOmegaClosed
      (ccc I) U hcover a ha
  let : Countable T := hT.to_subtype
  let coeff : Option T → CollapseCohen.Algebra I :=
    Option.elim' Γ (fun w => w.val.value x)
  obtain ⟨d, _hdD, hd, hdd₀, S₀, hS₀, b, hb⟩ :=
    ProductParameterSupport.exists_local_coefficient_support
      Flypitch.principalOpens_denseOmegaClosed coeff d₀ hd₀
  let S : Set I := S₀ ∪ ⋃ w : T, w.val.1.val
  have hS : S.Countable := hS₀.union (Set.countable_iUnion (fun w : T => w.val.1.property))
  refine ⟨d, hd, hdd₀.trans hd₀a, S, hS, fun σ hσ => ?_⟩
  have hS₀fix (c : coordinateFactor S₀) :
      σ.val (CollapseCohen.cohenEmbedding I c.val) = CollapseCohen.cohenEmbedding I c.val :=
    hσ ⟨c.val, c.property.mono Set.subset_union_left⟩
  have hcoeff (i : Option T) :
      σ.val (CollapseCohen.collapseEmbedding I d ⊓ coeff i) =
        CollapseCohen.collapseEmbedding I d ⊓ coeff i := by
    have hi : CollapseCohen.collapseEmbedding I d ⊓ coeff i =
        CollapseCohen.collapseEmbedding I d ⊓ CollapseCohen.cohenEmbedding I (b i).val := hb i
    rw [hi, map_inf, σ.property d, hS₀fix (b i)]
  refine ⟨hcoeff none, ?_⟩
  have hfixed (w : T) : CollapseCohen.collapseEmbedding I d ⊓ w.val.value x ≤
      mapName σ.val x =ᴮ x := by
    apply Witness.fixed w.val x d σ ?_ (hcoeff (some w))
    intro c
    have hwS : w.val.1.val ⊆ S :=
      (Set.subset_iUnion (fun w : T => w.val.1.val) w).trans Set.subset_union_right
    exact hσ ⟨c.val, c.property.mono hwS⟩
  have hselected' : CollapseCohen.collapseEmbedding I d ≤ ⨆ w ∈ T, U w :=
    (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hdd₀).trans hselected
  calc
    CollapseCohen.collapseEmbedding I d ⊓ Γ =
        (CollapseCohen.collapseEmbedding I d ⊓ Γ) ⊓ (⨆ w ∈ T, U w) :=
      (inf_eq_left.mpr (inf_le_left.trans hselected')).symm
    _ = ⨆ w ∈ T, (CollapseCohen.collapseEmbedding I d ⊓ Γ) ⊓ U w := by
      simp only [inf_iSup_eq]
    _ ≤ mapName σ.val x =ᴮ x := by
      apply iSup_le
      intro w
      apply iSup_le
      intro hw
      change (CollapseCohen.collapseEmbedding I d ⊓ Γ) ⊓ (Γᶜ ⊔ w.value x) ≤ _
      rw [inf_sup_left]
      apply sup_le
      · exact ((inf_le_inf_right Γᶜ inf_le_right).trans_eq inf_compl_eq_bot).trans bot_le
      · exact (le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans (hfixed ⟨w, hw⟩)

/-- A supported condition may be an arbitrary product value. Patching by
the empty set makes its locally supported name globally invariant. -/
theorem locally_supported_filter_definition (S : Set I)
    (x : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hx : ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
      (∀ b : coordinateFactor S,
        σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
      σ.val Γ = Γ ∧ Γ ≤ mapName σ.val x =ᴮ x) :
    Γ ≤ pureGroundRealValue (supportFilter S) x := by
  let K := two_term_mixture Γ Γᶜ inf_compl_eq_bot x (∅ : bSet (CollapseCohen.Algebra I))
  obtain ⟨hKx, hK0⟩ := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x
    (∅ : bSet (CollapseCohen.Algebra I))
  have hKdef : (⊤ : CollapseCohen.Algebra I) ≤ pureGroundRealValue (supportFilter S) K := by
    apply supported_pureGroundRealValue S K
    intro σ hσ
    obtain ⟨hΓ, hxx⟩ := hx σ hσ
    have hm : Γ ≤ mapName σ.val K =ᴮ mapName σ.val x := by
      rw [mapName_bv_eq, ← hΓ]
      exact σ.val.monotone hKx
    have hm0 : Γᶜ ≤ mapName σ.val K =ᴮ (∅ : bSet (CollapseCohen.Algebra I)) := by
      rw [← Expanded.mapName_empty σ.val, mapName_bv_eq]
      have hΓc : σ.val Γᶜ = Γᶜ := by rw [map_compl', hΓ]
      rw [← hΓc]
      exact σ.val.monotone hK0
    rw [← sup_compl_eq_top (x := Γ)]
    exact sup_le (bv_trans hm (bv_trans hxx (bv_symm hKx))) (bv_trans hm0 (bv_symm hK0))
  exact (le_inf hKx (le_top.trans hKdef)).trans (pureGroundRealValue_ext (supportFilter S) K x)

/-- Exact local equivalence for the complete definition join. The support
and left refinement may depend on the tested positive left condition. -/
theorem definitionValue_iff_local_support (x : bSet (CollapseCohen.Algebra I))
    (Γ : CollapseCohen.Algebra I) :
    (Γ ≤ ProductMemberDefinitions.definitionValue x) ↔
      ∀ a : 𝔹_collapse.{0}, ⊥ < a →
        ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
          ∃ S : Set I, S.Countable ∧ ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
            (∀ b : coordinateFactor S,
              σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
            σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
              CollapseCohen.collapseEmbedding I d ⊓ Γ ∧
            CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ mapName σ.val x =ᴮ x := by
  constructor
  · exact exists_local_support x Γ
  · intro h
    apply FiniteCheck.le_of_locally_le
    intro Λ hΛ hΛΓ
    obtain ⟨p, q, hpq⟩ := CollapseProduct.exists_condition_below Λ hΛ
    let a : 𝔹_collapse.{0} := Flypitch.collapseInclusion p
    have ha : ⊥ < a := Flypitch.nonzero_of_mem_DenseOmegaClosed
      Flypitch.principalOpens_denseOmegaClosed (Set.mem_range_self p)
    obtain ⟨d, hd, hda, S, hS, hfix⟩ := h a ha
    let Δ := CollapseCohen.collapseEmbedding I d ⊓ CollapseCohen.cohenEmbedding I q.value
    have hΔ : ⊥ < Δ := (CollapseProduct.factors_inf_pos_iff d q.value).mpr ⟨hd, q.value_pos⟩
    have hΔΛ : Δ ≤ Λ :=
      (inf_le_inf (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hda) le_rfl).trans hpq
    have hdef := locally_supported_filter_definition S x
      (CollapseCohen.collapseEmbedding I d ⊓ Γ) hfix
    exact ⟨Δ, hΔ, hΔΛ, (le_inf inf_le_left (hΔΛ.trans hΛΓ)).trans
      (hdef.trans (ProductMemberDefinitions.filter_definition_le S hS x))⟩

end Scotts.Cohen.ProductDefinitionSupport
end Mod_Scotts_Cohen_ProductDefinitionSupport

section Mod_Scotts_Cohen_ProductHereditary
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# The hereditary part of supported product definability

This file defines the hereditary class through actual transitive-set
witnesses, and proves its elementary inclusions. The supported-filter
parameter still includes the collapse generic. No ZF, dependent choice,
uniformization, or covariance theorem for this class is asserted here.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditary

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit GroundStructure
open ProductMemberDefinitions ProductSupportDefinitions CollapseCohenOrbitCover

variable {I : Type}

local instance productHereditaryTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable def hereditary (x : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  HereditaryPredicates.value ProductMemberDefinitions.definitionValue x

theorem hereditary_ext :
    B_ext (hereditary : bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I) :=
  HereditaryPredicates.value_ext (β := CollapseCohen.Algebra I)
    (ProductMemberDefinitions.definitionValue (I := I))

theorem hereditary_le_definitionValue (x : bSet (CollapseCohen.Algebra I)) :
    hereditary x ≤ ProductMemberDefinitions.definitionValue x :=
  HereditaryPredicates.value_le (β := CollapseCohen.Algebra I)
    (ProductMemberDefinitions.definitionValue (I := I)) x

theorem hereditary_transitive (x y : bSet (CollapseCohen.Algebra I)) :
    hereditary x ⊓ (y ∈ᴮ x) ≤ hereditary y :=
  HereditaryPredicates.value_transitive (β := CollapseCohen.Algebra I)
    (ProductMemberDefinitions.definitionValue (I := I)) x y

theorem hereditary_recursion (x : bSet (CollapseCohen.Algebra I)) :
    hereditary x = ProductMemberDefinitions.definitionValue x ⊓
      HereditaryPredicates.allValue (hereditary (I := I)) x :=
  HereditaryPredicates.value_eq (β := CollapseCohen.Algebra I)
    (ProductMemberDefinitions.definitionValue (I := I)) (definitionValue_ext (I := I)) x

theorem hereditary_of_members (x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ ProductMemberDefinitions.definitionValue x)
    (hm : ∀ y, Γ ⊓ (y ∈ᴮ x) ≤ hereditary y) : Γ ≤ hereditary x := by
  rw [hereditary_recursion]
  refine le_inf hx (le_iInf (fun y => ?_))
  exact _root_.deduction.mp (hm y)

theorem check_definitionValue (a : PSet) :
    ProductMemberDefinitions.definitionValue (check a : bSet (CollapseCohen.Algebra I)) = ⊤ := by
  apply top_unique
  exact (pureGroundRealValue_check (supportFilter (∅ : Set I)) a).ge.trans
    (filter_definition_le (∅ : Set I) Set.countable_empty (check a))

theorem ground_le_definitionValue (x : bSet (CollapseCohen.Algebra I)) :
    GroundPredicate.value x ≤ ProductMemberDefinitions.definitionValue x := by
  unfold GroundPredicate.value
  apply iSup_le
  intro a
  exact (le_inf (bv_symm le_rfl) (le_top.trans (check_definitionValue (I := I) a).ge)).trans
    (definitionValue_ext (check a) x)

theorem ground_le_hereditary (x : bSet (CollapseCohen.Algebra I)) :
    GroundPredicate.value x ≤ hereditary x :=
  HereditaryPredicates.ground_le_value (β := CollapseCohen.Algebra I)
    (ProductMemberDefinitions.definitionValue (I := I)) (ground_le_definitionValue (I := I)) x

theorem check_hereditary (a : PSet) :
    hereditary (check a : bSet (CollapseCohen.Algebra I)) = ⊤ := by
  apply top_unique
  exact (GroundPredicate.value_check (β := CollapseCohen.Algebra I) a).ge.trans
    (ground_le_hereditary (I := I) (check a))

/-- Every actual sequence of product Boolean values defines a real in the
supported-filter class. Only countable local readings on left conditions
are used; there is no global native support assertion. -/
theorem realName_definitionValue (b : ℕ → CollapseCohen.Algebra I) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue (realName b) := by
  have h := definitionValue_of_dense_support (realName b) (⊤ : 𝔹_collapse.{0}) (by
    intro a ha _
    obtain ⟨d, _, hd, hda, S, hS, hfix⟩ :=
      ProductParameterSupport.exists_local_real_parameter_support
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        Flypitch.principalOpens_denseOmegaClosed (fun _ : Unit => realName b)
        (⊤ : CollapseCohen.Algebra I) (fun _ => realName_subset_omega b) a ha
    refine ⟨d, hd, hda, S, hS, ?_⟩
    intro σ hσ
    apply (le_orbitEq_iff (CollapseCohen.collapseEmbedding I) (realName b) σ 1 d).mpr
    have hh := (hfix σ hσ).2 ()
    change CollapseCohen.collapseEmbedding I d ≤
      mapName σ.val (realName b) =ᴮ mapName (OrderIso.refl _) (realName b)
    rw [mapName_refl]
    simp only [inf_top_eq] at hh
    convert hh using 1
    rfl)
  simpa only [map_top] using h

theorem real_le_definitionValue (x : bSet (CollapseCohen.Algebra I)) :
    (x ⊆ᴮ omega) ≤ ProductMemberDefinitions.definitionValue x := by
  have he := eq_realName_of_subset_omega (x := x) (Γ := x ⊆ᴮ omega) le_rfl
  exact (le_inf (bv_symm he) (le_top.trans (realName_definitionValue (nameBits x)))).trans
    (definitionValue_ext (realName (nameBits x)) x)

theorem real_le_hereditary (x : bSet (CollapseCohen.Algebra I)) :
    (x ⊆ᴮ omega) ≤ hereditary x := by
  apply HereditaryPredicates.value_of_ground_members (β := CollapseCohen.Algebra I)
    (ProductMemberDefinitions.definitionValue (I := I))
    (definitionValue_ext (I := I)) (ground_le_definitionValue (I := I)) x (real_le_definitionValue x)
  intro y
  exact (mem_of_mem_subset inf_le_left inf_le_right).trans
    (GroundPredicate.mem_check_le_value PSet.omega y)

/-- All names lifted from the collapse factor lie in the definition class.
Their rank and cardinality are unrestricted. -/
theorem homName_definitionValue (x : bSet 𝔹_collapse.{0}) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue
      (homName (CollapseCohen.collapseEmbedding I) x) := by
  have h := local_support_le_definitionValue (∅ : Set I) Set.countable_empty
    (homName (CollapseCohen.collapseEmbedding I) x) (⊤ : 𝔹_collapse.{0}) (by
      intro σ _
      apply (le_orbitEq_iff (CollapseCohen.collapseEmbedding I) _ σ 1 ⊤).mpr
      change CollapseCohen.collapseEmbedding I ⊤ ≤
        mapName σ.val (homName (CollapseCohen.collapseEmbedding I) x) =ᴮ
          mapName (OrderIso.refl _) (homName (CollapseCohen.collapseEmbedding I) x)
      rw [map_top, fixes_lifted_name _ σ.val σ.property x, mapName_refl]
      exact bv_refl)
  simpa only [map_top] using h

/-- The inclusion of the entire collapse universe is hereditary, proved by
induction on actual names and their weighted membership clauses. -/
theorem homName_hereditary (x : bSet 𝔹_collapse.{0}) :
    (⊤ : CollapseCohen.Algebra I) ≤ hereditary (homName (CollapseCohen.collapseEmbedding I) x) := by
  induction x with
  | mk α A B ih =>
    apply hereditary_of_members _ (homName_definitionValue _)
    intro y
    rw [top_inf_eq]
    change (⨆ i : α, CollapseCohen.collapseEmbedding I (B i) ⊓
      (y =ᴮ homName (CollapseCohen.collapseEmbedding I) (A i))) ≤ hereditary y
    apply iSup_le
    intro i
    exact (le_inf (bv_symm inf_le_right) (le_top.trans (ih i))).trans
      (hereditary_ext (homName (CollapseCohen.collapseEmbedding I) (A i)) y)

theorem supportFilter_definitionValue (S : Set I) (hS : S.Countable) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue (supportFilter S) :=
  (pureGroundRealValue_parameter (supportFilter S)).ge.trans
    (filter_definition_le S hS (supportFilter S))

/-- The supported generic filter has only ground-coded coefficients as
members; this holds even without a countability assumption on the right set. -/
theorem supportFilter_member_ground (S : Set I) (y : bSet (CollapseCohen.Algebra I)) :
    (y ∈ᴮ supportFilter S) ≤ GroundPredicate.value y := by
  change (⨆ b : supportFamily S, b.val ⊓
    (y =ᴮ check (coefficientCode b.val))) ≤ GroundPredicate.value y
  apply iSup_le
  intro b
  exact le_iSup_of_le (coefficientCode b.val) inf_le_right

theorem supportFilter_hereditary (S : Set I) (hS : S.Countable) :
    (⊤ : CollapseCohen.Algebra I) ≤ hereditary (supportFilter S) := by
  apply HereditaryPredicates.value_of_ground_members (β := CollapseCohen.Algebra I)
    (ProductMemberDefinitions.definitionValue (I := I))
    (definitionValue_ext (I := I)) (ground_le_definitionValue (I := I))
    (supportFilter S) (supportFilter_definitionValue S hS)
  intro y
  exact inf_le_right.trans (supportFilter_member_ground S y)

end Scotts.Cohen.ProductHereditary
end Mod_Scotts_Cohen_ProductHereditary

section Mod_Scotts_Cohen_RelativeLocalMemberSupport
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Orbit covers for families invariant under a condition fixer

An arbitrary product condition has a collapse-valued omega-one orbit cover.
Normalizing by those representatives reduces its condition-fixer invariant
family to one small family covering the full relative orbit of any member.
The conclusion is a Boolean orbit cover, not a native orbit-cardinality bound.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.RelativeLocalMemberSupport

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit

variable {I ι : Type}

local instance relativeLocalMemberSupportTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

private theorem map_family (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I)
    (e : ι → bSet (CollapseCohen.Algebra I)) :
    mapName σ (familyName e) = familyName (fun i => mapName σ (e i)) := by
  simp only [familyName, mapName_mk, map_top]

private theorem family_congr (e f : ι → bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I} (h : ∀ i, Γ ≤ e i =ᴮ f i) :
    Γ ≤ familyName e =ᴮ familyName f := by
  apply mem_ext
  · apply le_iInf; intro x; rw [← _root_.deduction, mem_familyName, mem_familyName, inf_iSup_eq]
    exact iSup_le fun i => le_iSup_of_le i (bv_trans inf_le_right (inf_le_left.trans (h i)))
  · apply le_iInf; intro x; rw [← _root_.deduction, mem_familyName, mem_familyName, inf_iSup_eq]
    exact iSup_le fun i => le_iSup_of_le i (bv_trans inf_le_right (inf_le_left.trans (bv_symm (h i))))

private noncomputable def patchEmpty (Γ : CollapseCohen.Algebra I)
    (x : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  two_term_mixture Γ Γᶜ inf_compl_eq_bot x ∅

private theorem patch_left (Γ : CollapseCohen.Algebra I) (x : bSet (CollapseCohen.Algebra I)) :
    Γ ≤ patchEmpty Γ x =ᴮ x := (mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x ∅).1

private theorem patch_right (Γ : CollapseCohen.Algebra I) (x : bSet (CollapseCohen.Algebra I)) :
    Γᶜ ≤ patchEmpty Γ x =ᴮ (∅ : bSet (CollapseCohen.Algebra I)) :=
  (mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x ∅).2

/-- Only the fixer of the arbitrary product condition must preserve the
family. Full relative orbit membership in a small translated family follows. -/
theorem exists_omegaOne_cover_of_condition_invariant_family [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (A x : bSet (CollapseCohen.Algebra I))
    (he : (⊤ : CollapseCohen.Algebra I) ≤ A =ᴮ familyName e)
    (hA : ∀ σ : fixer (CollapseCohen.collapseEmbedding I), σ.val Γ = Γ →
      (⊤ : CollapseCohen.Algebra I) ≤ mapName σ.val A =ᴮ A)
    (hx : (⊤ : CollapseCohen.Algebra I) ≤ x ∈ᴮ A) :
    ∃ ρ : CollapseCohen.GroundOmegaOne → fixer (CollapseCohen.collapseEmbedding I),
      ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
        (⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) x σ (ρ i)) = ⊤ := by
  obtain ⟨ρ, w, hw, hρ⟩ := RelativeConditionOrbitCover.exists_condition_cover hI Γ
  let f : CollapseCohen.GroundOmegaOne × ι → bSet (CollapseCohen.Algebra I) :=
    fun j => mapName (ρ j.1).val (e j.2)
  have hO : Cardinal.mk CollapseCohen.GroundOmegaOne ≤ Cardinal.continuum := by
    rw [show Cardinal.mk CollapseCohen.GroundOmegaOne = Cardinal.aleph 1 from
      PSet.mk_type_mk_eq _ (Cardinal.aleph0_le_aleph 1)]
    exact Cardinal.aleph_one_le_continuum
  have hf : Cardinal.mk (CollapseCohen.GroundOmegaOne × ι) ≤ Cardinal.continuum := by
    simp only [Cardinal.mk_prod, Cardinal.lift_id]
    exact (mul_le_mul' hO hι).trans_eq Cardinal.continuum_mul_self
  apply CollapseCohenOrbitCover.exists_omegaOne_cover_of_orbit_members hI hf f x
  intro σ
  have htop : (⨆ i, CollapseCohen.collapseEmbedding I (w σ i)) = ⊤ := by
    rw [← map_iSup, hw σ, map_top]
  rw [← htop]
  apply iSup_le
  intro i
  have hm := RelativeConditionFixers.relative_image_membership
    (CollapseCohen.collapseEmbedding I) Γ A hA x hx (w σ i) σ (ρ i) (hρ σ i)
  have heρ : (⊤ : CollapseCohen.Algebra I) ≤ mapName (ρ i).val A =ᴮ
      familyName (fun j => mapName (ρ i).val (e j)) := by
    rw [← map_family, mapName_bv_eq, ← map_top (ρ i).val]
    exact (ρ i).val.monotone he
  have hm' := subst_congr_mem_right' (le_top.trans heρ) hm
  rw [mem_familyName] at hm' ⊢
  exact hm'.trans (iSup_le (fun j => le_iSup_of_le (i, j) le_rfl))

/-- Local family invariance can be globalized by patching its entries. The
patched member agrees with the original on the arbitrary product condition. -/
theorem exists_patched_member_cover [Infinite I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (A x : bSet (CollapseCohen.Algebra I)) (hΓ : ⊥ < Γ)
    (he : Γ ≤ A =ᴮ familyName e)
    (hA : ∀ σ : fixer (CollapseCohen.collapseEmbedding I), σ.val Γ = Γ →
      Γ ≤ mapName σ.val A =ᴮ A) (hx : Γ ≤ x ∈ᴮ A) :
    ∃ y : bSet (CollapseCohen.Algebra I), Γ ≤ y =ᴮ x ∧
      ∃ ρ : CollapseCohen.GroundOmegaOne → fixer (CollapseCohen.collapseEmbedding I),
        ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
          (⨆ i, orbitEq (CollapseCohen.collapseEmbedding I) y σ (ρ i)) = ⊤ := by
  have hxe := subst_congr_mem_right' he hx
  rw [mem_familyName] at hxe
  obtain ⟨i₀, _⟩ := nonzero_inf_of_nonzero_le_supr hΓ hxe
  let f : ι → bSet (CollapseCohen.Algebra I) := fun i => patchEmpty Γ (e i)
  let B := familyName f
  let y := patchEmpty Γ x
  have hBA : Γ ≤ B =ᴮ A :=
    bv_trans (family_congr f e (fun i => patch_left Γ (e i))) (bv_symm he)
  have hBfix : ∀ σ : fixer (CollapseCohen.collapseEmbedding I), σ.val Γ = Γ →
      (⊤ : CollapseCohen.Algebra I) ≤ mapName σ.val B =ᴮ B := by
    intro σ hσ
    have hm : Γ ≤ mapName σ.val B =ᴮ mapName σ.val A := by
      rw [mapName_bv_eq, ← hσ]
      exact σ.val.monotone hBA
    have hy : Γ ≤ mapName σ.val B =ᴮ B :=
      bv_trans hm (bv_trans (hA σ hσ) (bv_symm hBA))
    have hn : Γᶜ ≤ mapName σ.val B =ᴮ B := by
      rw [show B = familyName f from rfl, map_family]
      apply family_congr
      intro i
      have hz : Γᶜ ≤ mapName σ.val (f i) =ᴮ (∅ : bSet (CollapseCohen.Algebra I)) := by
        rw [← Expanded.mapName_empty σ.val, mapName_bv_eq]
        have hσc : σ.val Γᶜ = Γᶜ := by rw [map_compl', hσ]
        rw [← hσc]
        exact σ.val.monotone (patch_right Γ (e i))
      exact bv_trans hz (bv_symm (patch_right Γ (e i)))
    rw [← sup_compl_eq_top (x := Γ)]
    exact sup_le hy hn
  have hyB : (⊤ : CollapseCohen.Algebra I) ≤ y ∈ᴮ B := by
    rw [← sup_compl_eq_top (x := Γ)]
    apply sup_le
    · exact mem_congr (bv_symm (patch_left Γ x)) (bv_symm hBA) hx
    · rw [show B = familyName f from rfl, mem_familyName]
      exact le_iSup_of_le i₀ (bv_trans (patch_right Γ x) (bv_symm (patch_right Γ (e i₀))))
  refine ⟨y, patch_left Γ x, ?_⟩
  exact exists_omegaOne_cover_of_condition_invariant_family hI hι f Γ B y bv_refl hBfix hyB

/-- Arbitrary-condition local definitions and cardinal bounds give dense
definitions from a countably supported product filter. The filter parameter
still includes the collapse generic; no ordinary realhood is asserted. -/
theorem locally_condition_invariant_member_definition [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum) (hι : Cardinal.mk ι ≤ Cardinal.continuum)
    (e : ι → bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (A x : bSet (CollapseCohen.Algebra I)) (hΓ : ⊥ < Γ)
    (he : Γ ≤ A =ᴮ familyName e)
    (hA : ∀ σ : fixer (CollapseCohen.collapseEmbedding I), σ.val Γ = Γ →
      Γ ≤ mapName σ.val A =ᴮ A) (hx : Γ ≤ x ∈ᴮ A) :
    Γ ≤ ProductMemberDefinitions.definitionValue x := by
  obtain ⟨y, hyx, ρ, hρ⟩ := exists_patched_member_cover hI hι e Γ A x hΓ he hA hx
  apply FiniteCheck.le_of_locally_le
  intro Δ hΔ hΔΓ
  obtain ⟨p, q, hpq⟩ := CollapseProduct.exists_condition_below Δ hΔ
  let a : 𝔹_collapse.{0} := Flypitch.collapseInclusion p
  have ha : ⊥ < a := Flypitch.nonzero_of_mem_DenseOmegaClosed
    Flypitch.principalOpens_denseOmegaClosed (Set.mem_range_self p)
  obtain ⟨d, hd, hda, S, hS, hfix⟩ := RelativeSmallIndex.exists_local_countable_support
    hI y a ha ρ (fun σ => le_top.trans_eq (hρ σ).symm)
  let Ξ := CollapseCohen.collapseEmbedding I d ⊓ CollapseCohen.cohenEmbedding I q.value
  have hΞ : ⊥ < Ξ := (CollapseProduct.factors_inf_pos_iff d q.value).mpr ⟨hd, q.value_pos⟩
  have hΞΔ : Ξ ≤ Δ := by
    apply le_trans (inf_le_inf (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hda) le_rfl) hpq
  have hy : Ξ ≤ ProductMemberDefinitions.definitionValue y :=
    inf_le_left.trans (ProductMemberDefinitions.local_support_le_definitionValue S hS y d hfix)
  exact ⟨Ξ, hΞ, hΞΔ, (le_inf ((hΞΔ.trans hΔΓ).trans hyx) hy).trans
    (ProductMemberDefinitions.definitionValue_ext y x)⟩

end Scotts.Cohen.RelativeLocalMemberSupport
end Mod_Scotts_Cohen_RelativeLocalMemberSupport

section Mod_Scotts_Cohen_BooleanSubpatternBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Refined local decisions in the exact subpattern type used by the
Boolean final-cover obstruction. Null exceptional sets are retained. -/

namespace Scotts.Cohen

open bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {I : Type} [Uncountable I]

theorem category_local_decision_subpattern (Γ : Algebra I) (p : Condition ℕ)
    (E : bSet (Algebra I) → Algebra I)
    (hinside : ∀ r, Γ ⊓ E r ≤ bitPattern (nameBits r) p)
    (hdecision : (categoryNullValue E)ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (E r)ᶜ)) :
    Γ ⊓ (categoryNullValue E)ᶜ ≤ ⨆ q : Subpattern I p,
      categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓ (E r)ᶜ) := by
  apply (category_local_decision_refine Γ p E hinside hdecision).trans
  apply iSup_le
  intro q
  exact le_iSup_of_le ⟨q.val, fun r => bitPattern_mono_of_value_le p q.val q.property _⟩ le_rfl

theorem local_bound_of_positive_levels_subpattern {K : Sort*}
    (Γ : Algebra I) (p : Condition ℕ) (A : K → Algebra I)
    (L B : K → bSet (Algebra I) → Algebra I)
    (G : bSet (Algebra I) → Algebra I)
    (hdecision : ∀ a, (categoryNullValue (L a))ᶜ ≤ ⨆ q : Condition ℕ,
      categoryNullValue (fun r => bitPattern (nameBits r) q ⊓ (L a r)ᶜ))
    (hinside : ∀ a r, Γ ⊓ L a r ≤ bitPattern (nameBits r) p)
    (hgood : Γ ≤ categoryNullValue G)
    (hbad : ∀ a r, Γ ⊓ B a r ≤ (L a r)ᶜ ⊔ G r) :
    Γ ⊓ (⨆ a, A a ⊓ (categoryNullValue (L a))ᶜ) ≤
      ⨆ a, A a ⊓ ⨆ q : Subpattern I p,
        categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓ B a r) := by
  rw [inf_iSup_eq]
  apply iSup_le
  intro a
  apply le_iSup_of_le a
  apply le_inf (inf_le_right.trans inf_le_left)
  apply le_trans (le_inf inf_le_left
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      (category_local_decision_subpattern Γ p (L a) (hinside a) (hdecision a))))
  rw [inf_iSup_eq]
  apply iSup_le
  intro q
  apply le_iSup_of_le q
  apply le_trans (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hgood)))
  apply categoryNullValue_of_cover Γ _ _ G
  intro r
  have hc : Γ ⊓ (bitPattern (nameBits r) q.val ⊓ B a r) ≤
      bitPattern (nameBits r) q.val ⊓ ((L a r)ᶜ ⊔ G r) :=
    le_inf (inf_le_right.trans inf_le_left)
      ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans (hbad a r))
  rw [inf_sup_left] at hc
  exact hc.trans (sup_le_sup le_rfl inf_le_right)

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanSubpatternBounds

section Mod_Scotts_Forcing_BooleanFullStandardSystem
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Every Boolean binary pattern is coded in an actually saturated elementary
extension. Finite satisfiability is proved by local finite decisions and
genuine standard natural-number bit patterns. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanFullStandardSystem

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanOrderTypes BooleanPowerTwoPositions BooleanBitAt
open ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def digitRow : FormulaTree := bitAt (1 : Fin 2) 0

theorem digitRow_truth (C : Code β) (t x : bSet β) :
    formulaTruth C digitRow (Fin.snoc ![t] x) = bit C x t := by
  simp only [digitRow, bitAt_truth]
  simp [Fin.snoc]

theorem finite_pattern_satisfiable {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (b : ℕ → β) (K : ℕ) :
    Γ ≤ ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓
      ⨅ i : Fin K, _root_.biimp (b i.val) (bit C x (naturalImage C f hf (2 ^ i.val))) := by
  classical
  apply FiniteCheck.le_of_locally_le
  intro Δ hΔ hΔΓ
  obtain ⟨Θ, hΘ, hΘΔ, hd⟩ := FiniteCheck.exists_finite_decision (fun i : Fin K => b i.val) hΔ
  let s := (Finset.range K).filter (fun i => Θ ≤ b i)
  obtain ⟨m, hm⟩ := exists_nat_bits s
  refine ⟨Θ, hΘ, hΘΔ, le_iSup_of_le (naturalImage C f hf m)
    (le_inf ((hΘΔ.trans hΔΓ).trans (naturalImage_mem C f hf m)) ?_)⟩
  apply le_iInf
  intro i
  have he := naturalImage_bit_value hf m i.val
  by_cases hb : Θ ≤ b i.val
  · have hbit : m.testBit i.val = true := (hm i.val).mpr (by simp [s, i.isLt, hb])
    simp only [ArithmeticCheckSets.truth, if_pos hbit, inf_top_eq] at he
    have hcode : Θ ≤ bit C (naturalImage C f hf m) (naturalImage C f hf (2 ^ i.val)) :=
      (hΘΔ.trans hΔΓ).trans (inf_eq_left.mp he)
    exact le_inf (hcode.trans le_sup_right) (hb.trans le_sup_right)
  · have hnot : Θ ≤ (b i.val)ᶜ := (hd i).resolve_left hb
    have hbit : ¬ m.testBit i.val = true := by
      rw [hm i.val]
      simp [s, hb]
    simp only [ArithmeticCheckSets.truth, if_neg hbit, inf_bot_eq] at he
    have hcode : Θ ≤ (bit C (naturalImage C f hf m) (naturalImage C f hf (2 ^ i.val)))ᶜ := by
      apply le_compl_iff_disjoint_left.mpr
      apply disjoint_iff_inf_le.mpr
      exact (le_inf ((inf_le_right.trans hΘΔ).trans hΔΓ) inf_le_left).trans he.le
    exact le_inf (hnot.trans le_sup_left) (hcode.trans le_sup_left)

/-- No groundness assumption on the signs: they can be the actual membership
values of any real name, or any other externally indexed Boolean pattern. -/
theorem exists_code_for_pattern {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (b : ℕ → β) :
    ∃ a : bSet β, Γ ≤ a ∈ᴮ C.domain ∧ ∀ n : ℕ,
      Γ ⊓ bit C a (naturalImage C f hf (2 ^ n)) = Γ ⊓ b n := by
  have hp (i : ℕ) (j : Fin 1) : Γ ≤ (![naturalImage C f hf (2 ^ i)] j) ∈ᴮ C.domain := by
    fin_cases j
    exact naturalImage_mem C f hf _
  have hfin (K : ℕ) : Γ ≤ ⨆ x : bSet β, (x ∈ᴮ C.domain) ⊓
      ⨅ i : Fin K, _root_.biimp (b i.val)
        (formulaTruth C digitRow (Fin.snoc ![naturalImage C f hf (2 ^ i.val)] x)) := by
    simpa only [digitRow_truth] using finite_pattern_satisfiable hf b K
  obtain ⟨a, ha, hb⟩ := SignedSaturation.realize_signed_rows C (fun _ => 1)
    (fun _ => digitRow) (fun i => ![naturalImage C f hf (2 ^ i)]) b hsat hp hfin
  exact ⟨a, ha, fun n => by simpa only [digitRow_truth] using hb n⟩

theorem exists_code_for_real {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (r : bSet β) :
    ∃ a : bSet β, Γ ≤ a ∈ᴮ C.domain ∧ ∀ n : ℕ,
      Γ ⊓ bit C a (naturalImage C f hf (2 ^ n)) = Γ ⊓ (ArithmeticOperations.numeral n ∈ᴮ r) :=
  exists_code_for_pattern hf hsat (fun n => ArithmeticOperations.numeral n ∈ᴮ r)

end Scotts.Forcing.BooleanFullStandardSystem
end Mod_Scotts_Forcing_BooleanFullStandardSystem

section Mod_Scotts_Forcing_BooleanInitialAgreement
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Finite and infinite flip agreement bounds, interpreted in actual Boolean
arithmetic. The same finite arithmetic formula handles agreement or disagreement. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Forcing.BooleanInitialAgreement

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

open BooleanArithmeticTruth BooleanArithmeticCongruence BooleanOrderTypes
open BooleanNonstandardCoinitiality BooleanPowerTwoPositions BooleanStandardTruth
open BooleanBitAt BooleanInitialBounds ElementaryMapExtraction Scotts.Arithmetic.SyntaxTrees

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

def equivTree (p q : FormulaTree) : FormulaTree := both (.imp p q) (.imp q p)

noncomputable def relation (agree : Bool) (C : Code β) (a b t : bSet β) : β :=
  if agree then _root_.biimp (bit C a t) (bit C b t) else
    (_root_.biimp (bit C a t) (bit C b t))ᶜ

def relationTree (agree : Bool) {n : ℕ} (a b t : Fin n) : FormulaTree :=
  if agree then equivTree (bitAt a t) (bitAt b t) else
    neg (equivTree (bitAt a t) (bitAt b t))

theorem relationTree_truth (agree : Bool) (C : Code β) {n : ℕ}
    (a b t : Fin n) (v : Fin n → bSet β) :
    formulaTruth C (relationTree agree a b t) v = relation agree C (v a) (v b) (v t) := by
  cases agree <;> simp only [relationTree, relation, Bool.false_eq_true, ↓reduceIte,
    equivTree, both_truth, neg, formulaTruth, bitAt_truth, imp, sup_bot_eq, _root_.biimp]

def guardTree (agree : Bool) : FormulaTree :=
  .imp (both (powerAt (3 : Fin 4)) (lessAt (2 : Fin 4) 3))
    (relationTree agree (0 : Fin 4) 1 3)

theorem guardTree_truth (agree : Bool) (C : Code β) (a b c t : bSet β) :
    formulaTruth C (guardTree agree) (Fin.snoc ![a, b, c] t) =
      imp (power C t ⊓ less C c t) (relation agree C a b t) := by
  simp only [guardTree, formulaTruth, both_truth, powerAt_truth, lessAt_truth, relationTree_truth]
  simp [Fin.snoc]
  rfl

/-- If standard power positions above the fixed cutoff all have the required
bit relation, there is a nonstandard power bound up to which it holds. -/
theorem exists_relation_bound {C : Code β} {f : bSet β} {Γ : β}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) (agree : Bool)
    (a b : bSet β) (ha : Γ ≤ a ∈ᴮ C.domain) (hb : Γ ≤ b ∈ᴮ C.domain) (n : ℕ)
    (hstd : ∀ k, n < k → Γ ≤ relation agree C a b (naturalImage C f hf (2 ^ k))) :
    ∃ H : bSet β, Γ ≤ position C (naturalImage C f hf) H ∧
      ∀ t : bSet β, Γ ⊓ ((t ∈ᴮ C.domain) ⊓
        (power C t ⊓ (less C (naturalImage C f hf (2 ^ n)) t ⊓ less C t H))) ≤
          relation agree C a b t := by
  let e := naturalImage C f hf
  have hp (k : ℕ) : Γ ≤ formulaTruth C (guardTree agree) (Fin.snoc ![a, b, e (2 ^ n)] (e k)) := by
    rw [guardTree_truth, ← deduction]
    by_cases hk : ∃ j : ℕ, k = 2 ^ j
    · obtain ⟨j, rfl⟩ := hk
      by_cases hj : n < j
      · exact inf_le_left.trans (hstd j hj)
      · have hnot : ¬ 2 ^ n < 2 ^ j := Nat.not_lt.mpr (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hj))
        have hz := naturalImage_less_value hf (2 ^ n) (2 ^ j)
        simp only [ArithmeticCheckSets.truth, if_neg hnot, inf_bot_eq] at hz
        exact (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans hz.le |>.trans bot_le
    · have hz := naturalImage_power_value hf k
      simp only [ArithmeticCheckSets.truth, if_neg hk, inf_bot_eq] at hz
      exact (le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans hz.le |>.trans bot_le
  obtain ⟨H, hH, hbound⟩ := exists_initial_bound hf hsat (guardTree agree) ![a, b, e (2 ^ n)]
    (by intro i; fin_cases i; exact ha; exact hb; exact naturalImage_mem C f hf _) hp
  refine ⟨H, hH, ?_⟩
  intro t
  have ht := hbound t
  rw [guardTree_truth] at ht
  exact (le_inf
    ((le_inf inf_le_left (le_inf (inf_le_right.trans inf_le_left)
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_right))))).trans ht)
    (le_inf (inf_le_right.trans (inf_le_right.trans inf_le_left))
      (inf_le_right.trans (inf_le_right.trans (inf_le_right.trans inf_le_left))))).trans bv_imp_elim

end Scotts.Forcing.BooleanInitialAgreement
end Mod_Scotts_Forcing_BooleanInitialAgreement

section Mod_Scotts_Cohen_ProductRealDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Replacing supported-filter parameters in arbitrary definitions

Literal formula composition substitutes the checked decoder into any pure
definition of an arbitrary-rank object. Every supported-filter definition
therefore uses the lifted collapse generic and one actual real instead.
-/

open Fol bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductRealDefinitions

open Scotts.Forcing GroundStructure ProductSupportDefinitions ProductSupportFilterCodes

variable {I : Type}

local instance productRealDefinitionsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- The left generic remains an explicit set parameter. Only the second
component of the distinguished pair is required to be a real. -/
noncomputable def realDefinitions (x : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.Algebra I :=
  ⨆ r : bSet (CollapseCohen.Algebra I),
    (r ⊆ᴮ omega) ⊓ pureGroundRealValue (pair (leftGeneric I) r) x

theorem realDefinitions_ext :
    B_ext (realDefinitions : bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I) :=
  B_ext_iSup (h := fun r => B_ext_inf B_ext_const
    (pureGroundRealValue_ext (pair (leftGeneric I) r)))

/-- One real works for every definition using a fixed supported filter,
and the original arbitrary product condition is retained exactly. -/
theorem exists_real_of_filter_definition (S : Set I) (hS : S.Countable)
    (x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ pureGroundRealValue (supportFilter S) x) :
    ∃ r : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ r ⊆ᴮ omega ∧
      Γ ≤ pureGroundRealValue (pair (leftGeneric I) r) x := by
  obtain ⟨r, hr, hR⟩ := exists_real_supportFilter_definition S hS
  exact ⟨r, hr, (le_inf (le_top.trans hR) hx).trans
    (pureGroundRealValue_trans (pair (leftGeneric I) r) (supportFilter S) x)⟩

theorem filter_definition_le_realDefinitions (S : Set I) (hS : S.Countable)
    (x : bSet (CollapseCohen.Algebra I)) :
    pureGroundRealValue (supportFilter S) x ≤ realDefinitions x := by
  obtain ⟨r, hr, hx⟩ := exists_real_of_filter_definition S hS x le_rfl
  exact le_iSup_of_le r (le_inf (le_top.trans hr) hx)

/-- The actual join used by the product member theorem is bounded by the
uniform pair-parameter definition join, by composition of its witnesses. -/
theorem definitionValue_le_realDefinitions (x : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue x ≤ realDefinitions x := by
  apply iSup_le
  intro S
  exact filter_definition_le_realDefinitions S.val S.property x

/-- A literal definition from the left generic and a real has local right
support even when its realhood and defining formula hold only on a product
condition. The existing local-support characterization retains that entire
condition. -/
theorem real_unique_definition_le_definitionValue {n : ℕ}
    (φ : bounded_formula L_ZFC (n + 2)) (p : DVec PSet n)
    (r x : bSet (CollapseCohen.Algebra I)) :
    (r ⊆ᴮ omega) ⊓ pureUniqueDefinitionValue φ
      (.cons (pair (leftGeneric I) r) (p.map check)) x ≤
        ProductMemberDefinitions.definitionValue x := by
  let Γ := (r ⊆ᴮ omega) ⊓ pureUniqueDefinitionValue φ
    (.cons (pair (leftGeneric I) r) (p.map check)) x
  apply (ProductDefinitionSupport.definitionValue_iff_local_support x Γ).mpr
  intro a ha
  obtain ⟨d, _hdD, hd, hda, S, hS, hfix⟩ :=
    ProductParameterSupport.exists_local_real_parameter_support
      Flypitch.principalOpens_denseOmegaClosed (fun _ : Unit => r) Γ
      (fun _ => inf_le_left) a ha
  refine ⟨d, hd, hda, S, hS, fun σ hσ => ?_⟩
  obtain ⟨hΓ, hreal⟩ := hfix σ hσ
  refine ⟨hΓ, Expanded.uniquely_defined_fixed_of_forced_parameters σ.val φ
    (.cons (pair (leftGeneric I) r) (p.map check)) x hΓ ?_
      (inf_le_right.trans inf_le_right)⟩
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · change _ ≤ mapName σ.val (pair (leftGeneric I) r) =ᴮ pair (leftGeneric I) r
    rw [Expanded.mapName_pair]
    unfold leftGeneric
    rw [ProductRelativeAutomorphisms.fixes_lifted_name
      (CollapseCohen.collapseEmbedding I) σ.val σ.property]
    exact pair_congr bv_refl (hreal ())
  · change _ ≤ mapName σ.val ((p.map check).nth j.val j.isLt) =ᴮ
      (p.map check).nth j.val j.isLt
    rw [DVec.map_nth, mapName_check]
    exact bv_refl

/-- Conversely every actual real-parameter definition belongs to the
supported-filter definition join; neither the real nor its defining witness
needs to be selected globally. -/
theorem realDefinitions_le_definitionValue (x : bSet (CollapseCohen.Algebra I)) :
    realDefinitions x ≤ ProductMemberDefinitions.definitionValue x := by
  unfold realDefinitions
  apply iSup_le
  intro r
  unfold pureGroundRealValue
  rw [inf_iSup_eq]
  apply iSup_le
  intro n
  rw [inf_iSup_eq]
  apply iSup_le
  intro p
  rw [inf_iSup_eq]
  apply iSup_le
  intro φ
  exact real_unique_definition_le_definitionValue φ p r x

/-- Exact parameter presentation of the product definition predicate,
with the collapse generic explicitly retained and only one real added. -/
theorem definitionValue_eq_realDefinitions (x : bSet (CollapseCohen.Algebra I)) :
    ProductMemberDefinitions.definitionValue x = realDefinitions x :=
  le_antisymm (definitionValue_le_realDefinitions x) (realDefinitions_le_definitionValue x)

end Scotts.Cohen.ProductRealDefinitions
end Mod_Scotts_Cohen_ProductRealDefinitions

section Mod_Scotts_Cohen_ProductCountableDefinability
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Countable closure of supported product definability

Countably many local support certificates are fused on a positive left
refinement, and their native coordinate sets are then united. The product
algebra is not assumed CCC. When an operation's covariance is stated on the
original condition, patching the relative automorphism outside the left cut
justifies its use with these local support certificates.
-/

open bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductCountableDefinability

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing ProductRelativeAutomorphisms ProductRelativeOrbit
open ProductMemberDefinitions ProductDefinitionSupport ProductHereditary

variable {I : Type} {J : Type*}

local instance productCountableDefinabilityTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

private theorem restrict_fixed_cut
    (σ : fixer (CollapseCohen.collapseEmbedding I)) (Γ : CollapseCohen.Algebra I)
    (a d : 𝔹_collapse.{0}) (hda : d ≤ a)
    (h : σ.val (CollapseCohen.collapseEmbedding I a ⊓ Γ) =
      CollapseCohen.collapseEmbedding I a ⊓ Γ) :
    σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
      CollapseCohen.collapseEmbedding I d ⊓ Γ := by
  have he : CollapseCohen.collapseEmbedding I d ⊓ Γ =
      CollapseCohen.collapseEmbedding I d ⊓ (CollapseCohen.collapseEmbedding I a ⊓ Γ) := by
    rw [← inf_assoc, inf_eq_left.mpr
      (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hda)]
  calc
    σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
        σ.val (CollapseCohen.collapseEmbedding I d ⊓
          (CollapseCohen.collapseEmbedding I a ⊓ Γ)) := congrArg σ.val he
    _ = CollapseCohen.collapseEmbedding I d ⊓
        (CollapseCohen.collapseEmbedding I a ⊓ Γ) := by rw [map_inf, σ.property d, h]
    _ = CollapseCohen.collapseEmbedding I d ⊓ Γ := he.symm

/-- A countable family, including an empty family, has one simultaneous
local support. A dummy ground name ensures the condition itself is supported
even when there are no family entries. -/
theorem exists_local_simultaneous_support [Countable J]
    (e : J → bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (he : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (e j))
    (a : 𝔹_collapse.{0}) (ha : ⊥ < a) :
    ∃ d : 𝔹_collapse.{0}, ⊥ < d ∧ d ≤ a ∧
      ∃ S : Set I, S.Countable ∧ ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
        (∀ b : coordinateFactor S,
          σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
        σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
          CollapseCohen.collapseEmbedding I d ⊓ Γ ∧
        ∀ j, CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ mapName σ.val (e j) =ᴮ e j := by
  classical
  let e' : Option J → bSet (CollapseCohen.Algebra I) :=
    fun j => j.elim (check (∅ : PSet)) e
  have he' (j : Option J) : Γ ≤ ProductMemberDefinitions.definitionValue (e' j) := by
    cases j with
    | none => exact le_top.trans (check_definitionValue (I := I) (∅ : PSet)).ge
    | some j => exact he j
  let P : Option J → 𝔹_collapse.{0} → Prop := fun j d =>
    ∃ S : Set I, S.Countable ∧ ∀ σ : fixer (CollapseCohen.collapseEmbedding I),
      (∀ b : coordinateFactor S,
        σ.val (CollapseCohen.cohenEmbedding I b.val) = CollapseCohen.cohenEmbedding I b.val) →
      σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
        CollapseCohen.collapseEmbedding I d ⊓ Γ ∧
      CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ mapName σ.val (e' j) =ᴮ e' j
  have hmono : ∀ j c d, d ≤ c → ⊥ < d → P j c → P j d := by
    rintro j c d hdc _ ⟨S, hS, hfix⟩
    refine ⟨S, hS, fun σ hσ => ?_⟩
    obtain ⟨hΓ, hx⟩ := hfix σ hσ
    exact ⟨restrict_fixed_cut σ Γ c d hdc hΓ,
      (inf_le_inf_right Γ (OrderHomClass.monotone (CollapseCohen.collapseEmbedding I) hdc)).trans hx⟩
  have hdense : ∀ j c, ⊥ < c → c ≤ a → ∃ d, ⊥ < d ∧ d ≤ c ∧ P j d := by
    intro j c hc _
    exact exists_local_support (e' j) Γ (he' j) c hc
  obtain ⟨d, _, hd, hda, hp⟩ := LocalCertificateFusion.exists_common_refinement
    Flypitch.principalOpens_denseOmegaClosed P a ha hmono hdense
  choose S hS hfix using hp
  let T : Set I := ⋃ j : Option J, S j
  have hT : T.Countable := Set.countable_iUnion hS
  refine ⟨d, hd, hda, T, hT, fun σ hσ => ?_⟩
  have hall (j : Option J) := hfix j σ (fun b =>
    hσ ⟨b.val, b.property.mono (Set.subset_iUnion S j)⟩)
  exact ⟨(hall none).1, fun j => (hall (some j)).2⟩

/-- A relative automorphism locally fixing the condition and all inputs can
be patched to fix them on the whole original condition before covariance is
applied. The index type is arbitrary; no choice of input support occurs here. -/
theorem operation_fixed_on_cut
    (e : J → bSet (CollapseCohen.Algebra I)) (y : bSet (CollapseCohen.Algebra I))
    (Γ : CollapseCohen.Algebra I)
    (hy : ∀ σ : fixer (CollapseCohen.collapseEmbedding I), σ.val Γ = Γ →
      (∀ j, Γ ≤ mapName σ.val (e j) =ᴮ e j) → Γ ≤ mapName σ.val y =ᴮ y)
    (d : 𝔹_collapse.{0}) (σ : fixer (CollapseCohen.collapseEmbedding I))
    (hΓ : σ.val (CollapseCohen.collapseEmbedding I d ⊓ Γ) =
      CollapseCohen.collapseEmbedding I d ⊓ Γ)
    (he : ∀ j, CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ mapName σ.val (e j) =ᴮ e j) :
    CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ mapName σ.val y =ᴮ y := by
  let τ := RelativeConditionFixers.patch (CollapseCohen.collapseEmbedding I) d σ
  have hcut : CollapseCohen.collapseEmbedding I d ⊓ σ.val Γ =
      CollapseCohen.collapseEmbedding I d ⊓ Γ := by
    simpa only [map_inf, σ.property d] using hΓ
  have hτΓ : τ.val Γ = Γ := RelativeConditionFixers.patch_fixes_condition
    (CollapseCohen.collapseEmbedding I) d σ Γ hcut
  have hτe (j : J) : Γ ≤ mapName τ.val (e j) =ᴮ e j := by
    calc
      Γ = (Γ ⊓ CollapseCohen.collapseEmbedding I d) ⊔
          (Γ ⊓ (CollapseCohen.collapseEmbedding I d)ᶜ) := sup_inf_inf_compl.symm
      _ ≤ mapName τ.val (e j) =ᴮ e j := by
        apply sup_le
        · exact bv_trans (inf_le_right.trans (RelativeConditionFixers.patch_name_cut
            (CollapseCohen.collapseEmbedding I) d σ (e j)))
            ((le_inf inf_le_right inf_le_left).trans (he j))
        · have hcompl := RelativeConditionFixers.patch_name_compl_cut
            (CollapseCohen.collapseEmbedding I) d σ (e j)
          rw [map_compl'] at hcompl
          exact inf_le_right.trans hcompl
  exact bv_trans (bv_symm (inf_le_left.trans (RelativeConditionFixers.patch_name_cut
    (CollapseCohen.collapseEmbedding I) d σ y))) (inf_le_right.trans (hy τ hτΓ hτe))

/-- Any operation whose output respects relative automorphisms and Boolean
equality of a countable family of inputs preserves product definability.
Its covariance is required only on the original arbitrary condition. -/
theorem definitionValue_of_countable_parameters [Countable J]
    (e : J → bSet (CollapseCohen.Algebra I)) (y : bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I}
    (he : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (e j))
    (hy : ∀ σ : fixer (CollapseCohen.collapseEmbedding I), σ.val Γ = Γ →
      (∀ j, Γ ≤ mapName σ.val (e j) =ᴮ e j) → Γ ≤ mapName σ.val y =ᴮ y) :
    Γ ≤ ProductMemberDefinitions.definitionValue y := by
  apply (definitionValue_iff_local_support y Γ).mpr
  intro a ha
  obtain ⟨d, hd, hda, S, hS, hfix⟩ := exists_local_simultaneous_support e Γ he a ha
  refine ⟨d, hd, hda, S, hS, fun σ hσ => ?_⟩
  obtain ⟨hΓ, he'⟩ := hfix σ hσ
  exact ⟨hΓ, operation_fixed_on_cut e y Γ hy d σ hΓ he'⟩

section Families

variable {K : Type}

theorem mapName_familyName_eq (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I)
    (e : K → bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (he : ∀ j, Γ ≤ mapName σ (e j) =ᴮ e j) :
    Γ ≤ mapName σ (familyName e) =ᴮ familyName e := by
  change Γ ≤ (⨅ i, imp (σ ⊤) (⨆ j, ⊤ ⊓ (mapName σ (e i) =ᴮ e j))) ⊓
    (⨅ j, imp ⊤ (⨆ i, σ ⊤ ⊓ (mapName σ (e i) =ᴮ e j)))
  simp only [map_top, top_inf_eq, imp, compl_top, bot_sup_eq]
  exact le_inf (le_iInf fun i => le_iSup_of_le i (he i))
    (le_iInf fun i => le_iSup_of_le i (he i))

theorem definitionValue_family [Countable K]
    (e : K → bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (he : ∀ j, Γ ≤ ProductMemberDefinitions.definitionValue (e j)) :
    Γ ≤ ProductMemberDefinitions.definitionValue (familyName e) :=
  definitionValue_of_countable_parameters e (familyName e) he
    (fun σ _ h => mapName_familyName_eq σ.val e h)

theorem hereditary_family [Countable K]
    (e : K → bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (he : ∀ j, Γ ≤ ProductHereditary.hereditary (e j)) :
    Γ ≤ ProductHereditary.hereditary (familyName e) := by
  apply hereditary_of_members _
    (definitionValue_family e (fun j => (he j).trans (hereditary_le_definitionValue _)))
  intro z
  rw [mem_familyName, inf_iSup_eq]
  apply iSup_le
  intro j
  exact (le_inf (bv_symm inf_le_right) (inf_le_left.trans (he j))).trans
    (hereditary_ext (e j) z)

end Families

theorem definitionValue_unorderedPair
    (x y : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ ProductMemberDefinitions.definitionValue x)
    (hy : Γ ≤ ProductMemberDefinitions.definitionValue y) :
    Γ ≤ ProductMemberDefinitions.definitionValue ({x, y} : bSet (CollapseCohen.Algebra I)) := by
  let e : Bool → bSet (CollapseCohen.Algebra I) := fun b => if b then x else y
  have he : ∀ b, Γ ≤ ProductMemberDefinitions.definitionValue (e b) := by
    intro b
    cases b
    · exact hy
    · exact hx
  apply definitionValue_of_countable_parameters (I := I) (Γ := Γ) e
    ({x, y} : bSet (CollapseCohen.Algebra I)) he
  intro σ _ h
  change Γ ≤ mapName σ.val (bSet.insert1 x (bSet.insert1 y ∅)) =ᴮ
    bSet.insert1 x (bSet.insert1 y ∅)
  rw [Expanded.mapName_insert1, Expanded.mapName_insert1, Expanded.mapName_empty]
  exact eq_unordered_pair_of_eq (h true) (h false)

theorem definitionValue_orderedPair
    (x y : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ ProductMemberDefinitions.definitionValue x)
    (hy : Γ ≤ ProductMemberDefinitions.definitionValue y) :
    Γ ≤ ProductMemberDefinitions.definitionValue (pair x y) := by
  let e : Bool → bSet (CollapseCohen.Algebra I) := fun b => if b then x else y
  have he : ∀ b, Γ ≤ ProductMemberDefinitions.definitionValue (e b) := by
    intro b
    cases b
    · exact hy
    · exact hx
  apply definitionValue_of_countable_parameters (I := I) (Γ := Γ) e (pair x y) he
  intro σ _ h
  rw [Expanded.mapName_pair]
  exact pair_congr (h true) (h false)

theorem definitionValue_insert1
    (x y : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ ProductMemberDefinitions.definitionValue x)
    (hy : Γ ≤ ProductMemberDefinitions.definitionValue y) :
    Γ ≤ ProductMemberDefinitions.definitionValue (bSet.insert1 x y) := by
  let e : Bool → bSet (CollapseCohen.Algebra I) := fun b => if b then x else y
  have he : ∀ b, Γ ≤ ProductMemberDefinitions.definitionValue (e b) := by
    intro b
    cases b
    · exact hy
    · exact hx
  apply definitionValue_of_countable_parameters (I := I) (Γ := Γ) e (bSet.insert1 x y) he
  intro σ _ h
  rw [Expanded.mapName_insert1]
  exact bv_trans (subst_congr_insert1_left' (h true)) (subst_congr_insert1_right' (h false))

theorem hereditary_insert1
    (x y : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ ProductHereditary.hereditary x) (hy : Γ ≤ ProductHereditary.hereditary y) :
    Γ ≤ ProductHereditary.hereditary (bSet.insert1 x y) := by
  apply hereditary_of_members _
    (definitionValue_insert1 x y (hx.trans (hereditary_le_definitionValue x))
      (hy.trans (hereditary_le_definitionValue y)))
  intro z
  rw [show z ∈ᴮ bSet.insert1 x y = (z =ᴮ x) ⊔ (z ∈ᴮ y) from mem_insert1, inf_sup_left]
  apply sup_le
  · exact (le_inf (bv_symm inf_le_right) (inf_le_left.trans hx)).trans (hereditary_ext x z)
  · exact (le_inf (inf_le_left.trans hy) inf_le_right).trans (hereditary_transitive y z)

theorem hereditary_orderedPair
    (x y : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ ProductHereditary.hereditary x) (hy : Γ ≤ ProductHereditary.hereditary y) :
    Γ ≤ ProductHereditary.hereditary (pair x y) := by
  have h0 : Γ ≤ ProductHereditary.hereditary (∅ : bSet (CollapseCohen.Algebra I)) := by
    simpa only [check_empty_eq_empty] using
      (le_top.trans (ProductHereditary.check_hereditary (I := I) (∅ : PSet)).ge :
        Γ ≤ ProductHereditary.hereditary (check (∅ : PSet)))
  have hy0 := hereditary_insert1 y ∅ hy h0
  have hxy := hereditary_insert1 x (bSet.insert1 y ∅) hx hy0
  have hx0 := hereditary_insert1 x ∅ hx h0
  have hxy0 := hereditary_insert1 (bSet.insert1 x (bSet.insert1 y ∅)) ∅ hxy h0
  exact hereditary_insert1 (bSet.insert1 x ∅)
    (bSet.insert1 (bSet.insert1 x (bSet.insert1 y ∅)) ∅) hx0 hxy0

end Scotts.Cohen.ProductCountableDefinability
end Mod_Scotts_Cohen_ProductCountableDefinability

section Mod_Scotts_Cohen_ProductUniformizationAssembly
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Assembly from explicit local uniformizing witnesses

This is an assembly lemma, not a uniformization theorem. Its hypothesis
supplies a suitable actual graph below a dense collection of left conditions.
The ambient Boolean maximum principle assembles one actual graph below the
original arbitrary product condition. No maximum principle for a hereditary
model, global recipe enumeration, or local-witness existence is assumed or
claimed separately from that explicit hypothesis.
-/

namespace Scotts.Cohen.ProductUniformizationAssembly

set_option backward.isDefEq.respectTransparency false

open bSet Lattice collapse_algebra Scotts.Forcing ProductAlgebra
open scoped Flypitch

variable {I : Type}

local instance productUniformizationAssemblyTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- The actual graph assertions, with conullity over the enlarged product
bases. This value contains no implicit existence hypothesis. -/
noncomputable def uniformizingValue (R F : bSet (CollapseCohen.Algebra I)) :
    CollapseCohen.Algebra I :=
  ((ProductHereditary.hereditary F ⊓ is_func F) ⊓ (F ⊆ᴮ R)) ⊓
    ProductCategoryIdeal.nullValue (fun x => (⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ F)ᶜ)

private theorem is_func_ext :
    B_ext (is_func : bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I) :=
  B_ext_iInf (h := fun _ => B_ext_iInf (h := fun _ => B_ext_iInf (h := fun _ =>
    B_ext_iInf (h := fun _ => B_ext_imp
      (h₁ := B_ext_inf B_ext_mem_right B_ext_mem_right) (h₂ := B_ext_const)))))

theorem uniformizingValue_ext (R : bSet (CollapseCohen.Algebra I)) :
    B_ext (uniformizingValue R) := by
  apply B_ext_inf
  · exact B_ext_inf (B_ext_inf ProductHereditary.hereditary_ext is_func_ext) B_ext_subset_left
  · exact ProductCategoryIdeal.nullValue_parameter_ext (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun F x => (⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ F)ᶜ)
      (fun _ => B_ext_neg (h := B_ext_iSup (h := fun _ => B_ext_mem_right)))

/-- Dense left-local witnesses suffice to obtain one graph on the full
original condition. The local existence premise remains explicit. -/
theorem exists_uniformizingValue_of_left_local
    (R : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hlocal : ∀ a : 𝔹_collapse, ⊥ < a →
      ∃ d : 𝔹_collapse, ⊥ < d ∧ d ≤ a ∧ ∃ F : bSet (CollapseCohen.Algebra I),
        CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ uniformizingValue R F) :
    ∃ F : bSet (CollapseCohen.Algebra I), Γ ≤ uniformizingValue R F := by
  have hex : Γ ≤ ⨆ F : bSet (CollapseCohen.Algebra I), uniformizingValue R F := by
    apply FiniteCheck.le_of_locally_le
    intro Δ hΔ hΔΓ
    obtain ⟨a, b, ha, hb, hab⟩ := exists_positive_rectangle_below Δ hΔ
    obtain ⟨d, hd, hda, F, hF⟩ := hlocal a ha
    let Θ : CollapseCohen.Algebra I := rectangle d b
    have hΘ : ⊥ < Θ := (rectangle_pos_iff d b).mpr ⟨hd, hb⟩
    have hΘΔ : Θ ≤ Δ :=
      (inf_le_inf (OrderHomClass.monotone leftHom hda) le_rfl).trans hab
    refine ⟨Θ, hΘ, hΘΔ, ?_⟩
    exact ((le_inf inf_le_left (hΘΔ.trans hΔΓ)).trans hF).trans
      (le_iSup (fun F => uniformizingValue R F) F)
  obtain ⟨F, hF⟩ := maximum_principle (uniformizingValue R) (uniformizingValue_ext R)
  exact ⟨F, hex.trans_eq hF⟩

theorem exists_graph_of_left_local
    (R : bSet (CollapseCohen.Algebra I)) (Γ : CollapseCohen.Algebra I)
    (hlocal : ∀ a : 𝔹_collapse, ⊥ < a →
      ∃ d : 𝔹_collapse, ⊥ < d ∧ d ≤ a ∧ ∃ F : bSet (CollapseCohen.Algebra I),
        CollapseCohen.collapseEmbedding I d ⊓ Γ ≤ uniformizingValue R F) :
    ∃ F : bSet (CollapseCohen.Algebra I),
      Γ ≤ ProductHereditary.hereditary F ∧ Γ ≤ is_func F ∧ Γ ≤ F ⊆ᴮ R ∧
      Γ ≤ ProductCategoryIdeal.nullValue
        (fun x => (⨆ y : bSet (CollapseCohen.Algebra I), pair x y ∈ᴮ F)ᶜ) := by
  obtain ⟨F, hF⟩ := exists_uniformizingValue_of_left_local R Γ hlocal
  exact ⟨F, hF.trans (inf_le_left.trans (inf_le_left.trans inf_le_left)),
    hF.trans (inf_le_left.trans (inf_le_left.trans inf_le_right)),
    hF.trans (inf_le_left.trans inf_le_right), hF.trans inf_le_right⟩

end Scotts.Cohen.ProductUniformizationAssembly
end Mod_Scotts_Cohen_ProductUniformizationAssembly

section Mod_Scotts_Cohen_ProductODMemberDefinitions
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# Literal OD small-family members in the collapse-Cohen product

The OD assertion is the original internally quantified first-order formula.
The injection assertion and membership may hold on an arbitrary product
condition. Their consequence is the supported-filter definition predicate;
the collapse generic parameter remains explicit in that predicate.
-/

open Fol bSet collapse_algebra
open scoped Flypitch

namespace Scotts.Cohen.ProductODMemberDefinitions

open Scotts.Forcing

variable {I : Type} [Uncountable I]

local instance productODMemberDefinitionsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- Literal OD, internal smallness, and membership on any product condition
give an actual definition of the same arbitrary-rank member from a supported
filter and finitely many ground parameters. -/
theorem ordinal_defined_small_member_definitionValue
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (a : PSet) (ha : Cardinal.mk a.Type ≤ Cardinal.continuum)
    (A x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons A .nil) (Erdos501.FOL.tr Scotts.FOL.OrdinalDefinitions.definitionFormula) .nil)
    (hsmall : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (check a) (.cons A .nil)) injects_into_f .nil)
    (hx : Γ ≤ x ∈ᴮ A) : Γ ≤ ProductMemberDefinitions.definitionValue x := by
  apply FiniteCheck.le_of_locally_le
  intro Λ hΛ hΛΓ
  obtain ⟨Δ, hΔ, hΔΛ, hfix⟩ :=
    UniformOrdinalDefinitions.exists_local_definitionFormula_fixed A hΛ (hΛΓ.trans hdef)
  have hΔΓ := hΔΛ.trans hΛΓ
  obtain ⟨e, he⟩ := DefinableSmallFamilies.exists_familyName_of_injection_formula
    a A x (hΔΓ.trans hsmall) (hΔΓ.trans hx)
  refine ⟨Δ, hΔ, hΔΛ, ?_⟩
  apply RelativeLocalMemberSupport.locally_condition_invariant_member_definition
    hI ha e Δ A x hΔ he _ (hΔΓ.trans hx)
  intro σ hσ
  exact hfix σ.val hσ

/-- The same endpoint simultaneously bounds the actual Boolean membership
truth for every member. It makes no assertion that the family is hereditary. -/
theorem ordinal_defined_small_family_members
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (a : PSet) (ha : Cardinal.mk a.Type ≤ Cardinal.continuum)
    (A : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons A .nil) (Erdos501.FOL.tr Scotts.FOL.OrdinalDefinitions.definitionFormula) .nil)
    (hsmall : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (check a) (.cons A .nil)) injects_into_f .nil) :
    Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue A := by
  apply le_iInf
  intro x
  rw [← _root_.deduction]
  exact ordinal_defined_small_member_definitionValue hI a ha A x
    (inf_le_left.trans hdef) (inf_le_left.trans hsmall) inf_le_right

end Scotts.Cohen.ProductODMemberDefinitions
end Mod_Scotts_Cohen_ProductODMemberDefinitions

section Mod_Scotts_Cohen_BooleanBitConstancy
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-
Copyright (c) 2026 Elliot Glazer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! Local constancy of an actual Boolean bit on subcylinders. Countable
support and full-automorphism covariance supply local decision; the two bit
values cover every condition. No choice of ordinary generic points is used. -/

namespace Scotts.Cohen

open bSet Lattice Scotts.Forcing OpenReading
open scoped Flypitch

variable {β : Type} [NontrivialCompleteBooleanAlgebra β]

theorem bitPattern_mapName (σ : β ≃o β) (r : bSet β) (p : Condition ℕ) :
    bitPattern (nameBits (mapName σ r)) p = σ (bitPattern (nameBits r) p) := by
  rw [← patternValue_eq_bitPattern, patternValue_check, ← patternValue_eq_bitPattern,
    patternValue_check, map_inf, map_iInf, map_iInf]
  simp only [nameBits_mapName, map_compl']

noncomputable def bitChoice (k : Bool) (a : β) : β := if k then a else aᶜ

theorem bitChoice_agreement (k : Bool) (a : β) :
    bitChoice k a = _root_.biimp a (if k then ⊤ else ⊥) := by
  cases k <;> simp [bitChoice, _root_.biimp, imp]

variable {I : Type} [Uncountable I]

/-- A countable ground cover by local constant-bit assertions, refined
inside any prescribed cylinder. The displayed supremum has value top. -/
theorem local_bit_constancy_of_support (S : Set I) (hS : S.Countable)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) → ∀ r, E (mapName σ r) = σ (E r))
    (p : Condition ℕ) :
    (⊤ : Algebra I) ≤ ⨆ k : Bool, ⨆ q : Subpattern I p,
      categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓ (bitChoice k (E r))ᶜ) := by
  classical
  let L := fun k r => bitPattern (nameBits r) p ⊓ bitChoice k (E r)
  have hLE (k : Bool) : B_ext (L k) := by
    apply B_ext_inf (bitPattern_ext_real p)
    cases k
    · exact B_ext_neg (h := hE)
    · exact hE
  have hLC (k : Bool) : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) → ∀ r,
      L k (mapName σ r) = σ (L k r) := by
    intro σ hσ r
    dsimp only [L]
    rw [bitPattern_mapName, hcov σ hσ, map_inf]
    cases k <;> simp only [bitChoice, Bool.false_eq_true, ite_false, ite_true, map_compl']
  have hcover : (fun r => L false r ⊔ L true r) = fun r => bitPattern (nameBits r) p := by
    funext r
    dsimp only [L, bitChoice]
    simp only [Bool.false_eq_true, ite_false, ite_true, ← inf_sup_left,
      compl_sup_eq_top, inf_top_eq]
  have hnull : categoryNullValue (L false) ⊓ categoryNullValue (L true) = ⊥ := by
    rw [← categoryNullValue_sup, hcover, categoryNullValue_pattern_eq_bot]
  have htop : (⊤ : Algebra I) ≤ ⨆ k : Bool, (categoryNullValue (L k))ᶜ := by
    calc
      ⊤ = (categoryNullValue (L false) ⊓ categoryNullValue (L true))ᶜ := by
        rw [hnull, compl_bot]
      _ = (categoryNullValue (L false))ᶜ ⊔ (categoryNullValue (L true))ᶜ := compl_inf
      _ ≤ _ := sup_le (le_iSup (fun k : Bool => (categoryNullValue (L k))ᶜ) false)
        (le_iSup (fun k : Bool => (categoryNullValue (L k))ᶜ) true)
  apply htop.trans
  apply iSup_le
  intro k
  apply le_iSup_of_le k
  have hlocal := category_local_decision_subpattern (⊤ : Algebra I) p (L k)
    (fun r => (top_inf_eq _).le.trans inf_le_left)
    (category_local_decision_of_support S hS (L k) (hLE k) (hLC k))
  rw [top_inf_eq] at hlocal
  apply hlocal.trans
  apply iSup_mono
  intro q
  exact categoryNullValue_antitone (fun r =>
    inf_le_inf_left _ (compl_le_compl (show L k r ≤ bitChoice k (E r) from inf_le_right)))

theorem local_bit_agreement_of_support (S : Set I) (hS : S.Countable)
    (E : bSet (Algebra I) → Algebra I) (hE : B_ext E)
    (hcov : ∀ σ : Algebra I ≃o Algebra I,
      (∀ c : coordinateFactor S, σ c.val = c.val) → ∀ r, E (mapName σ r) = σ (E r))
    (p : Condition ℕ) :
    (⊤ : Algebra I) ≤ ⨆ k : Bool, ⨆ q : Subpattern I p,
      categoryNullValue (fun r => bitPattern (nameBits r) q.val ⊓
        (_root_.biimp (E r) (if k then ⊤ else ⊥))ᶜ) := by
  simpa only [bitChoice_agreement] using local_bit_constancy_of_support S hS E hE hcov p

end Scotts.Cohen
end Mod_Scotts_Cohen_BooleanBitConstancy


