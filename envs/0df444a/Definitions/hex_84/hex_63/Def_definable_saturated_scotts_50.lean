-- Prove2me | Definitions.hex_84.hex_63.Def_definable_saturated_scotts_50
-- name    : definable_saturated_scotts_50
-- status  : Definition
-- author  : @kmehltretter82
-- created : 2026-11-30T05:00:38.697987+00:00
-- url     : https://prove2.me/theorems/8463dc22-7ddd-5905-804f-72c241e273a9
-- title:
--   Definable saturated arithmetic: forcing and category library (part 50)
-- statement:
--   Part 50 of the Collapse-Cohen forcing, internal saturated ultrapower, and hereditary category-obstruction development proving the relative consistency of CH with a definable saturated arithmetic isomorphism type having no ordinal-definable copy.
--
--   Includes topologically ordered modules: Scotts.Cohen.ProductHereditaryCopySaturation, Scotts.Cohen.ProductHereditaryCandidate, Scotts.Cohen.ProductHereditaryGraphEvaluation, Scotts.Cohen.ProductHereditaryPositionSet, Scotts.Cohen.ProductHereditaryRealCoding, Scotts.Cohen.ProductHereditaryHalvingGraph, Scotts.Cohen.ProductHereditaryPositionDefault, Scotts.Cohen.ProductHereditaryPrefixBounds, ... (12 modules).
--
--   **Formalization Note.** Ported under Apache-2.0 from Elliot Glazer's `definable-saturated` (commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`), reusing `Def_definable_saturated_arithmetic` and `Def_CH_Cohen_Library10`.
-- source:
--   https://github.com/elliotglazer/definable-saturated/tree/e683bba9e758323b43dd1d6206ed2f6fc9510f06/Scotts

import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_da.hex_77.Def_definable_saturated_erdos501
import Definitions.hex_65.hex_f7.Def_definable_saturated_scotts_49
import Mathlib.Algebra.Group.Subgroup.Defs
import Mathlib.Algebra.Order.Group.End
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Preimage
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Order
import Mathlib.Data.List.Basic
import Mathlib.Data.List.OfFn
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

section Mod_Scotts_Cohen_ProductHereditaryCopySaturation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Ambient internal countable saturation transfers to the whole-fiber
arithmetic copy. The quantified type sequences, syntax codes, finite arities,
and parameter assignments are arbitrary names. -/

open Fol bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductDefinitionCodes

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth ArithmeticRowValues
open ProductHereditaryCodeCatalogue
open InternalSaturatedUltrapower SaturationExtraction AssignmentLocalization ArithmeticOperations

variable {I : Type}

theorem realize_copy_sequence (C : Code (CollapseCohen.Algebra I)) (B R P : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hR : Γ ≤ is_function omega P R)
    (hP : Γ ≤ ⨅ r : bSet (CollapseCohen.Algebra I), imp (r ∈ᴮ P) (validRow (arithmeticCopy C B).domain r))
    (hfin : Γ ≤ ⨅ k : bSet (CollapseCohen.Algebra I), imp (k ∈ᴮ omega)
      (⨆ x : bSet (CollapseCohen.Algebra I), (x ∈ᴮ (arithmeticCopy C B).domain) ⊓ rowsHold (arithmeticCopy C B) R k x)) :
    Γ ≤ ⨆ x : bSet (CollapseCohen.Algebra I), (x ∈ᴮ (arithmeticCopy C B).domain) ⊓
      rowsHold (arithmeticCopy C B) R omega x := by
  classical
  let r : ℕ → bSet (CollapseCohen.Algebra I) := fun n => function_eval hR (numeral n) (le_top.trans (numeral_mem_omega n))
  have he (n : ℕ) : Γ ≤ pair (numeral n) (r n) ∈ᴮ R := function_eval_pair_mem
  have hr (n : ℕ) : Γ ≤ validRow (arithmeticCopy C B).domain (r n) :=
    (le_inf (hP.trans (iInf_le _ (r n))) function_eval_mem_codomain).trans bv_imp_elim
  choose s hs using fun n => exists_rowPullback C B (r n) hc hC (hr n)
  have hfinit : ∀ k : ℕ, ∃ x : bSet (CollapseCohen.Algebra I), Γ ≤ x ∈ᴮ C.domain ∧
      ∀ i ≤ k, Γ ≤ ArithmeticRowValues.rowTruth C (s i) x := by
    intro k
    have hex : Γ ≤ ⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ (arithmeticCopy C B).domain) ⊓
        rowsHold (arithmeticCopy C B) R (numeral (k + 1)) y :=
      (le_inf (hfin.trans (iInf_le _ (numeral (k + 1))))
        (le_top.trans (numeral_mem_omega (k + 1)))).trans bv_imp_elim
    obtain ⟨y, hy⟩ := exists_convert hex (B_ext_inf B_ext_mem_left (rowsHold_ext (arithmeticCopy C B) R _))
    obtain ⟨x, hx, hyx⟩ := carrier_representative (hy.trans inf_le_left)
    refine ⟨x, hx, ?_⟩
    intro i hi
    have hri : Γ ≤ ArithmeticRowValues.rowTruth (arithmeticCopy C B) (r i) y :=
      rowsHold_entry (hy.trans inf_le_right)
        (le_top.trans (check_mem (PSet.ofNat_mem_of_lt (Nat.lt_succ_of_le hi)))) (he i)
    have hrf : Γ ≤ ArithmeticRowValues.rowTruth (arithmeticCopy C B) (r i) (fiber B x) :=
      bv_rw' (bv_symm hyx) (h_congr := rowTruth_ext_value (arithmeticCopy C B) (r i)) (H_new := hri)
    exact ((le_inf le_rfl hrf).trans_eq (rowPullback_truth C B (r i) (s i) x (hs i) hx).symm).trans inf_le_right
  obtain ⟨x, hx, hreal⟩ := realize_row_names C s hsat (fun i => (hs i).trans inf_le_left) hfinit
  apply le_iSup_of_le (fiber B x)
  apply le_inf (hx.trans (fiber_mem_carrier C.domain B x))
  apply rowsHold_of_numerals hR r he
  intro i
  exact ((le_inf le_rfl (hreal i)).trans_eq (rowPullback_truth C B (r i) (s i) x (hs i) hx)).trans inf_le_right

private theorem local_iSup {ι : Type*} (f : ι → CollapseCohen.Algebra I) {Γ : CollapseCohen.Algebra I} (hΓ : ⊥ < Γ)
    (h : Γ ≤ ⨆ i, f i) : ∃ i Δ, ⊥ < Δ ∧ Δ ≤ Γ ∧ Δ ≤ f i := by
  obtain ⟨i, hi⟩ := nonzero_inf_of_nonzero_le_supr hΓ h
  exact ⟨i, Γ ⊓ f i, hi, inf_le_left, inf_le_right⟩

/-- The complete internally quantified saturation predicate is invariant
under the actual all-codes arithmetic copy, at arbitrary conditions. -/
theorem arithmeticCopy_saturated (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) (hsat : Γ ≤ ArithmeticRowValues.saturated C) :
    Γ ≤ ArithmeticRowValues.saturated (arithmeticCopy C B) := by
  apply le_iInf; intro R; rw [← _root_.deduction, ← _root_.deduction]
  apply FiniteCheck.le_of_locally_le; intro Δ hΔ hle
  obtain ⟨P, Θ, hΘ, hΘΔ, hP⟩ := local_iSup _ hΔ (hle.trans (inf_le_left.trans inf_le_right))
  have hΘΓ := hΘΔ.trans (hle.trans (inf_le_left.trans inf_le_left))
  exact ⟨Θ, hΘ, hΘΔ, realize_copy_sequence C B R P (hΘΓ.trans hc) (hΘΓ.trans hC) (hΘΓ.trans hsat)
    ((hP.trans inf_le_right).trans (assignmentValue_le_is_function _ _ _))
    (hP.trans inf_le_left) (hΘΔ.trans (hle.trans inf_le_right))⟩

set_option backward.isDefEq.respectTransparency false in
theorem arithmeticCopy_saturatedFormula (C : Code (CollapseCohen.Algebra I)) (B : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ covers C.domain B) (hC : Γ ≤ valid C) (hsat : Γ ≤ ArithmeticRowValues.saturated C) :
    Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (.cons (arithmeticCopy C B).mul (.cons (arithmeticCopy C B).add (.cons (arithmeticCopy C B).one
        (.cons (arithmeticCopy C B).zero (.cons (arithmeticCopy C B).domain .nil)))))
      (Erdos501.FOL.tr Scotts.Arithmetic.Saturation.saturatedFormula) .nil := by
  rw [ArithmeticRowValues.saturatedFormula_realize]
  exact arithmeticCopy_saturated C B hc hC hsat

end Scotts.Cohen.ProductDefinitionCodes
end Mod_Scotts_Cohen_ProductHereditaryCopySaturation

section Mod_Scotts_Cohen_ProductHereditaryCandidate
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-!
# From the original OD candidate to hereditary arithmetic fields

The actual whole-fiber bijection transports ambient arithmetic truth and
saturation. Its elementary map is composed with the original natural-number
embedding by a genuine named graph. Locally hereditary fields are then mixed
with the empty set outside the original condition, giving globally hereditary
field names with the same local literal arithmetic assertions. No hereditary
model interpretation or hereditary-internal saturation is assumed.
-/

open Fol bSet Lattice Erdos501.FOL
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryCandidate

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth ProductHereditary ProductDefinitionCodes
open ProductHereditaryCodeCatalogue ProductODPresentations
open Scotts.Arithmetic.SaturatedExtensions

variable {I : Type}

theorem pair_components (a b : bSet (CollapseCohen.Algebra I)) :
    hereditary (pair a b) ≤ hereditary a ⊓ hereditary b := by
  have hp : (⊤ : CollapseCohen.Algebra I) ≤
      ({a, b} : bSet (CollapseCohen.Algebra I)) ∈ᴮ pair a b := by
    simp only [pair, mem_insert1, mem_singleton_bSet, bv_eq_refl, top_sup_eq,
      sup_top_eq, le_refl]
  have hab := (le_inf le_rfl (le_top.trans hp)).trans
    (hereditary_transitive (pair a b) ({a, b} : bSet (CollapseCohen.Algebra I)))
  have ha : (⊤ : CollapseCohen.Algebra I) ≤
      a ∈ᴮ ({a, b} : bSet (CollapseCohen.Algebra I)) := by
    simp only [mem_insert1, bv_eq_refl, top_sup_eq, le_refl]
  have hb : (⊤ : CollapseCohen.Algebra I) ≤
      b ∈ᴮ ({a, b} : bSet (CollapseCohen.Algebra I)) := by
    simp only [mem_insert1, mem_singleton_bSet, bv_eq_refl, top_sup_eq, sup_top_eq, le_refl]
  exact le_inf ((le_inf hab (le_top.trans ha)).trans (hereditary_transitive _ _))
    ((le_inf hab (le_top.trans hb)).trans (hereditary_transitive _ _))

theorem fields_hereditary (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (h : Γ ≤ hereditary (presentation C)) :
    ∀ i, Γ ≤ hereditary (fields C i) := by
  have h₀ := h.trans (pair_components C.domain _)
  have h₁ := h₀.trans (inf_le_right.trans (pair_components C.zero _))
  have h₂ := h₁.trans (inf_le_right.trans (pair_components C.one _))
  have h₃ := h₂.trans (inf_le_right.trans (pair_components C.add C.mul))
  intro i
  fin_cases i
  · exact h₀.trans inf_le_left
  · exact h₁.trans inf_le_left
  · exact h₂.trans inf_le_left
  · exact h₃.trans inf_le_left
  · exact h₃.trans inf_le_right

/-- An actual globally hereditary name represents the original local name
on exactly the same condition; its off-condition value is the empty set. -/
theorem local_completion (x : bSet (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hx : Γ ≤ hereditary x) :
    ∃ y : bSet (CollapseCohen.Algebra I), (⊤ : CollapseCohen.Algebra I) ≤ hereditary y ∧
      Γ ≤ y =ᴮ x := by
  let y := two_term_mixture Γ Γᶜ inf_compl_eq_bot x (∅ : bSet (CollapseCohen.Algebra I))
  obtain ⟨hyx, hy0⟩ := mixing_lemma_two_term Γ Γᶜ inf_compl_eq_bot x
    (∅ : bSet (CollapseCohen.Algebra I))
  have h0 : (⊤ : CollapseCohen.Algebra I) ≤ hereditary (∅ : bSet (CollapseCohen.Algebra I)) := by
    simpa only [check_empty_eq_empty] using
      (ProductHereditary.check_hereditary (I := I) (∅ : PSet)).ge
  have hΓ : Γ ≤ hereditary y :=
    (le_inf (bv_symm hyx) hx).trans (hereditary_ext x y)
  have hc : Γᶜ ≤ hereditary y :=
    (le_inf (bv_symm hy0) (le_top.trans h0)).trans (hereditary_ext ∅ y)
  refine ⟨y, ?_, hyx⟩
  rw [← sup_compl_eq_top (x := Γ)]
  exact sup_le hΓ hc

theorem exists_global_code (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (h : Γ ≤ hereditary (presentation C)) :
    ∃ D : Code (CollapseCohen.Algebra I),
      (∀ i, (⊤ : CollapseCohen.Algebra I) ≤ hereditary (fields D i)) ∧
      ∀ i, Γ ≤ fields C i =ᴮ fields D i := by
  have hf := fields_hereditary C h
  obtain ⟨d, hdH, hd⟩ := local_completion C.domain (hf 0)
  obtain ⟨z, hzH, hz⟩ := local_completion C.zero (hf 1)
  obtain ⟨o, hoH, ho⟩ := local_completion C.one (hf 2)
  obtain ⟨a, haH, ha⟩ := local_completion C.add (hf 3)
  obtain ⟨m, hmH, hm⟩ := local_completion C.mul (hf 4)
  refine ⟨⟨d, z, o, a, m⟩, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hdH
    · exact hzH
    · exact hoH
    · exact haH
    · exact hmH
  · intro i
    fin_cases i
    · exact bv_symm hd
    · exact bv_symm hz
    · exact bv_symm ho
    · exact bv_symm ha
    · exact bv_symm hm

def context (C : Code (CollapseCohen.Algebra I)) : DVec (bSet (CollapseCohen.Algebra I)) 5 :=
  .cons C.mul (.cons C.add (.cons C.one (.cons C.zero (.cons C.domain .nil))))

theorem formula_transfer (C D : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (he : ∀ i, Γ ≤ fields C i =ᴮ fields D i)
    (p : Erdos501.FOL.L.BoundedFormula Empty 5)
    (hp : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (context C) (tr p) .nil) :
    Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (context D) (tr p) .nil := by
  have henv : Γ ≤ ⨅ i : Fin 5, (V (CollapseCohen.Algebra I)).eq
      ((context C).nth i.val i.isLt) ((context D).nth i.val i.isLt) := by
    apply le_iInf
    intro i
    fin_cases i
    · exact he 4
    · exact he 3
    · exact he 2
    · exact he 1
    · exact he 0
  exact (le_inf henv hp).trans
    (boolean_realize_bounded_formula_congr (S := V (CollapseCohen.Algebra I))
      inferInstance _ _ (tr p) .nil)

noncomputable def extensionValue (C : Code (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
    (context C) (tr saturatedExtensionFormula) .nil

theorem extensionValue_realize (C : Code (CollapseCohen.Algebra I)) :
    extensionValue C = valid C ⊓
      ((⨆ f : bSet (CollapseCohen.Algebra I), ElementaryMapValues.value canonical C f) ⊓
        ArithmeticRowValues.saturated C) := by
  unfold extensionValue context
  rw [saturatedExtensionFormula, tr_inf, tr_inf,
    boolean_realize_bounded_formula_and, boolean_realize_bounded_formula_and,
    validFormula_realize, NaturalEmbeddingValues.naturalEmbeddingFormula_realize,
    ArithmeticRowValues.saturatedFormula_realize]

/-- The actual copied domain retains full ambient saturation, and the
canonical elementary embedding is obtained by graph composition. -/
theorem exists_local_copy [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ CandidateValues.value C)
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (context C) (tr (Scotts.FOL.Composition.predicateF
        Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil) :
    ∃ B f : bSet (CollapseCohen.Algebra I), Γ ≤ covers C.domain B ∧
      Γ ≤ hereditary (presentation (arithmeticCopy C B)) ∧
      Γ ≤ valid (arithmeticCopy C B) ∧
      Γ ≤ ArithmeticRowValues.saturated (arithmeticCopy C B) ∧
      Γ ≤ ElementaryMapValues.value canonical (arithmeticCopy C B) f := by
  obtain ⟨hd, hm⟩ := candidate_presentation_definability hI C hc hdef
  have hmem : Γ ≤ HereditaryPredicates.allValue ProductMemberDefinitions.definitionValue C.domain := by
    apply le_iInf
    intro x
    rw [← _root_.deduction]
    exact hm x
  have hvalid := hc.trans (CandidateValues.valid_of_candidate C)
  obtain ⟨B, _, hcover, hher, hv, _⟩ := exists_hereditary_arithmetic_copy
    C hvalid (hd 0) (hd 3) (hd 4) hmem
  obtain ⟨f, hf⟩ := NaturalEmbeddingValues.exists_elementary_graph_of_candidate C hc
  obtain ⟨g, hg⟩ := ElementaryMapComposition.value_comp hf (carrierMap_elementary C B hcover hvalid)
  exact ⟨B, g, hcover, hher, hv,
    arithmeticCopy_saturated C B hcover hvalid (hc.trans (CandidateValues.saturated_of_candidate C)), hg⟩

/-- The original OD candidate yields globally hereditary field names
satisfying the original ambient saturated-extension formula on the unchanged
condition. This makes no hereditary-internal satisfaction assertion. -/
theorem exists_hereditary_extension [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ CandidateValues.value C)
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (context C) (tr (Scotts.FOL.Composition.predicateF
        Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil) :
    ∃ D : Code (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ hereditary (presentation D) ∧ Γ ≤ extensionValue D := by
  obtain ⟨B, f, _, hher, hv, hs, hf⟩ := exists_local_copy hI C hc hdef
  obtain ⟨D, hDH, he⟩ := exists_global_code (arithmeticCopy C B) hher
  have hcopy : Γ ≤ extensionValue (arithmeticCopy C B) := by
    rw [extensionValue_realize]
    exact le_inf hv (le_inf (le_iSup_of_le f hf) hs)
  refine ⟨D, presentation_hereditary D (hDH 0) (hDH 1) (hDH 2) (hDH 3) (hDH 4), ?_⟩
  exact formula_transfer (arithmeticCopy C B) D he saturatedExtensionFormula hcopy

/-- A directly usable arithmetic interface: globally hereditary fields,
actual ambient validity and full saturation, and an actual elementary map
from the canonical naturals, all below the original condition. -/
theorem exists_hereditary_candidate [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (C : Code (CollapseCohen.Algebra I)) {Γ : CollapseCohen.Algebra I}
    (hc : Γ ≤ CandidateValues.value C)
    (hdef : Γ ≤ boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (context C) (tr (Scotts.FOL.Composition.predicateF
        Scotts.FOL.OrdinalDefinitions.definitionFormula ![Scotts.FOL.ScottStatement.presentationT] 5)) .nil) :
    ∃ (D : Code (CollapseCohen.Algebra I)) (f : bSet (CollapseCohen.Algebra I)),
      (∀ i, (⊤ : CollapseCohen.Algebra I) ≤ hereditary (fields D i)) ∧
      Γ ≤ valid D ∧ Γ ≤ ArithmeticRowValues.saturated D ∧
      Γ ≤ ElementaryMapValues.value canonical D f := by
  obtain ⟨D, hH, hD⟩ := exists_hereditary_extension hI C hc hdef
  rw [extensionValue_realize] at hD
  obtain ⟨f, hf⟩ := exists_convert (hD.trans (inf_le_right.trans inf_le_left))
    (NaturalEmbeddingValues.value_graph_ext canonical D)
  exact ⟨D, f, fields_hereditary D hH, hD.trans inf_le_left,
    hD.trans (inf_le_right.trans inf_le_right), hf⟩

end Scotts.Cohen.ProductHereditaryCandidate
end Mod_Scotts_Cohen_ProductHereditaryCandidate

section Mod_Scotts_Cohen_ProductHereditaryGraphEvaluation
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual globally hereditary graph outputs in the collapse--Cohen
product. A selected output attains the entire Boolean domain value of the
input; completion away from that value uses the empty set. No hereditary
model interpretation or global totality of the graph is required. -/

namespace Scotts.Cohen.ProductHereditaryGraphEvaluation

open bSet Lattice Scotts.Forcing ProductHereditary ProductHereditaryCandidate
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open Scotts.Arithmetic.SyntaxTrees
open scoped Flypitch

variable {I : Type}

local notation "B₀" => CollapseCohen.Algebra I

theorem exists_hereditary_graph_value (F r : bSet B₀)
    (hF : (⊤ : B₀) ≤ hereditary F) :
    ∃ a : bSet B₀, (⊤ : B₀) ≤ hereditary a ∧
      (⨆ y : bSet B₀, pair r y ∈ᴮ F) = pair r a ∈ᴮ F := by
  obtain ⟨x, hx⟩ := maximum_principle (fun y : bSet B₀ => pair r y ∈ᴮ F)
    B_ext_pair_mem_right
  have hxH : (⨆ y : bSet B₀, pair r y ∈ᴮ F) ≤ hereditary x :=
    ((le_inf (le_top.trans hF) hx.le).trans (hereditary_transitive F _)).trans
      ((pair_components r x).trans inf_le_right)
  obtain ⟨a, haH, ha⟩ := local_completion x hxH
  refine ⟨a, haH, le_antisymm ?_ (le_iSup (fun y : bSet B₀ => pair r y ∈ᴮ F) a)⟩
  exact (le_inf (bv_symm ha) hx.le).trans (B_ext_pair_mem_right x a)

theorem exists_hereditary_graph_value_in (F Y r : bSet B₀)
    (hF : (⊤ : B₀) ≤ hereditary F) {Γ : B₀}
    (hY : ∀ y : bSet B₀, Γ ⊓ (pair r y ∈ᴮ F) ≤ y ∈ᴮ Y) :
    ∃ a : bSet B₀, (⊤ : B₀) ≤ hereditary a ∧
      (⨆ y : bSet B₀, pair r y ∈ᴮ F) = pair r a ∈ᴮ F ∧
      Γ ⊓ (⨆ y : bSet B₀, pair r y ∈ᴮ F) ≤ a ∈ᴮ Y := by
  obtain ⟨a, haH, ha⟩ := exists_hereditary_graph_value F r hF
  exact ⟨a, haH, ha, by rw [ha]; exact hY a⟩

/-- The same actual output evaluates every guarded arithmetic query on
the full Boolean domain of the input. -/
theorem exists_hereditary_graphQuery_value (C : Code B₀) (F r : bSet B₀)
    (hF : (⊤ : B₀) ≤ hereditary F) (hf : (⊤ : B₀) ≤ is_func F) :
    ∃ a : bSet B₀, (⊤ : B₀) ≤ hereditary a ∧
      (⨆ y : bSet B₀, pair r y ∈ᴮ F) = pair r a ∈ᴮ F ∧
      ∀ (p : FormulaTree) (n : ℕ) (v : Fin n → bSet B₀) (Γ : B₀),
        Γ ≤ (⨆ y : bSet B₀, pair r y ∈ᴮ F) →
        Γ ⊓ graphQuery C F p v r = Γ ⊓ guardedTruth C p (Fin.snoc v a) := by
  obtain ⟨a, haH, ha⟩ := exists_hereditary_graph_value F r hF
  refine ⟨a, haH, ha, fun p n v Γ hΓ => ?_⟩
  exact graphQuery_eq_guardedTruth C F p v r a (le_top.trans hf) (hΓ.trans ha.le)

/-- Local literal functionality supplies a globally hereditary value in
the stated range, retaining the original condition. -/
theorem select_value (F X Y r : bSet B₀) (hF : (⊤ : B₀) ≤ hereditary F)
    {Γ : B₀} (hf : Γ ≤ is_function X Y F) (hr : Γ ≤ r ∈ᴮ X) :
    ∃ a : bSet B₀, (⊤ : B₀) ≤ hereditary a ∧
      (Γ ≤ pair r a ∈ᴮ F) ∧ (Γ ≤ a ∈ᴮ Y) := by
  obtain ⟨a, haH, ha⟩ := exists_hereditary_graph_value F r hF
  have ht : Γ ≤ ⨆ y : bSet B₀, (y ∈ᴮ Y) ⊓ (pair r y ∈ᴮ F) :=
    (le_inf (hf.trans (inf_le_left.trans (inf_le_right.trans (iInf_le _ r)))) hr).trans
      bv_imp_elim
  have hp : Γ ≤ pair r a ∈ᴮ F :=
    (ht.trans (iSup_mono (fun _ => inf_le_right))).trans ha.le
  exact ⟨a, haH, hp, (mem_prod_iff.mp (mem_of_mem_subset (hf.trans inf_le_right) hp)).2⟩

end Scotts.Cohen.ProductHereditaryGraphEvaluation
end Mod_Scotts_Cohen_ProductHereditaryGraphEvaluation

section Mod_Scotts_Cohen_ProductHereditaryPositionSet
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual hereditary nonstandard power positions in the collapse-Cohen
product. The original ambient elementary graph and condition are retained;
no hereditary-model semantics or ambient CH is assumed. -/

namespace Scotts.Cohen.ProductHereditaryPositionSet

open Set bSet Lattice Scotts.Forcing
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance BooleanOrderTypes
open BooleanPowerTwoPositions BooleanNonstandardCoinitiality ElementaryMapExtraction
open ProductODPresentations
open scoped Flypitch

set_option backward.isDefEq.respectTransparency false

variable {I : Type}

noncomputable def guard (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    (x : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  guardedTruth C powerTree ![x] ⊓ ⨅ n : ℕ,
    guardedTruth C (lessAt (0 : Fin 2) 1) ![e n, x]

theorem guard_ext (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I)) : B_ext (guard C e) := by
  apply B_ext_inf
  · intro x y
    exact (guardedTruth_congr C powerTree ![x] ![y] (Γ := x =ᴮ y)
      (by intro i; fin_cases i; exact le_rfl)).le.trans inf_le_right
  · apply B_ext_iInf
    intro n x y
    exact (guardedTruth_congr C (lessAt (0 : Fin 2) 1) ![e n, x] ![e n, y]
      (Γ := x =ᴮ y) (by intro i; fin_cases i; exact bv_refl; exact le_rfl)).le.trans inf_le_right

noncomputable def set (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  comprehend (guard C e) C.domain

theorem mem_set (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I)) (x : bSet (CollapseCohen.Algebra I)) :
    x ∈ᴮ set C e = (x ∈ᴮ C.domain) ⊓ guard C e x :=
  BooleanRelations.mem_comprehend_eq _ (guard_ext C e) _ _

theorem mem_set_le_position (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    (x : bSet (CollapseCohen.Algebra I)) : x ∈ᴮ set C e ≤ position C e x := by
  rw [mem_set]
  apply le_inf inf_le_left
  apply le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
  apply le_iInf
  intro n
  exact inf_le_right.trans (inf_le_right.trans ((iInf_le _ n).trans inf_le_right))

theorem position_le_mem_set (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I} (he : ∀ n, Γ ≤ e n ∈ᴮ C.domain) (x : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ position C e x ≤ x ∈ᴮ set C e := by
  rw [mem_set]
  have hx : Γ ⊓ position C e x ≤ x ∈ᴮ C.domain := inf_le_right.trans inf_le_left
  refine le_inf hx (le_inf ?_ ?_)
  · apply le_inf
    · apply le_iInf; intro i; fin_cases i; exact hx
    · exact inf_le_right.trans (inf_le_right.trans inf_le_left)
  · apply le_iInf
    intro n
    apply le_inf
    · apply le_iInf
      intro i
      fin_cases i
      · exact inf_le_left.trans (he n)
      · exact hx
    · exact inf_le_right.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ n)))

theorem mem_set_eq_below (C : Code (CollapseCohen.Algebra I)) (e : ℕ → bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I} (he : ∀ n, Γ ≤ e n ∈ᴮ C.domain) (x : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ (x ∈ᴮ set C e) = Γ ⊓ position C e x :=
  le_antisymm (inf_le_inf_left _ (mem_set_le_position C e x))
    (le_inf inf_le_left (position_le_mem_set C e he x))

theorem guard_covariance (σ : CollapseCohen.Algebra I ≃o CollapseCohen.Algebra I) (C : Code (CollapseCohen.Algebra I))
    (e : ℕ → bSet (CollapseCohen.Algebra I))
    (hC : BooleanArithmeticCodeCongruence.EqualFields ⊤ (BooleanArithmeticAutomorphisms.mapCode σ C) C)
    (he : ∀ n, (⊤ : CollapseCohen.Algebra I) ≤ mapName σ (e n) =ᴮ e n) (x : bSet (CollapseCohen.Algebra I)) :
    guard C e (mapName σ x) = σ (guard C e x) := by
  unfold guard
  rw [map_inf, map_iInf]
  congr 1
  · exact guardedTruth_fixed_covariance σ C powerTree ![x] ![mapName σ x] hC
      (by intro i; fin_cases i; exact bv_refl)
  · apply iInf_congr
    intro n
    exact guardedTruth_fixed_covariance σ C (lessAt (0 : Fin 2) 1)
      ![e n, x] ![e n, mapName σ x] hC
      (by intro i; fin_cases i; exact he n; exact bv_refl)

theorem set_hereditary (C : Code (CollapseCohen.Algebra I))
    (e : ℕ → bSet (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    (he : ∀ n, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (e n)) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (set C e) := by
  let params : Fin 5 ⊕ ℕ → bSet (CollapseCohen.Algebra I) := Sum.elim (fields C) e
  have hp : ∀ j, (⊤ : CollapseCohen.Algebra I) ≤ ProductMemberDefinitions.definitionValue (params j) := by
    intro j
    cases j with
    | inl i => exact (hC i).trans (ProductHereditary.hereditary_le_definitionValue _)
    | inr n => exact (he n).trans (ProductHereditary.hereditary_le_definitionValue _)
  apply ProductSupportedComprehension.hereditary_comprehend_of_countable_parameters
    params C.domain (guard C e) (guard_ext C e) (hC 0) hp
  intro σ _ _ hf x
  exact congrArg (⊤ ⊓ ·) (guard_covariance σ.val C e
    ⟨hf (.inl 0), hf (.inl 1), hf (.inl 2), hf (.inl 3), hf (.inl 4)⟩
    (fun n => hf (.inr n)) x)

theorem restricted_iInf {K : Sort*} (a b : K → CollapseCohen.Algebra I) {Γ : CollapseCohen.Algebra I}
    (h : ∀ k, Γ ⊓ a k = Γ ⊓ b k) : Γ ⊓ (⨅ k, a k) = Γ ⊓ (⨅ k, b k) := by
  apply le_antisymm
  · apply le_inf inf_le_left
    apply le_iInf
    intro k
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ k))).trans_eq (h k)).trans inf_le_right
  · apply le_inf inf_le_left
    apply le_iInf
    intro k
    exact ((le_inf inf_le_left (inf_le_right.trans (iInf_le _ k))).trans_eq (h k).symm).trans inf_le_right

theorem position_congr_sequence (C : Code (CollapseCohen.Algebra I)) (e d : ℕ → bSet (CollapseCohen.Algebra I))
    {Γ : CollapseCohen.Algebra I} (h : ∀ n, Γ ≤ e n =ᴮ d n) (x : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ position C e x = Γ ⊓ position C d x := by
  apply ArithmeticTermSoundness.restricted_and rfl
  apply ArithmeticTermSoundness.restricted_and rfl
  apply restricted_iInf
  intro n
  exact BooleanArithmeticCongruence.formula_congr C (lessAt (0 : Fin 2) 1)
    ![e n, x] ![d n, x] (by intro i; fin_cases i; exact h n; exact bv_refl)

/-- An actual globally hereditary set represents the position predicate on
exactly the original condition, for every ambient mixed candidate name. -/
theorem exists_hereditary_position_set (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) :
    ∃ A : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A ∧
      ∀ x : bSet (CollapseCohen.Algebra I),
        Γ ⊓ (x ∈ᴮ A) = Γ ⊓ position C (naturalImage C f hf) x := by
  classical
  have hc (n : ℕ) : Γ ≤ ProductHereditary.hereditary (naturalImage C f hf n) :=
    (le_inf (le_top.trans (hC 0)) (naturalImage_mem C f hf n)).trans
      (ProductHereditary.hereditary_transitive C.domain _)
  choose e heH he using fun n =>
    ProductHereditaryCandidate.local_completion (naturalImage C f hf n) (hc n)
  refine ⟨set C e, set_hereditary C e hC heH, fun x => ?_⟩
  have hem (n) : Γ ≤ e n ∈ᴮ C.domain :=
    subst_congr_mem_left' (bv_symm (he n)) (naturalImage_mem C f hf n)
  exact (mem_set_eq_below C e hem x).trans (position_congr_sequence C e _ he x)

end Scotts.Cohen.ProductHereditaryPositionSet
end Mod_Scotts_Cohen_ProductHereditaryPositionSet

section Mod_Scotts_Cohen_ProductHereditaryRealCoding
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Full ambient saturation yields a globally hereditary conull graph of
genuine arithmetic codes for reals. The original elementary embedding and
the original condition are retained in every standard-bit assertion. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryRealCoding

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth ElementaryMapExtraction BooleanBitAt ArithmeticOperations
open ProductHereditaryRealCodingRelation ProductODPresentations

variable {I : Type} [Uncountable I]

local instance productHereditaryRealCodingTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem exists_conull_coding (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) :
    ∃ F : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F ∧
      (⊤ : CollapseCohen.Algebra I) ≤ is_func F ∧
      ProductCategoryIdeal.nullValue (I := I)
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun r => (⨆ a : bSet (CollapseCohen.Algebra I), pair r a ∈ᴮ F)ᶜ) = ⊤ ∧
      (∀ r a : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair r a ∈ᴮ F) ≤
        (r ⊆ᴮ omega) ⊓ ((a ∈ᴮ C.domain) ⊓ ⨅ n : ℕ,
          _root_.biimp (numeral n ∈ᴮ r) (bit C a (naturalImage C f hf (2 ^ n))))) := by
  classical
  let d : ℕ → bSet (CollapseCohen.Algebra I) := fun n => naturalImage C f hf (2 ^ n)
  have hd (n) : Γ ≤ d n ∈ᴮ C.domain := naturalImage_mem C f hf _
  have hdH (n) : Γ ≤ ProductHereditary.hereditary (d n) :=
    (le_inf (le_top.trans (hC 0)) (hd n)).trans
      (ProductHereditary.hereditary_transitive C.domain (d n))
  choose e heH he using fun n => ProductHereditaryCandidate.local_completion (d n) (hdH n)
  let R := relation C e
  have hRH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary R :=
    relation_hereditary C e hC heH
  have htotal : Γ ≤ ⨅ r : bSet (CollapseCohen.Algebra I), imp (r ⊆ᴮ omega)
      (⨆ a : bSet (CollapseCohen.Algebra I), (a ∈ᴮ C.domain) ⊓ (pair r a ∈ᴮ R)) := by
    apply le_iInf
    intro r
    rw [← _root_.deduction]
    obtain ⟨a, ha, hb⟩ := BooleanFullStandardSystem.exists_code_for_real hf hsat r
    apply le_iSup_of_le a
    refine le_inf (inf_le_left.trans ha) ?_
    apply pair_mem_of_bits (fun n => inf_le_left.trans (he n))
      (fun n => inf_le_left.trans (hd n)) inf_le_right (inf_le_left.trans ha)
    intro n
    exact ArithmeticTermSoundness.restricted_of_biimp
      (inf_le_left.trans (ArithmeticCheckSets.biimp_of_restricted (hb n)))
  obtain ⟨F, hFH, hF, hFR, hnull⟩ := ProductUniformizationBelow.exists_conull_uniformization_below
    C.domain R Γ (le_top.trans (hC 0)) (le_top.trans hRH) htotal
  refine ⟨F, hFH, hF, hnull, fun r a => ?_⟩
  have hm : Γ ⊓ (pair r a ∈ᴮ F) ≤ pair r a ∈ᴮ R :=
    mem_of_mem_subset (inf_le_left.trans hFR) inf_le_right
  have hp := hm
  change _ ≤ pair r a ∈ᴮ relation C e at hp
  rw [pair_mem_relation] at hp
  refine le_inf (hp.trans (inf_le_left.trans inf_le_left))
    (le_inf (hp.trans (inf_le_left.trans inf_le_right)) ?_)
  apply le_iInf
  intro n
  exact (le_inf inf_le_left hm).trans (coding_of_pair he hd r a n)

end Scotts.Cohen.ProductHereditaryRealCoding
end Mod_Scotts_Cohen_ProductHereditaryRealCoding

section Mod_Scotts_Cohen_ProductHereditaryHalvingGraph
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual hereditary graph of the unique half of each nonstandard
power position, with the original ambient elementary map and condition. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryHalvingGraph

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open ProductODPresentations BooleanPowerPredecessors BooleanPowerTwoPositions
open BooleanOrderTypes ElementaryMapExtraction

variable {I : Type}

theorem naturalImage_eq_below {C : Code (CollapseCohen.Algebra I)} {f : bSet (CollapseCohen.Algebra I)}
    {Γ Δ : CollapseCohen.Algebra I} (hf : Γ ≤ ElementaryMapValues.value canonical C f) (hΔ : Δ ≤ Γ) (n : ℕ) :
    Δ ≤ naturalImage C f (hΔ.trans hf) n =ᴮ naturalImage C f hf n := by
  exact eq_of_is_function_of_eq
    (((hΔ.trans hf).trans inf_le_left).trans (AssignmentLocalization.assignmentValue_le_is_function _ _ _))
    bv_refl (naturalImage_pair C f (hΔ.trans hf) n) (hΔ.trans (naturalImage_pair C f hf n))

theorem exists_predecessor_below {C : Code (CollapseCohen.Algebra I)} {f : bSet (CollapseCohen.Algebra I)}
    {Γ Δ : CollapseCohen.Algebra I} (hf : Γ ≤ ElementaryMapValues.value canonical C f) (hΔ : Δ ≤ Γ)
    (x : bSet (CollapseCohen.Algebra I)) (hx : Δ ≤ position C (naturalImage C f hf) x) :
    ∃ y : bSet (CollapseCohen.Algebra I), Δ ≤ position C (naturalImage C f hf) y ∧
      Δ ≤ double C x y ∧ Δ ≤ less C y x := by
  have hp (z : bSet (CollapseCohen.Algebra I)) := ProductHereditaryPositionSet.position_congr_sequence C
    (naturalImage C f (hΔ.trans hf)) (naturalImage C f hf)
    (fun n => naturalImage_eq_below hf hΔ n) z
  have hx' : Δ ≤ position C (naturalImage C f (hΔ.trans hf)) x :=
    ((le_inf le_rfl hx).trans_eq (hp x).symm).trans inf_le_right
  obtain ⟨y, hy, hd, hl⟩ := exists_predecessor (hΔ.trans hf) x hx'
  exact ⟨y, ((le_inf le_rfl hy).trans_eq (hp y)).trans inf_le_right, hd, hl⟩

noncomputable def guard (C : Code (CollapseCohen.Algebra I)) (x y : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  guardedTruth C doubleTree ![x, y]

theorem guard_ext_left (C : Code (CollapseCohen.Algebra I)) (y : bSet (CollapseCohen.Algebra I)) :
    B_ext (fun x => guard C x y) := by
  intro x z
  exact (guardedTruth_congr C doubleTree ![x, y] ![z, y] (Γ := x =ᴮ z)
    (by intro i; fin_cases i; exact le_rfl; exact bv_refl)).le.trans inf_le_right

theorem guard_ext_right (C : Code (CollapseCohen.Algebra I)) (x : bSet (CollapseCohen.Algebra I)) :
    B_ext (guard C x) := by
  intro y z
  exact (guardedTruth_congr C doubleTree ![x, y] ![x, z] (Γ := y =ᴮ z)
    (by intro i; fin_cases i; exact bv_refl; exact le_rfl)).le.trans inf_le_right

noncomputable def graph (C : Code (CollapseCohen.Algebra I)) (A : bSet (CollapseCohen.Algebra I)) : bSet (CollapseCohen.Algebra I) :=
  BooleanRelations.graph A A (guard C)

theorem pair_mem_graph (C : Code (CollapseCohen.Algebra I)) (A x y : bSet (CollapseCohen.Algebra I)) :
    pair x y ∈ᴮ graph C A = ((x ∈ᴮ A) ⊓ (y ∈ᴮ A)) ⊓ guard C x y :=
  BooleanRelations.pair_mem_graph A A (guard C) (guard_ext_left C) (guard_ext_right C) x y

theorem graph_hereditary (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    (A : bSet (CollapseCohen.Algebra I))
    (hA : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A) :
    (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (graph C A) := by
  have hfields (i) : (⊤ : CollapseCohen.Algebra I) ≤
      ProductMemberDefinitions.definitionValue (fields C i) :=
    (hC i).trans (ProductHereditary.hereditary_le_definitionValue _)
  apply ProductSupportedGraphs.hereditary_graph_of_countable_parameters_top
    A A hA hA (fields C) hfields (guard C)
  intro σ h x y
  exact guardedTruth_fixed_covariance σ C doubleTree ![x, y]
    ![mapName σ x, mapName σ y] ⟨h 0, h 1, h 2, h 3, h 4⟩
    (by intro i; fin_cases i <;> exact bv_refl)

theorem graph_function {C : Code (CollapseCohen.Algebra I)} {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (A : bSet (CollapseCohen.Algebra I))
    (hA : ∀ x, Γ ⊓ (x ∈ᴮ A) = Γ ⊓ position C (naturalImage C f hf) x) :
    Γ ≤ is_function A A (graph C A) := by
  apply BooleanRelations.graph_is_function A A (guard C) (guard_ext_left C) (guard_ext_right C)
  · intro x
    let Δ := Γ ⊓ (x ∈ᴮ A)
    have hΔ : Δ ≤ Γ := inf_le_left
    have hx : Δ ≤ position C (naturalImage C f hf) x := (hA x).le.trans inf_le_right
    obtain ⟨y, hy, hd, _⟩ := exists_predecessor_below hf hΔ x hx
    have hyA : Δ ≤ y ∈ᴮ A := ((le_inf hΔ hy).trans_eq (hA y).symm).trans inf_le_right
    apply le_iSup_of_le y
    refine le_inf hyA (le_inf ?_ hd)
    apply le_iInf; intro i; fin_cases i
    · exact hx.trans inf_le_left
    · exact hy.trans inf_le_left
  · intro x y z
    let Δ := Γ ⊓ (guard C x y ⊓ guard C x z)
    have hxy : Δ ≤ guard C x y := inf_le_right.trans inf_le_left
    have hxz : Δ ≤ guard C x z := inf_le_right.trans inf_le_right
    exact double_unique (inf_le_left.trans hf) x y z
      (hxy.trans (inf_le_left.trans (iInf_le _ (0 : Fin 2))))
      (hxy.trans (inf_le_left.trans (iInf_le _ (1 : Fin 2))))
      (hxz.trans (inf_le_left.trans (iInf_le _ (1 : Fin 2))))
      (hxy.trans inf_le_right) (hxz.trans inf_le_right)

theorem graph_decreasing {C : Code (CollapseCohen.Algebra I)} {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (A : bSet (CollapseCohen.Algebra I))
    (hA : ∀ x, Γ ⊓ (x ∈ᴮ A) = Γ ⊓ position C (naturalImage C f hf) x)
    (x y : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ (pair x y ∈ᴮ graph C A) ≤ less C y x := by
  let Δ := Γ ⊓ (pair x y ∈ᴮ graph C A)
  have hΔ : Δ ≤ Γ := inf_le_left
  have hg : Δ ≤ ((x ∈ᴮ A) ⊓ (y ∈ᴮ A)) ⊓ guard C x y :=
    inf_le_right.trans_eq (pair_mem_graph C A x y)
  have hx : Δ ≤ position C (naturalImage C f hf) x :=
    ((le_inf hΔ (hg.trans (inf_le_left.trans inf_le_left))).trans_eq (hA x)).trans inf_le_right
  obtain ⟨z, hz, hdz, hl⟩ := exists_predecessor_below hf hΔ x hx
  have he : Δ ≤ y =ᴮ z := double_unique (hΔ.trans hf) x y z
    (hx.trans inf_le_left)
    (hg.trans (inf_le_right.trans (inf_le_left.trans (iInf_le _ (1 : Fin 2)))))
    (hz.trans inf_le_left) (hg.trans (inf_le_right.trans inf_le_right)) hdz
  have ht := BooleanArithmeticCongruence.formula_congr C (lessAt (0 : Fin 2) 1)
    ![z, x] ![y, x] (by intro i; fin_cases i; exact bv_symm he; exact bv_refl)
  exact ((le_inf le_rfl hl).trans_eq ht).trans inf_le_right

/-- The actual unique-halving graph has global hereditary membership. Its
function, range and strict-decrease assertions keep the original condition. -/
theorem exists_halving_graph (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (A : bSet (CollapseCohen.Algebra I))
    (hAH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A)
    (hA : ∀ x, Γ ⊓ (x ∈ᴮ A) = Γ ⊓ position C (naturalImage C f hf) x) :
    ∃ D : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary D ∧
      Γ ≤ is_function A A D ∧
      ((⊤ : CollapseCohen.Algebra I) ≤ D ⊆ᴮ prod A A) ∧
      ∀ x y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair x y ∈ᴮ D) ≤
        double C x y ⊓ less C y x := by
  refine ⟨graph C A, graph_hereditary C hC A hAH,
    graph_function hf A hA, BooleanRelations.graph_subset_prod _ _ _, fun x y => ?_⟩
  apply le_inf ?_ (graph_decreasing hf A hA x y)
  rw [pair_mem_graph]
  exact inf_le_right.trans (inf_le_right.trans inf_le_right)

end Scotts.Cohen.ProductHereditaryHalvingGraph
end Mod_Scotts_Cohen_ProductHereditaryHalvingGraph

section Mod_Scotts_Cohen_ProductHereditaryPositionDefault
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! A globally hereditary default nonstandard power position, with its
position property asserted on the original condition only. -/

namespace Scotts.Cohen.ProductHereditaryPositionDefault

open bSet Lattice Scotts.Forcing
open BooleanArithmeticTruth BooleanPowerTwoPositions ElementaryMapExtraction
open ProductODPresentations
open scoped Flypitch

set_option backward.isDefEq.respectTransparency false

variable {I : Type}

theorem exists_hereditary_position_default (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C) :
    ∃ a : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary a ∧
      Γ ≤ position C (naturalImage C f hf) a := by
  obtain ⟨x, hx⟩ := exists_position hf hsat
  have hxH : Γ ≤ ProductHereditary.hereditary x :=
    (le_inf (le_top.trans (hC 0)) (hx.trans inf_le_left)).trans
      (ProductHereditary.hereditary_transitive C.domain x)
  obtain ⟨a, haH, ha⟩ := ProductHereditaryCandidate.local_completion x hxH
  exact ⟨a, haH, (le_inf (bv_symm ha) hx).trans
    (position_ext C (naturalImage C f hf) x a)⟩

end Scotts.Cohen.ProductHereditaryPositionDefault
end Mod_Scotts_Cohen_ProductHereditaryPositionDefault

section Mod_Scotts_Cohen_ProductHereditaryPrefixBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! The actual product prefix-bound relations have conull domains.
Saturation supplies a bound wherever both real codes are defined; both
coding exceptions are retained in the product category ideal. -/

namespace Scotts.Cohen.ProductHereditaryPrefixBounds

open Set bSet Lattice Scotts.Forcing
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open BooleanPrefixRelation BooleanInitialAgreement BooleanBitAt
open ElementaryMapExtraction ArithmeticOperations
open ProductHereditaryBoundRelation
open ArithmeticCheckSets ArithmeticTermSoundness
open scoped Flypitch

set_option backward.isDefEq.respectTransparency false

variable {I : Type}

local instance productHereditaryPrefixBoundsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem query_of_prefix {C : Code (CollapseCohen.Algebra I)} {F cutoff r H a b : bSet (CollapseCohen.Algebra I)}
    {agree : Bool} {n : ℕ} {Δ : CollapseCohen.Algebra I}
    (ha : Δ ≤ pair r a ∈ᴮ F) (hb : Δ ≤ pair (flip agree n r) b ∈ᴮ F)
    (hc : Δ ≤ cutoff ∈ᴮ C.domain) (hH : Δ ≤ H ∈ᴮ C.domain)
    (ham : Δ ≤ a ∈ᴮ C.domain) (hbm : Δ ≤ b ∈ᴮ C.domain)
    (hp : Δ ≤ prefixValue agree C cutoff H a b) :
    Δ ≤ query C F (prefixTree agree) cutoff agree n r H := by
  apply le_iSup_of_le a
  apply le_inf ha
  apply le_iSup_of_le b
  refine le_inf hb (le_inf ?_ ?_)
  · apply le_iInf
    intro i
    fin_cases i
    · exact hc
    · exact hH
    · exact ham
    · exact hbm
  · simpa only [prefixTree_truth_snoc, Matrix.cons_val_zero, Matrix.cons_val_one] using hp

theorem standard_flip_bit (agree : Bool) (n k : ℕ) (r : bSet (CollapseCohen.Algebra I))
    (hk : n < k) :
    numeral k ∈ᴮ flip agree n r =
      if agree then numeral k ∈ᴮ r else (numeral k ∈ᴮ r)ᶜ := by
  have hk0 : 0 < k := lt_of_le_of_lt (Nat.zero_le n) hk
  cases agree
  · change nameBits (toggleReal Scotts.Category.CantorFlips.infiniteMask r) k = (nameBits r k)ᶜ
    rw [toggleReal_bits]
    simp only [Scotts.Category.CantorFlips.infiniteMask, Set.mem_ofPred_eq, hk0, ite_true]
  · change nameBits (toggleReal (Scotts.Category.CantorFlips.finiteMask n) r) k = nameBits r k
    rw [toggleReal_bits]
    simp only [Scotts.Category.CantorFlips.finiteMask, Set.mem_ofPred_eq,
      not_le.mpr hk, and_false, ite_false]

theorem bit_relation_of_coding (agree : Bool) {u v a b : CollapseCohen.Algebra I} {Δ : CollapseCohen.Algebra I}
    (ha : Δ ≤ _root_.biimp u a) (hb : Δ ≤ _root_.biimp v b)
    (hv : v = if agree then u else uᶜ) :
    Δ ≤ if agree then _root_.biimp a b else (_root_.biimp a b)ᶜ := by
  cases agree
  · simp only [Bool.false_eq_true, ite_false] at hv ⊢
    have hbad : Δ ⊓ _root_.biimp a b ≤ _root_.biimp u uᶜ :=
      bitAgreement_trans (inf_le_left.trans ha)
        (bitAgreement_trans inf_le_right (biimp_symm.mp (inf_le_left.trans (hv ▸ hb))))
    have hz : _root_.biimp u uᶜ = ⊥ := by
      simp only [_root_.biimp, imp, compl_compl, sup_idem, compl_inf_eq_bot]
    exact le_compl_iff_disjoint_right.mpr (disjoint_iff_inf_le.mpr (hbad.trans_eq hz))
  · simp only [ite_true] at hv ⊢
    exact bitAgreement_trans (biimp_symm.mp ha) (hv ▸ hb)

theorem standard_relation_of_coding
    {C : Code (CollapseCohen.Algebra I)} {F f r a b : bSet (CollapseCohen.Algebra I)} {Γ Δ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hΔ : Δ ≤ Γ) (agree : Bool) (n : ℕ)
    (hcodes : ∀ x y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair x y ∈ᴮ F) ≤
      (x ⊆ᴮ omega) ⊓ ((y ∈ᴮ C.domain) ⊓ ⨅ k : ℕ,
        _root_.biimp (numeral k ∈ᴮ x) (bit C y (naturalImage C f hf (2 ^ k)))))
    (ha : Δ ≤ pair r a ∈ᴮ F) (hb : Δ ≤ pair (flip agree n r) b ∈ᴮ F)
    (k : ℕ) (hk : n < k) :
    Δ ≤ BooleanInitialAgreement.relation agree C a b (naturalImage C f hf (2 ^ k)) := by
  have hca := (le_inf hΔ ha).trans (hcodes r a)
  have hcb := (le_inf hΔ hb).trans (hcodes (flip agree n r) b)
  exact bit_relation_of_coding agree
    (hca.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ k))))
    (hcb.trans (inf_le_right.trans (inf_le_right.trans (iInf_le _ k))))
    (standard_flip_bit agree n k r hk)

theorem bound_domain_on_coding_domain
    {C : Code (CollapseCohen.Algebra I)} (F : bSet (CollapseCohen.Algebra I))
    {A f cutoff : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hA : ∀ H, Γ ⊓ (H ∈ᴮ A) = Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) H)
    (agree : Bool) (n : ℕ) (hc : Γ ≤ cutoff =ᴮ naturalImage C f hf (2 ^ n))
    (hcodes : ∀ x y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair x y ∈ᴮ F) ≤
      (x ⊆ᴮ omega) ⊓ ((y ∈ᴮ C.domain) ⊓ ⨅ k : ℕ,
        _root_.biimp (numeral k ∈ᴮ x) (bit C y (naturalImage C f hf (2 ^ k)))))
    (r : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ (((r ⊆ᴮ omega) ⊓ GraphTotalization.domainValue F r) ⊓
      GraphTotalization.domainValue F (flip agree n r)) ≤
      ⨆ H : bSet (CollapseCohen.Algebra I), (H ∈ᴮ A) ⊓
        (pair r H ∈ᴮ ProductHereditaryBoundRelation.relation C F A (prefixTree agree) cutoff agree n) := by
  let Δ := Γ ⊓ (((r ⊆ᴮ omega) ⊓ GraphTotalization.domainValue F r) ⊓
    GraphTotalization.domainValue F (flip agree n r))
  have hΔ : Δ ≤ Γ := inf_le_left
  have hr : Δ ≤ r ⊆ᴮ omega := inf_le_right.trans (inf_le_left.trans inf_le_left)
  obtain ⟨a, ha⟩ := maximum_principle (fun y : bSet (CollapseCohen.Algebra I) => pair r y ∈ᴮ F) B_ext_pair_mem_right
  obtain ⟨b, hb⟩ := maximum_principle (fun y : bSet (CollapseCohen.Algebra I) => pair (flip agree n r) y ∈ᴮ F) B_ext_pair_mem_right
  have hpa : Δ ≤ pair r a ∈ᴮ F :=
    (inf_le_right.trans (inf_le_left.trans inf_le_right)).trans ha.le
  have hpb : Δ ≤ pair (flip agree n r) b ∈ᴮ F :=
    (inf_le_right.trans inf_le_right).trans hb.le
  have ham : Δ ≤ a ∈ᴮ C.domain :=
    ((le_inf hΔ hpa).trans (hcodes r a)).trans (inf_le_right.trans inf_le_left)
  have hbm : Δ ≤ b ∈ᴮ C.domain :=
    ((le_inf hΔ hpb).trans (hcodes (flip agree n r) b)).trans (inf_le_right.trans inf_le_left)
  obtain ⟨H, hH, hpre⟩ := BooleanPrefixComparison.exists_prefix_bound_below hf hsat hΔ
    agree a b ham hbm n
    (fun k hk => standard_relation_of_coding hf hΔ agree n hcodes hpa hpb k hk)
  have hHA : Δ ≤ H ∈ᴮ A := ((le_inf hΔ hH).trans_eq (hA H).symm).trans inf_le_right
  have hcut : Δ ≤ cutoff ∈ᴮ C.domain :=
    subst_congr_mem_left' (bv_symm (hΔ.trans hc)) (hΔ.trans (naturalImage_mem C f hf _))
  have hp : Δ ≤ prefixValue agree C cutoff H a b :=
    ((le_inf le_rfl hpre).trans_eq (prefix_congr agree C _ H a b cutoff H a b
      (bv_symm (hΔ.trans hc)) bv_refl bv_refl bv_refl)).trans inf_le_right
  apply le_iSup_of_le H
  apply le_inf hHA
  rw [pair_mem_relation]
  exact le_inf (le_inf hr hHA) (query_of_prefix hpa hpb hcut (hH.trans inf_le_left) ham hbm hp)

theorem nonreal_null :
    ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (r ⊆ᴮ omega)ᶜ) = ⊤ := by
  apply top_unique
  apply le_trans _ (ProductCategoryIdeal.nullOverValue_le_nullValue
    (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
    ∅ Set.countable_empty _)
  apply (le_nullOverValue_iff _ _ _).mpr
  intro r
  rw [compl_compl]
  exact inf_le_right.trans inf_le_left

variable [Uncountable I]

theorem flip_null (agree : Bool) (n : ℕ)
    (E : bSet (CollapseCohen.Algebra I) → CollapseCohen.Algebra I) (hE : B_ext E) :
    ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => E (flip agree n r)) =
    ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) E := by
  cases agree
  · exact ProductRealInputTransforms.nullValue_toggle _ E hE
  · exact ProductRealInputTransforms.nullValue_toggle _ E hE

theorem bound_domain_conull
    {C : Code (CollapseCohen.Algebra I)} (F : bSet (CollapseCohen.Algebra I))
    {A f cutoff : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (hA : ∀ H, Γ ⊓ (H ∈ᴮ A) = Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) H)
    (agree : Bool) (n : ℕ) (hc : Γ ≤ cutoff =ᴮ naturalImage C f hf (2 ^ n))
    (hcodes : ∀ x y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair x y ∈ᴮ F) ≤
      (x ⊆ᴮ omega) ⊓ ((y ∈ᴮ C.domain) ⊓ ⨅ k : ℕ,
        _root_.biimp (numeral k ∈ᴮ x) (bit C y (naturalImage C f hf (2 ^ k)))))
    (hnull : ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (fun r => (GraphTotalization.domainValue F r)ᶜ) = ⊤) :
    Γ ≤ ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (fun r =>
      (⨆ H : bSet (CollapseCohen.Algebra I), (H ∈ᴮ A) ⊓
        (pair r H ∈ᴮ ProductHereditaryBoundRelation.relation C F A (prefixTree agree) cutoff agree n))ᶜ) := by
  let E := fun r : bSet (CollapseCohen.Algebra I) => (GraphTotalization.domainValue F r)ᶜ
  have hext : B_ext E := B_ext_neg (h := GraphTotalization.domainValue_ext F)
  have hn : ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (fun r => ((r ⊆ᴮ omega)ᶜ ⊔ E r) ⊔ E (flip agree n r)) = ⊤ := by
    rw [ProductCategoryIdeal.nullValue_sup Flypitch.principalOpens_denseOmegaClosed, ProductCategoryIdeal.nullValue_sup Flypitch.principalOpens_denseOmegaClosed, nonreal_null,
      flip_null agree n E hext, hnull]
    simp only [inf_top_eq]
  apply (le_inf (le_rfl : Γ ≤ Γ) (le_top.trans hn.ge)).trans
  apply ProductCategoryIdeal.nullValue_mono_below
  intro r
  have ht := bound_domain_on_coding_domain F hf hsat hA agree n hc hcodes r
  have hcompl : Γ ⊓
      (⨆ H : bSet (CollapseCohen.Algebra I), (H ∈ᴮ A) ⊓
        (pair r H ∈ᴮ ProductHereditaryBoundRelation.relation C F A (prefixTree agree) cutoff agree n))ᶜ ≤
      (((r ⊆ᴮ omega) ⊓ GraphTotalization.domainValue F r) ⊓
        GraphTotalization.domainValue F (flip agree n r))ᶜ := by
    apply le_compl_iff_disjoint_right.mpr
    apply disjoint_iff_inf_le.mpr
    exact (le_inf ((le_inf (inf_le_left.trans inf_le_left) inf_le_right).trans ht)
      (inf_le_left.trans inf_le_right)).trans_eq inf_compl_eq_bot
  simpa only [compl_inf] using hcompl

end Scotts.Cohen.ProductHereditaryPrefixBounds
end Mod_Scotts_Cohen_ProductHereditaryPrefixBounds

section Mod_Scotts_Cohen_ProductHereditaryArithmeticLocalBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual local lower bounds for globally hereditary product graph names.
The arithmetic code is a raw ambient code with hereditary fields. Every
arithmetic assertion remains on the original condition; no interpretation
in a hereditary model is used. -/

namespace Scotts.Cohen.ProductHereditaryArithmeticLocalBounds

open Set bSet Lattice Scotts.Forcing ProductHereditary ProductHereditaryGraphEvaluation
open BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open BooleanOrderTypes BooleanPowerTwoPositions ElementaryMapExtraction
open BooleanNonstandardCoinitiality BooleanStandardInitialSegments
open ArithmeticLowerQueries OpenReading ProductCategoryIdeal ProductArithmeticGraphRegularity
open Scotts.Arithmetic.SyntaxTrees Scotts.Arithmetic
open scoped Flypitch

variable {I : Type}

local instance productHereditaryArithmeticLocalBoundsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

local notation "B₀" => CollapseCohen.Algebra I

def loweringCover : FormulaTree :=
  .imp (both (lessAt (2 : Fin 4) 0) (lessAt (3 : Fin 4) 1))
    (either (lessAt (2 : Fin 4) 1) (lessAt (3 : Fin 4) 0))

theorem lowered_cover {C : Code B₀} {f : bSet B₀} {Γ : B₀}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f) (u v a b : bSet B₀)
    (hu : Γ ≤ u ∈ᴮ C.domain) (hv : Γ ≤ v ∈ᴮ C.domain)
    (ha : Γ ≤ a ∈ᴮ C.domain) (hb : Γ ≤ b ∈ᴮ C.domain)
    (hau : Γ ≤ less C a u) (hbv : Γ ≤ less C b v) :
    Γ ≤ guardedLess C a v ⊔ guardedLess C b u := by
  let := Scotts.Arithmetic.SetCodes.Code.decodedStructure NaturalNumbers.code.{0}
  have hg (w : Fin 4 → NaturalNumbers.code.{0}.domain) : loweringCover.Realize NaturalNumbers.code w := by
    simp only [loweringCover, both, either, neg, FormulaTree.Realize, lessAt_realize]
    intro hab hnot
    have hh : NaturalNumbers.structureEquiv.symm (w 2) < NaturalNumbers.structureEquiv.symm (w 0) ∧
        NaturalNumbers.structureEquiv.symm (w 3) < NaturalNumbers.structureEquiv.symm (w 1) := by tauto
    have hn : ¬ NaturalNumbers.structureEquiv.symm (w 2) < NaturalNumbers.structureEquiv.symm (w 1) := by tauto
    change NaturalNumbers.structureEquiv.symm (w 3) < NaturalNumbers.structureEquiv.symm (w 0)
    omega
  have ht := BooleanNaturalTheory.transfer_universal hf loweringCover hg ![u, v, a, b]
    (by intro i; fin_cases i; exact hu; exact hv; exact ha; exact hb)
  have he : formulaTruth C loweringCover ![u, v, a, b] =
      imp (less C a u ⊓ less C b v) (less C a v ⊔ less C b u) := by
    simp only [loweringCover, formulaTruth, both_truth, either, neg, imp, sup_bot_eq,
      compl_compl, lessAt_truth, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [he] at ht
  have hl : Γ ≤ less C a v ⊔ less C b u := (le_inf ht (le_inf hau hbv)).trans bv_imp_elim
  have hglt : Γ ⊓ (guardedLess C a v ⊔ guardedLess C b u) =
      Γ ⊓ (less C a v ⊔ less C b u) := by
    rw [inf_sup_left, inf_sup_left, guardedLess_eq C a v ha hv, guardedLess_eq C b u hb hu]
  exact ((le_inf le_rfl hl).trans_eq hglt.symm).trans inf_le_right

theorem comparison_section (C : Code B₀)
    (h D A : bSet B₀)
    (hhH : (⊤ : B₀) ≤ hereditary h) (hDH : (⊤ : B₀) ≤ hereditary D) (p : Condition ℕ) {Γ : B₀}
    (hh : Γ ≤ is_function (bv_powerset omega) A h)
    (hD : Γ ≤ is_function A A D)
    (x : bSet B₀) (hx : (⊤ : B₀) ≤ x ⊆ᴮ omega) :
    ∃ a : bSet B₀, (⊤ : B₀) ≤ hereditary a ∧ ∀ y : bSet B₀,
      Γ ⊓ comparison C h D p x y ≤
        (a ∈ᴮ A) ⊓ level C h p a y := by
  obtain ⟨u, _huH, hxu, huA⟩ := select_value h _ _ x hhH hh (bv_powerset_spec.mp (le_top.trans hx))
  obtain ⟨a, haH, hua, haA⟩ := select_value D _ _ u hDH hD huA
  refine ⟨a, haH, fun y => ?_⟩
  have he := image_left_evaluation C h D x y u a
    (hh.trans (inf_le_left.trans inf_le_left)) hxu
    (hD.trans (inf_le_left.trans inf_le_left)) hua
  apply le_inf (inf_le_left.trans haA)
  apply le_inf (inf_le_right.trans (inf_le_left.trans inf_le_right))
  exact ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans_eq he).trans inf_le_right

theorem comparison_cover (C : Code B₀)
    {f : bSet B₀} {Γ : B₀}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (h D A : bSet B₀)
    (hhH : (⊤ : B₀) ≤ hereditary h) (hDH : (⊤ : B₀) ≤ hereditary D) (p : Condition ℕ)
    (hh : Γ ≤ is_function (bv_powerset omega) A h)
    (hD : Γ ≤ is_function A A D)
    (hdom : ∀ a, Γ ⊓ (a ∈ᴮ A) ≤ a ∈ᴮ C.domain)
    (hdec : ∀ u a, Γ ⊓ (pair u a ∈ᴮ D) ≤ less C a u)
    (x y : bSet B₀)
    (hx : (⊤ : B₀) ≤ x ⊆ᴮ omega) (hy : (⊤ : B₀) ≤ y ⊆ᴮ omega) :
    Γ ⊓ (bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) p) ≤
      comparison C h D p x y ⊔ comparison C h D p y x := by
  obtain ⟨u, _huH, hxu, hu⟩ := select_value h _ _ x hhH hh (bv_powerset_spec.mp (le_top.trans hx))
  obtain ⟨v, _hvH, hyv, hv⟩ := select_value h _ _ y hhH hh (bv_powerset_spec.mp (le_top.trans hy))
  obtain ⟨a, _haH, hua, ha⟩ := select_value D _ _ u hDH hD hu
  obtain ⟨b, _hbH, hvb, hb⟩ := select_value D _ _ v hDH hD hv
  have hc := lowered_cover hf u v a b
    ((le_inf le_rfl hu).trans (hdom _)) ((le_inf le_rfl hv).trans (hdom _))
    ((le_inf le_rfl ha).trans (hdom _)) ((le_inf le_rfl hb).trans (hdom _))
    ((le_inf le_rfl hua).trans (hdec _ _)) ((le_inf le_rfl hvb).trans (hdec _ _))
  let R := GraphImageRelation.value h (half C D)
  have hexy : Γ ⊓ R x y = Γ ⊓ guardedLess C a v := by
    rw [GraphImageRelation.evaluation h (half C D)
      (half_ext_left _ _) (half_ext_right _ _) x y u v
      (hh.trans (inf_le_left.trans inf_le_left)) hxu hyv]
    exact half_evaluation C D u a v
      (hD.trans (inf_le_left.trans inf_le_left)) hua
  have heyx : Γ ⊓ R y x = Γ ⊓ guardedLess C b u := by
    rw [GraphImageRelation.evaluation h (half C D)
      (half_ext_left _ _) (half_ext_right _ _) y x v u
      (hh.trans (inf_le_left.trans inf_le_left)) hyv hxu]
    exact half_evaluation C D v b u
      (hD.trans (inf_le_left.trans inf_le_left)) hvb
  have hc' : Γ ≤ R x y ⊔ R y x := by
    have he : Γ ⊓ (R x y ⊔ R y x) =
        Γ ⊓ (guardedLess C a v ⊔ guardedLess C b u) := by
      rw [inf_sup_left, inf_sup_left, hexy, heyx]
    exact ((le_inf le_rfl hc).trans_eq he.symm).trans inf_le_right
  apply (le_inf inf_le_right (inf_le_left.trans hc')).trans
  rw [inf_sup_left]
  apply sup_le_sup le_rfl
  change (bitPattern (nameBits x) p ⊓ bitPattern (nameBits y) p) ⊓ R y x ≤
    (bitPattern (nameBits y) p ⊓ bitPattern (nameBits x) p) ⊓ R y x
  rw [inf_comm (bitPattern (nameBits x) p)]


/-- A raw name together with global hereditary membership, used only to
index the join of available lower bounds. -/
abbrev HereditaryName (I : Type) :=
  {a : bSet (CollapseCohen.Algebra I) //
    (⊤ : CollapseCohen.Algebra I) ≤ hereditary a}

theorem positive_level_of_decreasing_graph [Uncountable I]
    (C : Code B₀)
    (hC : ∀ i, (⊤ : B₀) ≤ hereditary (fields C i))
    {f : bSet B₀} {Γ : B₀} (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (h D A : bSet B₀)
    (hhH : (⊤ : B₀) ≤ hereditary h) (hDH : (⊤ : B₀) ≤ hereditary D)
    (p : Condition ℕ) (hh : Γ ≤ is_function (bv_powerset omega) A h)
    (hD : Γ ≤ is_function A A D)
    (hdom : ∀ a, Γ ⊓ (a ∈ᴮ A) ≤ a ∈ᴮ C.domain)
    (hdec : ∀ u a, Γ ⊓ (pair u a ∈ᴮ D) ≤ less C a u) :
    Γ ≤ ⨆ a : HereditaryName I, (a.val ∈ᴮ A) ⊓ (nullValue (level C h p a.val))ᶜ := by
  apply ProductBooleanLocalBounds.positive_upper_level_cylinder
    Flypitch.principalOpens_denseOmegaClosed Γ p
    (fun a : HereditaryName I => a.val ∈ᴮ A)
    (fun a => level C h p a.val) (comparison C h D p)
    (comparison_ext_left _ _ _ _) (comparison_ext_right _ _ _ _)
  · intro x hx
    obtain ⟨a, haH, ha⟩ := comparison_section C h D A hhH hDH p hh hD x hx
    exact ⟨⟨a, haH⟩, ha⟩
  · exact comparison_cover C hf h D A hhH hDH p hh hD hdom hdec
  · intro Δ _hΔ hs
    exact ProductArithmeticLowerRegularity.comparison_null_of_null_sections_of_hereditary
      C h D p Δ (fun i => le_top.trans (hC i))
      (le_top.trans hhH) (le_top.trans hDH) hs

theorem positive_position_level [Uncountable I]
    (C : Code B₀)
    (hC : ∀ i, (⊤ : B₀) ≤ hereditary (fields C i))
    {f : bSet B₀} {Γ : B₀} (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (A : bSet B₀) (hAH : (⊤ : B₀) ≤ hereditary A)
    (hA : ∀ x, Γ ⊓ (x ∈ᴮ A) = Γ ⊓ position C (naturalImage C f hf) x)
    (h : bSet B₀) (hhH : (⊤ : B₀) ≤ hereditary h)
    (hh : Γ ≤ is_function (bv_powerset omega) A h) (p : Condition ℕ) :
    Γ ≤ ⨆ a : HereditaryName I, (a.val ∈ᴮ A) ⊓ (nullValue (level C h p a.val))ᶜ := by
  obtain ⟨D, hDH, hD, _, hdec⟩ :=
    ProductHereditaryHalvingGraph.exists_halving_graph C hC hf A hAH hA
  exact positive_level_of_decreasing_graph C hC hf h D A hhH hDH p hh hD
    (fun a => (hA a).le.trans (inf_le_right.trans inf_le_left))
    (fun u a => (hdec u a).trans inf_le_right)

/-- Every cylinder has a genuine ground subcylinder on which the graph
lies strictly above a globally hereditary position, modulo the actual
product category ideal. The original arithmetic condition is unchanged. -/
theorem local_position_lower_bound [Uncountable I]
    (C : Code B₀)
    (hC : ∀ i, (⊤ : B₀) ≤ hereditary (fields C i))
    {f : bSet B₀} {Γ : B₀} (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (A : bSet B₀) (hAH : (⊤ : B₀) ≤ hereditary A)
    (hA : ∀ x, Γ ⊓ (x ∈ᴮ A) = Γ ⊓ position C (naturalImage C f hf) x)
    (h : bSet B₀) (hhH : (⊤ : B₀) ≤ hereditary h)
    (hh : Γ ≤ is_function (bv_powerset omega) A h) (p : Condition ℕ) :
    Γ ≤ ⨆ a : HereditaryName I, (a.val ∈ᴮ A) ⊓
      ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
        nullValue (fun r => bitPattern (nameBits r) q.val ⊓
          (⨆ v : bSet B₀, (pair r v ∈ᴮ h) ⊓ guardedLess C a.val v)ᶜ) := by
  have hp := positive_position_level C hC hf A hAH hA h hhH hh p
  apply (le_inf le_rfl hp).trans
  apply ProductBooleanLocalBounds.local_bound_of_positive_levels_subpattern
    Flypitch.principalOpens_denseOmegaClosed Γ p
    (fun a : HereditaryName I => a.val ∈ᴮ A)
    (fun a => level C h p a.val)
    (fun a r => (⨆ v : bSet B₀, (pair r v ∈ᴮ h) ⊓ guardedLess C a.val v)ᶜ)
    (fun _ => ⊥)
  · intro a
    exact ProductArithmeticLowerRegularity.level_local_decision_of_hereditary C h a.val p Γ
      (fun i => le_top.trans (hC i)) (le_top.trans hhH) (le_top.trans a.property)
  · exact fun _ _ => inf_le_right.trans inf_le_left
  · rw [nullValue_bot]; exact le_top
  · intro a r
    rw [sup_bot_eq]
    exact inf_le_right.trans (compl_le_compl inf_le_right)

end Scotts.Cohen.ProductHereditaryArithmeticLocalBounds
end Mod_Scotts_Cohen_ProductHereditaryArithmeticLocalBounds

section Mod_Scotts_Cohen_ProductHereditaryBoundUniformization
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Actual globally hereditary total bound graphs for finite and infinite
flip prefix relations. The original condition controls the range and the
null exceptional set; no hereditary-model interpretation is required. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryBoundUniformization

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanBitAt ElementaryMapExtraction ArithmeticOperations
open BooleanPrefixRelation ProductHereditaryBoundRelation ProductHereditaryPositionDefault
open ProductODPresentations

variable {I : Type} [Uncountable I]

local instance productHereditaryBoundUniformizationTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

theorem exists_total_bound_graph (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (F A : bSet (CollapseCohen.Algebra I))
    (hFH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F)
    (hAH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A)
    (hA : ∀ H, Γ ⊓ (H ∈ᴮ A) =
      Γ ⊓ BooleanPowerTwoPositions.position C (naturalImage C f hf) H)
    (hcodes : ∀ r a : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair r a ∈ᴮ F) ≤
      (r ⊆ᴮ omega) ⊓ ((a ∈ᴮ C.domain) ⊓ ⨅ k : ℕ,
        _root_.biimp (numeral k ∈ᴮ r) (bit C a (naturalImage C f hf (2 ^ k)))))
    (hconull : ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (GraphTotalization.domainValue F r)ᶜ) = ⊤)
    (agree : Bool) (n : ℕ) :
    ∃ c H : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary c ∧
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary H ∧
      (Γ ≤ c =ᴮ naturalImage C f hf (2 ^ n)) ∧
      ((⊤ : CollapseCohen.Algebra I) ≤ is_func H) ∧
      (∀ r : bSet (CollapseCohen.Algebra I), r ⊆ᴮ omega ≤
        ⨆ y : bSet (CollapseCohen.Algebra I), pair r y ∈ᴮ H) ∧
      (∀ r y : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair r y ∈ᴮ H) ≤ y ∈ᴮ A) ∧
      Γ ≤ ProductCategoryIdeal.nullValue (I := I)
        (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
        (fun r => ⨆ y : bSet (CollapseCohen.Algebra I),
          (pair r y ∈ᴮ H) ⊓ (query C F (prefixTree agree) c agree n r y)ᶜ) := by
  have hcH : Γ ≤ ProductHereditary.hereditary (naturalImage C f hf (2 ^ n)) :=
    (le_inf (le_top.trans (hC 0)) (naturalImage_mem C f hf _)).trans
      (ProductHereditary.hereditary_transitive C.domain _)
  obtain ⟨c, hcH, hc⟩ := ProductHereditaryCandidate.local_completion
    (naturalImage C f hf (2 ^ n)) hcH
  let R := relation C F A (prefixTree agree) c agree n
  have hRH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary R :=
    relation_hereditary C F A (prefixTree agree) c agree n hC hFH hAH hcH
  have hdomain : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (⨆ y : bSet (CollapseCohen.Algebra I), (y ∈ᴮ A) ⊓ (pair r y ∈ᴮ R))ᶜ) :=
    ProductHereditaryPrefixBounds.bound_domain_conull F hf hsat hA agree n hc hcodes hconull
  obtain ⟨a₀, haH, ha₀⟩ := exists_hereditary_position_default C hC hf hsat
  have haA : Γ ≤ a₀ ∈ᴮ A :=
    ((le_inf le_rfl ha₀).trans_eq (hA a₀).symm).trans inf_le_right
  obtain ⟨H, hHH, hfunc, htotal, hrange, hbad⟩ :=
    ProductUniformizationConullDomain.exists_total_conull_domain_uniformization
      A R a₀ hAH hRH haH haA hdomain
  refine ⟨c, H, hcH, hHH, hc, hfunc, htotal, hrange, ?_⟩
  apply hbad.trans
  apply ProductCategoryIdeal.nullValue_antitone
  intro r
  apply iSup_mono
  intro y
  apply inf_le_inf_left
  apply compl_le_compl
  change pair r y ∈ᴮ relation C F A (prefixTree agree) c agree n ≤ _
  rw [pair_mem_relation]
  exact inf_le_right

end Scotts.Cohen.ProductHereditaryBoundUniformization
end Mod_Scotts_Cohen_ProductHereditaryBoundUniformization

section Mod_Scotts_Cohen_ProductHereditaryPrefixLevelTransfer
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Local lower levels imply actual arithmetic prefix assertions, with the
bound function's null query errors retained in the product category ideal. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryPrefixLevelTransfer

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanArithmeticGuardedCovariance
open BooleanOrderTypes BooleanPrefixRelation ProductHereditaryBoundRelation ArithmeticLowerQueries OpenReading

variable {I : Type}

local instance productHereditaryPrefixLevelTransferTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

noncomputable def lowerLevel (C : Code (CollapseCohen.Algebra I)) (h a r : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  ⨆ v : bSet (CollapseCohen.Algebra I), (pair r v ∈ᴮ h) ⊓ guardedLess C a v

noncomputable def badQuery (C : Code (CollapseCohen.Algebra I)) (F h cutoff : bSet (CollapseCohen.Algebra I))
    (agree : Bool) (n : ℕ) (r : bSet (CollapseCohen.Algebra I)) : CollapseCohen.Algebra I :=
  ⨆ v : bSet (CollapseCohen.Algebra I), (pair r v ∈ᴮ h) ⊓
    (query C F (prefixTree agree) cutoff agree n r v)ᶜ

theorem lower_level_bad_query {C : Code (CollapseCohen.Algebra I)} {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (F h cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) (a r : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ (lowerLevel C h a r ⊓ (query C F (prefixTree agree) cutoff agree n r a)ᶜ) ≤
      badQuery C F h cutoff agree n r := by
  have hmono (v : bSet (CollapseCohen.Algebra I)) :
      (Γ ⊓ guardedLess C a v) ⊓ query C F (prefixTree agree) cutoff agree n r v ≤
        query C F (prefixTree agree) cutoff agree n r a := by
    exact BooleanPrefixGraphQuery.query_antitone_of_less (inf_le_left.trans hf) agree
      F cutoff a v r (flip agree n r)
      (inf_le_right.trans (inf_le_left.trans (iInf_le _ (0 : Fin 2))))
      (inf_le_right.trans (inf_le_left.trans (iInf_le _ (1 : Fin 2))))
      (inf_le_right.trans inf_le_right)
  unfold lowerLevel badQuery
  rw [iSup_inf_eq, inf_iSup_eq]
  apply iSup_le; intro v
  apply le_iSup_of_le v
  refine le_inf (inf_le_right.trans (inf_le_left.trans inf_le_left)) ?_
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  have hp : (Γ ⊓ (((pair r v ∈ᴮ h) ⊓ guardedLess C a v) ⊓
      (query C F (prefixTree agree) cutoff agree n r a)ᶜ)) ⊓
      query C F (prefixTree agree) cutoff agree n r v ≤
        query C F (prefixTree agree) cutoff agree n r a :=
    (le_inf (le_inf (inf_le_left.trans inf_le_left)
      (inf_le_left.trans (inf_le_right.trans (inf_le_left.trans inf_le_right))))
      inf_le_right).trans (hmono v)
  exact (le_inf hp (inf_le_left.trans (inf_le_right.trans inf_le_right))).trans_eq inf_compl_eq_bot

theorem bad_query_cover {C : Code (CollapseCohen.Algebra I)} {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (F h cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) (a r : bSet (CollapseCohen.Algebra I)) :
    Γ ⊓ (query C F (prefixTree agree) cutoff agree n r a)ᶜ ≤
      (lowerLevel C h a r)ᶜ ⊔ badQuery C F h cutoff agree n r := by
  have hl : (Γ ⊓ (query C F (prefixTree agree) cutoff agree n r a)ᶜ) ⊓ lowerLevel C h a r ≤
      badQuery C F h cutoff agree n r := by
    simpa only [inf_assoc, inf_left_comm, inf_comm] using
      lower_level_bad_query hf F h cutoff agree n a r
  calc
    Γ ⊓ (query C F (prefixTree agree) cutoff agree n r a)ᶜ =
        ((Γ ⊓ (query C F (prefixTree agree) cutoff agree n r a)ᶜ) ⊓ lowerLevel C h a r) ⊔
        ((Γ ⊓ (query C F (prefixTree agree) cutoff agree n r a)ᶜ) ⊓ (lowerLevel C h a r)ᶜ) :=
      sup_inf_inf_compl.symm
    _ ≤ _ := sup_le
      (hl.trans le_sup_right)
      (inf_le_right.trans le_sup_left)

theorem local_prefix_of_lower_level {C : Code (CollapseCohen.Algebra I)} {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (F h cutoff : bSet (CollapseCohen.Algebra I)) (agree : Bool) (n : ℕ) (a : bSet (CollapseCohen.Algebra I))
    (q : Condition ℕ) :
    Γ ⊓ (ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (fun r => bitPattern (nameBits r) q ⊓ (lowerLevel C h a r)ᶜ) ⊓
      ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (badQuery C F h cutoff agree n)) ≤
      ProductCategoryIdeal.nullValue (I := I) (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) (fun r => bitPattern (nameBits r) q ⊓
        (query C F (prefixTree agree) cutoff agree n r a)ᶜ) := by
  apply ProductCategoryIdeal.nullValue_of_cover Flypitch.principalOpens_denseOmegaClosed Γ _ _ _
  intro r
  have hc : Γ ⊓ (bitPattern (nameBits r) q ⊓ (query C F (prefixTree agree) cutoff agree n r a)ᶜ) ≤
      bitPattern (nameBits r) q ⊓ ((lowerLevel C h a r)ᶜ ⊔ badQuery C F h cutoff agree n r) :=
    le_inf (inf_le_right.trans inf_le_left)
    ((le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
      (bad_query_cover hf F h cutoff agree n a r))
  apply hc.trans
  rw [inf_sup_left]
  exact sup_le_sup le_rfl inf_le_right

end Scotts.Cohen.ProductHereditaryPrefixLevelTransfer
end Mod_Scotts_Cohen_ProductHereditaryPrefixLevelTransfer

section Mod_Scotts_Cohen_ProductHereditaryLocalPrefixBounds
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
/-! Local arithmetic prefix bounds in every prescribed ground cylinder.
The cutoff is chosen before the cylinder, and every name and Boolean value
remains in the actual collapse--Cohen product. -/

open bSet Lattice
open scoped Flypitch

namespace Scotts.Cohen.ProductHereditaryLocalPrefixBounds

set_option backward.isDefEq.respectTransparency false

open Scotts.Forcing BooleanArithmeticTruth BooleanBitAt ElementaryMapExtraction ArithmeticOperations
open BooleanPrefixRelation BooleanPowerTwoPositions ProductHereditaryBoundRelation
open ProductHereditaryBoundUniformization ProductHereditaryPrefixLevelTransfer OpenReading
open ProductODPresentations

variable {I : Type} [Uncountable I]

local instance productHereditaryLocalPrefixBoundsTopology :
    TopologicalSpace (CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals) :=
  Flypitch.collapseSpace CollapseCohen.GroundOmegaOne CollapseCohen.GroundReals

/-- The actual finite- or infinite-flip bound graph yields a local prefix
bound in every ground cylinder. Its cutoff and chosen bound are globally
product-hereditary, while all arithmetic assertions retain `Γ`. -/
theorem exists_local_prefix_bounds
    (C : Code (CollapseCohen.Algebra I))
    (hC : ∀ i, (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary (fields C i))
    {f : bSet (CollapseCohen.Algebra I)} {Γ : CollapseCohen.Algebra I}
    (hf : Γ ≤ ElementaryMapValues.value canonical C f)
    (hsat : Γ ≤ ArithmeticRowValues.saturated C)
    (F A : bSet (CollapseCohen.Algebra I))
    (hFH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary F)
    (hAH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary A)
    (hA : ∀ H, Γ ⊓ (H ∈ᴮ A) = Γ ⊓ position C (naturalImage C f hf) H)
    (hcodes : ∀ r a : bSet (CollapseCohen.Algebra I), Γ ⊓ (pair r a ∈ᴮ F) ≤
      (r ⊆ᴮ omega) ⊓ ((a ∈ᴮ C.domain) ⊓ ⨅ k : ℕ,
        _root_.biimp (numeral k ∈ᴮ r) (bit C a (naturalImage C f hf (2 ^ k)))))
    (hconull : ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (fun r => (GraphTotalization.domainValue F r)ᶜ) = ⊤)
    (agree : Bool) (n : ℕ) :
    ∃ c : bSet (CollapseCohen.Algebra I),
      (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary c ∧
      Γ ≤ c =ᴮ naturalImage C f hf (2 ^ n) ∧
      ∀ p : Condition ℕ, Γ ≤ ⨆ d : bSet (CollapseCohen.Algebra I),
        position C (naturalImage C f hf) d ⊓
          ⨆ q : {q : Condition ℕ // q.value ≤ p.value},
            ProductCategoryIdeal.nullValue (I := I)
              (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
              (fun r => bitPattern (nameBits r) q.val ⊓
                (query C F (prefixTree agree) c agree n r d)ᶜ) := by
  obtain ⟨c, H, hcH, hHH, hc, hfunc, htotal, hrange, hbad⟩ :=
    exists_total_bound_graph C hC hf hsat F A hFH hAH hA hcodes hconull agree n
  let X : bSet (CollapseCohen.Algebra I) := bv_powerset omega
  let H' := ProductHereditaryFunctionRestriction.graph X A H
  have hXH : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary X :=
    ProductUniformizationBelow.hereditary_reals
  have hH'H : (⊤ : CollapseCohen.Algebra I) ≤ ProductHereditary.hereditary H' :=
    ProductHereditaryFunctionRestriction.graph_hereditary X A H hXH hAH hHH
  have hh : Γ ≤ is_function X A H' :=
    ProductHereditaryFunctionRestriction.is_function X A H
      (le_top.trans hfunc)
      (fun r => (bv_powerset_spec.mpr inf_le_right).trans (htotal r)) hrange
  have hbad' : Γ ≤ ProductCategoryIdeal.nullValue (I := I)
      (X := CollapseCohen.GroundOmegaOne → CollapseCohen.GroundReals)
      (badQuery C F H' c agree n) := by
    apply hbad.trans
    apply ProductCategoryIdeal.nullValue_antitone
    intro r
    apply iSup_mono
    intro y
    exact inf_le_inf_right _
      (ProductHereditaryFunctionRestriction.pair_le X A H r y)
  refine ⟨c, hcH, hc, fun p => ?_⟩
  have hl := ProductHereditaryArithmeticLocalBounds.local_position_lower_bound
    C hC hf A hAH hA H' hH'H hh p
  apply (le_inf (le_rfl : Γ ≤ Γ) hl).trans
  rw [inf_iSup_eq]
  apply iSup_le
  intro a
  apply le_iSup_of_le a.val
  apply le_inf
  · exact ((le_inf inf_le_left (inf_le_right.trans inf_le_left)).trans_eq
      (hA a.val)).trans inf_le_right
  · apply (le_inf inf_le_left (inf_le_right.trans inf_le_right)).trans
    rw [inf_iSup_eq]
    apply iSup_le
    intro q
    apply le_iSup_of_le q
    exact (le_inf inf_le_left (le_inf inf_le_right (inf_le_left.trans hbad'))).trans
      (local_prefix_of_lower_level hf F H' c agree n a.val q.val)

end Scotts.Cohen.ProductHereditaryLocalPrefixBounds
end Mod_Scotts_Cohen_ProductHereditaryLocalPrefixBounds


