-- Prove2me | solution 1 for Scotts.Cohen.ProductScottReduction.isSatisfiable_scottCH_of_arithmetic_obstruction
-- status  : ACCEPTED   (prove)
-- author  : @kmehltretter82
-- created : 2026-11-30T05:10:03.570325+00:00
-- url     : https://prove2.me/submissions/f5748e75-b12d-4a79-88cd-7edb69992274

import Mathlib.ModelTheory.Satisfiability
import Definitions.hex_5a.hex_8d.Def_definable_saturated_arithmetic
import Definitions.hex_a3.hex_ac.Def_definable_saturated_scotts_51

/-!
Ported from Elliot Glazer's Apache-2.0 formalization `definable-saturated`
(commit `e683bba9e758323b43dd1d6206ed2f6fc9510f06`) and `erdos501` / `Flypitch4`
(Jesse Han and Floris van Doorn, Lean 4 port by Ian Klatzco, Apache-2.0).
-/

open FirstOrder FirstOrder.Language Fol bSet Lattice Erdos501.FOL
open scoped FirstOrder Flypitch

section ReductionHelpers
set_option allowUnsafeReducibility true in attribute [local reducible] Fol.bounded_term Fol.closed_preterm Fol.closed_term bSet.type
open Scotts.Cohen Scotts.Forcing BooleanArithmeticTruth ProductHereditary ProductDefinitionCodes
open ProductHereditaryCandidate ProductODPresentations Scotts.FOL.ScottStatement
open Scotts.Cohen.ProductScottReduction

set_option backward.isDefEq.respectTransparency false

variable {I : Type}

theorem hereditaryObstruction_iff_arithmeticObstruction :
    HereditaryObstruction I ↔ ArithmeticObstruction I := by
  constructor
  · intro h D f Γ hH hv hs hf
    have hp := presentation_hereditary D (hH 0) (hH 1) (hH 2) (hH 3) (hH 4)
    have he : Γ ≤ extensionValue D := by
      rw [extensionValue_realize]
      exact le_inf hv (le_inf (le_iSup_of_le f hf) hs)
    exact he.trans (h D hp)
  · intro h D hH
    let Γ := extensionValue D
    have he : Γ ≤ valid D ⊓
        ((⨆ f : bSet (CollapseCohen.Algebra I), ElementaryMapValues.value canonical D f) ⊓
          ArithmeticRowValues.saturated D) := (extensionValue_realize D).le
    obtain ⟨f, hf⟩ := exists_convert (he.trans (inf_le_right.trans inf_le_left))
      (NaturalEmbeddingValues.value_graph_ext canonical D)
    exact h D f Γ (fields_hereditary D hH) (he.trans inf_le_left)
      (he.trans (inf_le_right.trans inf_le_right)) hf

variable [Uncountable I]

theorem noODFormula_value (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hobs : HereditaryObstruction I) (C : Code (CollapseCohen.Algebra I)) :
    (⊤ : CollapseCohen.Algebra I) ≤
      boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
        (ProductHereditaryCandidate.context C) (tr noODFormula) .nil := by
  rw [noODFormula, tr_imp, tr_not, boolean_realize_bounded_formula,
    boolean_realize_bounded_formula_not, ← _root_.deduction]
  have hcand : boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I))
      (ProductHereditaryCandidate.context C)
      (tr Scotts.Arithmetic.Isomorphisms.saturatedAlephOneFormula) .nil =
      CandidateValues.value C := rfl
  rw [hcand]
  apply le_compl_iff_disjoint_right.mpr
  apply disjoint_iff_inf_le.mpr
  obtain ⟨D, hH, hD⟩ := exists_hereditary_extension hI C
    (inf_le_left.trans inf_le_right) inf_le_right
  exact hD.trans (hobs D hH)

theorem forces_noODSentence (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hobs : HereditaryObstruction I) :
    ⊤ ⊩[V (CollapseCohen.Algebra I)] tr noODSentence := by
  change (⊤ : CollapseCohen.Algebra I) ≤
    boolean_realize_bounded_formula (S := V (CollapseCohen.Algebra I)) .nil
      (tr noODSentence) .nil
  have h0 : noODSentence = noODFormula.all.all.all.all.all := rfl
  rw [h0]
  rw [tr_all, boolean_realize_bounded_formula, V_forall]; apply le_iInf; intro D
  rw [tr_all, boolean_realize_bounded_formula, V_forall]; apply le_iInf; intro z₀
  rw [tr_all, boolean_realize_bounded_formula, V_forall]; apply le_iInf; intro z₁
  rw [tr_all, boolean_realize_bounded_formula, V_forall]; apply le_iInf; intro add
  rw [tr_all, boolean_realize_bounded_formula, V_forall]; apply le_iInf; intro mul
  have hctx : DVec.cons mul (DVec.cons add (DVec.cons z₁ (DVec.cons z₀ (DVec.cons D DVec.nil)))) =
      ProductHereditaryCandidate.context ⟨D, z₀, z₁, add, mul⟩ := rfl
  rw [hctx]
  exact noODFormula_value hI hobs ⟨D, z₀, z₁, add, mul⟩

/-- CH, model existence, and uniqueness are discharged in the actual
product. Only the displayed hereditary arithmetic obstruction remains. -/
theorem forces_scottCH_of_hereditary_obstruction (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hobs : HereditaryObstruction I) :
    ⊤ ⊩[V (CollapseCohen.Algebra I)] tr scottCHSentence :=
  CollapseCohenCH.forces_scottCH_of_noOD hI (forces_noODSentence hI hobs)

theorem forces_scottCH_of_arithmetic_obstruction (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hobs : ArithmeticObstruction I) :
    ⊤ ⊩[V (CollapseCohen.Algebra I)] tr scottCHSentence :=
  forces_scottCH_of_hereditary_obstruction hI
    (hereditaryObstruction_iff_arithmeticObstruction.mpr hobs)

end ReductionHelpers

theorem solution
    {I : Type} [Uncountable I]
    (hI : Cardinal.mk I ≤ Cardinal.continuum)
    (hobs : Scotts.Cohen.ProductScottReduction.ArithmeticObstruction I) :
    (Erdos501.FOL.ZFC ∪ {Scotts.FOL.ScottStatement.scottCHSentence}).IsSatisfiable :=
  Scotts.FOL.isSatisfiable_of_forces (forces_scottCH_of_arithmetic_obstruction hI hobs)
