-- Prove2me | solution 1 for CountingMatroid.Analysis.OmittedRankWeightPolynomial.defect_coefficient_total_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-10-24T15:31:34.336816+00:00
-- url     : https://prove2.me/submissions/fa5e1ef2-57e8-480f-92b2-5b533d4f974e

import Definitions.hex_23.hex_3c.Def_CountingMatroidSupport_Computation_Charged
import Definitions.hex_88.hex_78.Def_CountingMatroidSupport_Computation_Charged_Extension1
import Definitions.hex_43.hex_3e.Def_CountingMatroidSupport_Computation_Charged_Extension2
import Definitions.hex_30.hex_6e.Def_CountingMatroidSupport_Computation_Cost
import Definitions.hex_64.hex_e9.Def_CountingMatroidSupport_Computation_Cost_Extension1
import Definitions.hex_f2.hex_92.Def_CountingMatroidSupport_Computation_Dict
import Definitions.hex_5d.hex_5e.Def_CountingMatroidSupport_Computation_Heap
import Definitions.hex_b3.hex_8b.Def_CountingMatroidSupport_Computation_Machine
import Definitions.hex_c9.hex_4f.Def_CountingMatroidSupport_Computation_Machine_Extension1
import Definitions.hex_8a.hex_b6.Def_CountingMatroidSupport_Computation_Num
import Definitions.hex_5a.hex_35.Def_CountingMatroidSupport_Computation_Queue
import Definitions.hex_e3.hex_9d.Def_CountingMatroidSupport_Computation_Rand
import Definitions.hex_62.hex_f7.Def_CountingMatroidSupport_Computation_Roster
import Definitions.hex_66.hex_af.Def_CountingMatroidSupport_Computation_Slot
import Definitions.hex_63.hex_ed.Def_CountingMatroidSupport_Computation_Space
import Definitions.hex_92.hex_04.Def_CountingMatroidSupport_Computation_Std
import Definitions.hex_30.hex_e3.Def_CountingMatroid_Analysis_BoundedRunPhase
import Definitions.hex_47.hex_3d.Def_CountingMatroid_Analysis_BoundedRunPhaseHistory
import Definitions.hex_b6.hex_b6.Def_CountingMatroid_Analysis_ConditionalDefectCoefficients
import Definitions.hex_73.hex_0c.Def_CountingMatroid_Analysis_FirstPhaseFailure
import Definitions.hex_b3.hex_06.Def_CountingMatroid_Analysis_InitialMultipliersGood
import Definitions.hex_71.hex_c2.Def_CountingMatroid_Analysis_OmittedRankWeightPolynomial
import Definitions.hex_7f.hex_eb.Def_CountingMatroid_Analysis_ScheduleConfidence
import Definitions.hex_b3.hex_3d.Def_CountingMatroid_Analysis_TransversalPartition
import Definitions.hex_80.hex_b6.Def_CountingMatroid_Analysis_TransversalProjection
import Definitions.hex_b8.hex_6f.Def_CountingMatroid_Interface_Pseudocode
import Definitions.hex_a5.hex_3f.Def_CountingMatroid_Interface_Pseudocode_Extension1
import Definitions.hex_b7.hex_23.Def_CountingMatroid_Model_Operations
import Definitions.hex_13.hex_a0.Def_CountingMatroid_Model_Prelude
import Definitions.hex_f0.hex_59.Def_CountingMatroid_Model_Program
import Definitions.hex_a8.hex_2c.Def_CountingMatroid_Model_Run
import Definitions.hex_30.hex_a5.Def_CountingMatroid_Model_Subroutines
import Lean
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Defs
import Mathlib.Algebra.Order.Group.Int
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Combinatorics.Matroid.Rank.ENat
import Mathlib.Data.BitVec
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finsupp.Indicator
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.List.Basic
import Mathlib.Data.List.Induction
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Sort
import Mathlib.Data.Multiset.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Rat.Defs
import Mathlib.Data.Real.Basic
import Mathlib.Data.Set.Card.Arithmetic
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Set.Basic
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Ring.RingNF
import Theorems.hex_e8.hex_24.Thm_CountingMatroid_Analysis_InitialMultipliersGood_classify_defect_iff
import Theorems.hex_4b.hex_be.Thm_CountingMatroid_Analysis_OmittedRankWeightPolynomial_defect_completion_card
import Theorems.hex_0a.hex_e8.Thm_CountingMatroid_Analysis_OmittedRankWeightPolynomial_omitted_rank_coefficient

namespace CountingMatroid.Interface
end CountingMatroid.Interface
namespace CountingMatroid.Meta
end CountingMatroid.Meta
namespace Arlib
end Arlib
namespace CountingMatroid.Analysis.TransversalRankBridge
end CountingMatroid.Analysis.TransversalRankBridge
namespace CountingMatroid.Analysis.GreedyRankCorrect
end CountingMatroid.Analysis.GreedyRankCorrect
section


set_option autoImplicit false

/-!
Conditional transversal and defect totals for the operational rank weights.
The empty assignment recovers the existing partition sums. Positivity and
binary splitting below concern these finite sums; the quadratic signature
inequalities are separate mathematical obligations.
-/

namespace CountingMatroid.Analysis.ConditionalDefectCoefficients

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.TransversalPartition

























/-- INTERNAL: The ordinary pairs of a defect completion have exactly their
prescribed/default bit; the full pair has both bits and the empty pair neither.
TEXLINE: main.tex:383-392 -/
theorem mem_defect_completion {n : ℕ} (σ : Assignment n) (index : DefectIndex n)
    (i : Fin n) (b : Bool) :
    (i, b) ∈ defectCompletion σ index ↔
      (i ≠ index.emptyPair ∧ i ≠ index.fullPair ∧ (σ i).getD false = b) ∨
        i = index.fullPair := by
  classical
  cases b <;> simp [defectCompletion] <;> tauto

/-- INTERNAL: The existing executable classifier accepts each conditioned
defect completion using the existing state-shape characterization.
TEXLINE: main.tex:383-392 -/
theorem defect_completion_classified {n : ℕ} (σ : Assignment n) (index : DefectIndex n) :
    (classifyState (defectCompletion σ index)).val =
      .defect index.emptyPair index.fullPair := by
  apply (InitialMultipliersGood.classify_defect_iff _ index).mpr
  constructor <;> intro i
  all_goals
    rw [mem_defect_completion, mem_defect_completion]
    cases hb : (σ i).getD false <;>
      by_cases he : i = index.emptyPair <;> by_cases hf : i = index.fullPair <;>
        simp_all [index.distinct, index.distinct.symm]

/-- INTERNAL: The conditioned defect completion respects the assignment
when its empty and full pairs are unassigned.
TEXLINE: main.tex:383-392 -/
theorem defect_completion_respects {n : ℕ} (σ : Assignment n) (index : DefectIndex n)
    (he : σ index.emptyPair = none) (hf : σ index.fullPair = none) :
    Respects σ (defectCompletion σ index) := by
  intro i b hb
  have hie : i ≠ index.emptyPair := by rintro rfl; rw [he] at hb; cases hb
  have hif : i ≠ index.fullPair := by rintro rfl; rw [hf] at hb; cases hb
  constructor <;> rw [mem_defect_completion]
  · simp [hie, hif, hb]
  · cases b <;> simp [hie, hif, hb]



end CountingMatroid.Analysis.ConditionalDefectCoefficients

end
set_option autoImplicit false

/-!
The omitted-element rank-weight polynomial, expressed using the operational
paired-rank scan. Its coefficients below are identified with the operational
conditional defect totals. These identities do not assert a Hessian signature
or identify this scan with the rank of a matroid.
-/

namespace CountingMatroid.Analysis.OmittedRankWeightPolynomial
end CountingMatroid.Analysis.OmittedRankWeightPolynomial
open CountingMatroid CountingMatroid.Analysis CountingMatroid.Analysis.OmittedRankWeightPolynomial

open CountingMatroid.Model CountingMatroid.Program
open CountingMatroid.Analysis.ConditionalDefectCoefficients
open scoped BigOperators
open Classical

/-- INTERNAL: Positivity of the polynomial's conditional defect coefficient
sum follows from an actual defect completion and nonnegative coefficients.
TEXLINE: main.tex:383-392,571-625 -/
theorem solution {n : ℕ} (r : ℕ)
    (o₁ o₂ : IndependenceOracle n) (q : ℚ) (hq : 0 < q)
    (σ : Assignment n) (index : DefectIndex n)
    (he : σ index.emptyPair = none) (hf : σ index.fullPair = none) :
    0 < (∑ state : PairedSet n,
      if Respects σ state ∧
          (classifyState state).val = .defect index.emptyPair index.fullPair then
        MvPolynomial.coeff (omittedExponent state) (omittedRankPolynomial r o₁ o₂ q)
      else 0) := by
  classical
  let term := fun state : PairedSet n =>
    if Respects σ state ∧
        (classifyState state).val = .defect index.emptyPair index.fullPair then
      MvPolynomial.coeff (omittedExponent state) (omittedRankPolynomial r o₁ o₂ q)
    else 0
  have hnonneg (state : PairedSet n) : 0 ≤ term state := by
    dsimp only [term]
    split_ifs
    · rw [omitted_rank_coefficient]
      split_ifs
      · exact (pow_pos hq _).le
      · exact le_rfl
    · exact le_rfl
  let S := defectCompletion σ index
  have hS : Respects σ S ∧ (classifyState S).val =
      .defect index.emptyPair index.fullPair :=
    ⟨defect_completion_respects σ index he hf, defect_completion_classified σ index⟩
  have hterm : 0 < term S := by
    dsimp only [term]
    rw [if_pos hS, omitted_rank_coefficient, if_pos (defect_completion_card σ index)]
    exact pow_pos hq _
  exact hterm.trans_le (Finset.single_le_sum (fun state _ => hnonneg state)
    (Finset.mem_univ S))
