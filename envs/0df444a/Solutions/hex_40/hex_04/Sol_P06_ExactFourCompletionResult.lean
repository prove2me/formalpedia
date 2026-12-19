-- Prove2me | solution 1 for P06_ExactFourCompletionResult
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T15:47:40.724729+00:00
-- url     : https://prove2.me/submissions/e998f330-38b6-416b-804a-34c3258a349e

import Definitions.hex_a2.hex_d2.Def_P06_ExactFourCompletionModel
import Theorems.hex_e5.hex_4c.Thm_P06_CyclicResidualFreshBucketsOddEven
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

open P06ExactFourCompletion

namespace P06ExactFourCompletion


/-- F=0: the architecture has no clause at all, hence is feasible exactly
when there are no old deficit occurrences. This branch constructs no `mod`
labels and introduces no fictitious variable 0. -/
theorem zero_fresh_count_classification (D : Nat) :
    (∃ P S Q : Nat, D = 2 * P + S ∧ 0 = P + 2 * S + 3 * Q) ↔ D = 0 := by
  constructor
  · rintro ⟨P, S, Q, hD, hSlots⟩
    omega
  · rintro rfl
    exact ⟨0, 0, 0, by omega, by omega⟩

/-- F=1: distinct-variable singletons and pure 3-clauses do not exist. -/
theorem one_fresh_count_classification (D M : Nat) :
    (∃ P S Q : Nat,
      D = 2 * P + S ∧ 4 = P + 2 * S + 3 * Q ∧
      S = 0 ∧ Q = 0 ∧ P ≤ M) ↔ D = 8 ∧ 4 ≤ M := by
  constructor
  · rintro ⟨P, S, Q, hD, hSlots, hS, hQ, hP⟩
    constructor <;> omega
  · rintro ⟨hD, hM⟩
    refine ⟨4, 0, 0, ?_, ?_, rfl, rfl, ?_⟩ <;> omega

/-- F=2: a pure clause cannot have three distinct fresh variables, so all
four copies of each of the two fresh variables must come from mixed clauses. -/
theorem two_fresh_count_classification (D M : Nat)
    (hM : 2 * M ≤ D) :
    (∃ P S Q : Nat,
      D = 2 * P + S ∧ 8 = P + 2 * S + 3 * Q ∧
      Q = 0 ∧ P ≤ M) ↔
    ∃ P : Nat, 3 * P + 8 = 2 * D ∧ P ≤ M := by
  constructor
  · rintro ⟨P, S, Q, hD, hSlots, hQ, hP⟩
    exact ⟨P, by omega, hP⟩
  · rintro ⟨P, hEquation, hP⟩
    refine ⟨P, D - 2 * P, 0, ?_, ?_, rfl, hP⟩ <;> omega


private theorem owner111_0 : oldStubOwner [1, 1, 1] 0 = 0 := by decide
private theorem owner111_1 : oldStubOwner [1, 1, 1] 1 = 1 := by decide
private theorem owner111_2 : oldStubOwner [1, 1, 1] 2 = 2 := by decide

private theorem owner141_0 : oldStubOwner [1, 4, 1] 0 = 0 := by decide
private theorem owner141_1 : oldStubOwner [1, 4, 1] 1 = 1 := by decide
private theorem owner141_2 : oldStubOwner [1, 4, 1] 2 = 1 := by decide
private theorem owner141_3 : oldStubOwner [1, 4, 1] 3 = 1 := by decide
private theorem owner141_4 : oldStubOwner [1, 4, 1] 4 = 1 := by decide
private theorem owner141_5 : oldStubOwner [1, 4, 1] 5 = 2 := by decide


private theorem pure111_exact :
    residualFreshOnlyClauseFamily 3 3 3 =
      [[Sum.inr 0, Sum.inr 1, Sum.inr 2],
       [Sum.inr 0, Sum.inr 1, Sum.inr 2],
       [Sum.inr 0, Sum.inr 1, Sum.inr 2]] := by
  decide

theorem formula111_exact : formula111 =
    [[Sum.inl 0, Sum.inl 2, Sum.inr 0],
     [Sum.inl 1, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2]] := by
  unfold formula111 completeFormula
  rw [indexedMixedFamily_forget, pure111_exact]
  simp [positionalMixedFamily, positionalMixedPairFamily,
    positionalMixedSingletonFamily, pairs111, singles111,
    owner111_0, owner111_1, owner111_2, List.zipIdx]

private theorem pure141_exact :
    residualFreshOnlyClauseFamily 3 6 2 =
      [[Sum.inr 0, Sum.inr 1, Sum.inr 2],
       [Sum.inr 0, Sum.inr 1, Sum.inr 2]] := by
  decide

theorem formula141_exact : formula141 =
    [[Sum.inl 0, Sum.inl 1, Sum.inr 0],
     [Sum.inl 2, Sum.inl 1, Sum.inr 1],
     [Sum.inl 1, Sum.inr 2, Sum.inr 0],
     [Sum.inl 1, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2]] := by
  unfold formula141 completeFormula
  rw [indexedMixedFamily_forget, pure141_exact]
  simp [positionalMixedFamily, positionalMixedPairFamily,
    positionalMixedSingletonFamily, pairs141, singles141,
    owner141_0, owner141_1, owner141_2, owner141_3, owner141_4,
    owner141_5, List.zipIdx]

private theorem pure00_exact :
    residualFreshOnlyClauseFamily 3 0 4 =
      [[Sum.inr 0, Sum.inr 1, Sum.inr 2],
       [Sum.inr 0, Sum.inr 1, Sum.inr 2],
       [Sum.inr 0, Sum.inr 1, Sum.inr 2],
       [Sum.inr 0, Sum.inr 1, Sum.inr 2]] := by
  decide

theorem formula00_exact : formula00 =
    [[Sum.inr 0, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2],
     [Sum.inr 0, Sum.inr 1, Sum.inr 2]] := by
  unfold formula00 completeFormula
  rw [indexedMixedFamily_forget, pure00_exact]
  simp [positionalMixedFamily, positionalMixedPairFamily,
    positionalMixedSingletonFamily, pairs00, singles00]


theorem used_positions_partition_examples : UsedPositionsPartitionClaim := by
  constructor <;> [decide; constructor <;> decide]


theorem buckets_used_for_each_positive_residual_case :
    BucketExamplesClaim := by
  have h111 : residualPaddingStatement := P06_CyclicResidualFreshBucketsOddEven
  have h1 := h111 3 3 3 (by decide) (by decide) (by decide)
  have h141 := h111 3 6 2 (by decide) (by decide) (by decide)
  have h00 := h111 3 0 4 (by decide) (by decide) (by decide)
  exact ⟨h1.2.2.1, h1.2.2.2, h141.2.2.1, h141.2.2.2,
    h00.2.2.1, h00.2.2.2⟩

theorem odd_L_bucket_example : OddLExampleClaim := by
  have h : residualPaddingStatement := P06_CyclicResidualFreshBucketsOddEven
  have hb := h 4 13 1 (by decide) (by decide) (by decide)
  refine ⟨by decide, by decide, hb.2.2.1, ?_⟩
  intro c hc
  exact hb.2.2.2 c hc


theorem odd_L_is_minimal_F : OddLMinimalClaim := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro F hLower hCapacity
  change 13 ≤ 4 * F at hCapacity
  omega


theorem odd_L3_minimal_example : OddL3ExampleClaim := by
  have hb := P06_CyclicResidualFreshBucketsOddEven 4 7 3
    (by decide) (by decide) (by decide)
  refine ⟨?_, by decide, hb.2.2.1, ?_⟩
  · refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
    intro F hLower hCapacity hCongruence
    norm_num [List.sum] at hCapacity hCongruence
    omega
  · intro c hc
    exact hb.2.2.2 c hc


theorem odd_L_profile_maxima : OddLProfilesMaximaClaim := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · intro d hd
    simp at hd
    omega
  · intro d hd
    simp at hd
    omega


theorem completion111_exact_four : Completion111Claim := by
  unfold Completion111Claim
  rw [formula111_exact]
  refine ⟨?_, ?_, ?_, indexedOldStubAt_bijective _⟩ <;> decide


theorem completion141_exact_four : Completion141Claim := by
  unfold Completion141Claim
  rw [formula141_exact]
  refine ⟨?_, ?_, ?_, indexedOldStubAt_bijective _⟩ <;> decide


theorem completion00_exact_four : Completion00Claim := by
  unfold Completion00Claim
  rw [formula00_exact]
  refine ⟨?_, ?_, ?_, indexedOldStubAt_bijective _⟩ <;> decide



theorem all_small_fresh_count_classifications :
    F0CountClassClaim ∧ F1CountClassClaim ∧ F2CountClassClaim := by
  exact ⟨zero_fresh_count_classification,
    fun D M => one_fresh_count_classification D M,
    fun D M hM => two_fresh_count_classification D M hM⟩
theorem requested_profiles_infeasible_F1 : InfeasibleF1Claim := by
  refine ⟨?_, ?_, ?_⟩ <;> simp_all


theorem requested_profiles_infeasible_F2 : InfeasibleF2Claim := by
  refine ⟨?_, ?_, ?_⟩ <;> simp_all <;> omega

theorem fresh_edge_obstructions : FreshEdgeObstructionClaim := by
  refine ⟨?_, ?_, ⟨?_⟩⟩
  · intro a b h
    have hab : a = b := Subsingleton.elim _ _
    subst b
    simp at h
  · intro a b c h
    fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all
  · intro x
    exact Fin.elim0 x


theorem requested_profiles_at_F0 : InfeasibleF0Claim := by
  refine ⟨rfl, by simp, ?_, ?_⟩ <;> rintro ⟨P, S, Q, hD, hSlots⟩ <;> omega
theorem empty_profile_at_F0_degrees : EmptyProfileF0Claim := by
  unfold EmptyProfileF0Claim
  simp [zeroFreshCompletion]

/-- Checked completion record: indexed old occurrences are transferred to
real owner literals exactly once for the three requested profiles; the
imported residual-bucket theorem supplies each pure clause, and finite
counting verifies all final degrees and edge-case obstructions. -/
theorem P06_ExactFourCompletionResult :
    formula111 = [[Sum.inl 0, Sum.inl 2, Sum.inr 0],
                  [Sum.inl 1, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    formula141 = [[Sum.inl 0, Sum.inl 1, Sum.inr 0],
                  [Sum.inl 2, Sum.inl 1, Sum.inr 1],
                  [Sum.inl 1, Sum.inr 2, Sum.inr 0],
                  [Sum.inl 1, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    formula00 = [[Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    Completion111Claim ∧
    Completion141Claim ∧
    Completion00Claim ∧
    UsedPositionsPartitionClaim ∧
    BucketExamplesClaim ∧
    InfeasibleF1Claim ∧
    InfeasibleF2Claim ∧
    InfeasibleF0Claim ∧
    EmptyProfileF0Claim ∧
    F0CountClassClaim ∧ F1CountClassClaim ∧ F2CountClassClaim ∧
    FreshEdgeObstructionClaim ∧ OddLExampleClaim ∧ OddLMinimalClaim ∧
    OddL3ExampleClaim ∧ OddLProfilesMaximaClaim := by
  exact ⟨formula111_exact, formula141_exact, formula00_exact,
    completion111_exact_four, completion141_exact_four, completion00_exact_four,
    used_positions_partition_examples, buckets_used_for_each_positive_residual_case,
    requested_profiles_infeasible_F1, requested_profiles_infeasible_F2,
    requested_profiles_at_F0, empty_profile_at_F0_degrees,
    all_small_fresh_count_classifications.1,
    all_small_fresh_count_classifications.2.1,
    all_small_fresh_count_classifications.2.2,
    fresh_edge_obstructions, odd_L_bucket_example, odd_L_is_minimal_F,
    odd_L3_minimal_example, odd_L_profile_maxima⟩

#print axioms P06_ExactFourCompletionResult
#print axioms completion111_exact_four
#print axioms completion141_exact_four
#print axioms completion00_exact_four
#print axioms buckets_used_for_each_positive_residual_case

end P06ExactFourCompletion
theorem solution :
    formula111 = [[Sum.inl 0, Sum.inl 2, Sum.inr 0],
                  [Sum.inl 1, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    formula141 = [[Sum.inl 0, Sum.inl 1, Sum.inr 0],
                  [Sum.inl 2, Sum.inl 1, Sum.inr 1],
                  [Sum.inl 1, Sum.inr 2, Sum.inr 0],
                  [Sum.inl 1, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                  [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    formula00 = [[Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2],
                 [Sum.inr 0, Sum.inr 1, Sum.inr 2]] ∧
    Completion111Claim ∧
    Completion141Claim ∧
    Completion00Claim ∧
    UsedPositionsPartitionClaim ∧
    BucketExamplesClaim ∧
    InfeasibleF1Claim ∧
    InfeasibleF2Claim ∧
    InfeasibleF0Claim ∧
    EmptyProfileF0Claim ∧
    F0CountClassClaim ∧ F1CountClassClaim ∧ F2CountClassClaim ∧
    FreshEdgeObstructionClaim ∧ OddLExampleClaim ∧ OddLMinimalClaim ∧
    OddL3ExampleClaim ∧ OddLProfilesMaximaClaim :=
  P06ExactFourCompletion.P06_ExactFourCompletionResult

#print axioms solution
