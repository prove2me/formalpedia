-- Prove2me | solution 1 for StableMatchingBounds.log_card_stableMatching_le_sum_average_log_candidateCount
-- status  : ACCEPTED   (prove)
-- author  : @Hikaru Wada
-- created : 2026-12-11T09:08:29.043014+00:00
-- url     : https://prove2.me/submissions/8539f1b1-a8c5-4e1f-b283-4392157b3fb2

import Mathlib
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Set.Card
import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Order.Birkhoff
import Mathlib.Order.Irreducible
import Mathlib.Probability.Distributions.Uniform
import Mathlib.Probability.ProbabilityMassFunction.Basic
import Definitions.hex_e7.hex_a7.Def_StableMatchingBounds_Preliminaries_Boundary
import Definitions.hex_49.hex_8b.Def_StableMatchingBounds_Preliminaries_FiniteEntropy
import Definitions.hex_80.hex_bc.Def_StableMatchingBounds_Reveal
import Definitions.hex_54.hex_fa.Def_StableMatchingBounds_Reveal_Distribution
import Definitions.hex_78.hex_ce.Def_StableMatching_Algorithm_GaleShapley_Correctness
import Definitions.hex_a4.hex_df.Def_StableMatching_Algorithm_GaleShapley_Invariants
import Definitions.hex_34.hex_f4.Def_StableMatching_Algorithm_GaleShapley_Iteration
import Definitions.hex_89.hex_35.Def_StableMatching_Algorithm_GaleShapley_MatchingOutput
import Definitions.hex_6b.hex_3a.Def_StableMatching_Algorithm_GaleShapley_StableOutput
import Definitions.hex_a1.hex_98.Def_StableMatching_Algorithm_GaleShapley_State
import Definitions.hex_ad.hex_f3.Def_StableMatching_Algorithm_GaleShapley_Step
import Definitions.hex_9a.hex_54.Def_StableMatching_Algorithm_GaleShapley_Termination
import Definitions.hex_ca.hex_08.Def_StableMatching_Basic_DisjointMarket
import Definitions.hex_99.hex_aa.Def_StableMatching_Basic_Instance
import Definitions.hex_7f.hex_d7.Def_StableMatching_Basic_LabeledRanks
import Definitions.hex_76.hex_d9.Def_StableMatching_Basic_Matching
import Definitions.hex_7c.hex_d2.Def_StableMatching_Basic_Preference
import Definitions.hex_89.hex_10.Def_StableMatching_Basic_Stability
import Definitions.hex_eb.hex_d8.Def_StableMatching_Basic_Submarket
import Definitions.hex_2f.hex_e2.Def_StableMatching_Examples_Basic
import Definitions.hex_c5.hex_39.Def_StableMatching_Lattice_Distributive
import Definitions.hex_2c.hex_2e.Def_StableMatching_Lattice_Finite
import Definitions.hex_53.hex_e1.Def_StableMatching_Lattice_Lattice
import Definitions.hex_47.hex_a7.Def_StableMatching_Lattice_Operations
import Definitions.hex_17.hex_84.Def_StableMatching_Lattice_Order
import Definitions.hex_f4.hex_e6.Def_StableMatching_Lattice_PartnerThreshold
import Definitions.hex_75.hex_2a.Def_StableMatching_Rotation_Birkhoff
import Definitions.hex_fe.hex_69.Def_StableMatching_Rotation_ConstructExpose
import Definitions.hex_45.hex_32.Def_StableMatching_Rotation_DefEquality
import Definitions.hex_80.hex_cd.Def_StableMatching_Rotation_Edge
import Definitions.hex_15.hex_f7.Def_StableMatching_Rotation_Elimination_MatchingElimination
import Definitions.hex_de.hex_22.Def_StableMatching_Rotation_Elimination_PartnerConstruction
import Definitions.hex_f6.hex_fa.Def_StableMatching_Rotation_Equiv
import Definitions.hex_b5.hex_fa.Def_StableMatching_Rotation_Execution
import Definitions.hex_bd.hex_61.Def_StableMatching_Rotation_Exposed
import Definitions.hex_90.hex_2e.Def_StableMatching_Rotation_Order
import Theorems.hex_d7.hex_d5.Thm_StableMatchingBounds_finiteEntropy_le_log_ncard_support
import Theorems.hex_8a.hex_1e.Thm_StableMatchingBounds_log_card_stableMatching_eq_sum_average_conditionalBoundaryEntropy

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

/-- 各公開履歴における境界値のエントロピーは、候補数の自然対数以下である。 -/
private theorem conditionalBoundaryEntropy_le_log_candidateCount {n : ℕ} {smp : SMP n}
    (D : LowerSet (Rotation smp)) (U : RevealPriority smp) (m : smp.Man) :
    conditionalBoundaryEntropy D U m ≤ Real.log (candidateCount D U m : ℝ) := by
  have hFinite : (conditionalBoundaryDistribution D U m).support.Finite := by
    rw [support_conditionalBoundaryDistribution]
    exact Set.finite_of_ncard_pos (candidateCount_pos D U m)
  simpa only [conditionalBoundaryEntropy, support_conditionalBoundaryDistribution, candidateCount]
    using finiteEntropy_le_log_ncard_support (conditionalBoundaryDistribution D U m) hFinite

/-- 男性 `m` の条件付きエントロピーの平均は、候補数の対数の平均以下である。 -/
private theorem average_conditionalBoundaryEntropy_le_average_log_candidateCount
    {n : ℕ} {smp : SMP n} (U : RevealPriority smp) (m : smp.Man) :
    averageOverDownsets (fun D => conditionalBoundaryEntropy D U m) ≤
      averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ)) := by
  unfold averageOverDownsets
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun D _ => conditionalBoundaryEntropy_le_log_candidateCount D U m)
    (Nat.cast_nonneg _)

end StableMatchingBounds

open StableMatching StableMatching.SMP

namespace StableMatchingBounds

end StableMatchingBounds

open StableMatching StableMatching.SMP

open StableMatchingBounds


theorem solution
    {n : ℕ} {smp : SMP n} (U : RevealPriority smp) (hU : Function.Injective U) :
    Real.log (Fintype.card smp.StableMatching : ℝ) ≤
      ∑ m : smp.Man, averageOverDownsets (fun D => Real.log (candidateCount D U m : ℝ)) := by
  rw [log_card_stableMatching_eq_sum_average_conditionalBoundaryEntropy U hU]
  exact Finset.sum_le_sum fun m _ => average_conditionalBoundaryEntropy_le_average_log_candidateCount U m
