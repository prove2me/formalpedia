-- Prove2me | solution 1 for GreedyUniformity.uniformFibres_implies_greedyLawEqUniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T18:57:52.212359+00:00
-- url     : https://prove2.me/submissions/b0eda9c1-5d00-4792-86f5-2cef54fcaca3

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_b3.hex_db.Thm_GreedyUniformity_fibreCount_pos_of_maximal
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_17.hex_63.Thm_GreedyUniformity_maximalIndependentSets_card_pos
public import Theorems.hex_17.hex_04.Thm_GreedyUniformity_sum_fibreCount_eq_vertexOrders_card
public import Theorems.hex_4e.hex_7d.Thm_GreedyUniformity_fibreCount_eq_zero_of_not_maximal

attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V)
    (hU : UniformFibres G) :
    GreedyLawEqUniform G := by
  classical
  intro I
  by_cases hI : IsMaximalIndependent G I
  · have hsum := sum_fibreCount_eq_vertexOrders_card G
    have hconst :
        (∑ J ∈ maximalIndependentSets G, fibreCount G J) =
          (maximalIndependentSets G).card * fibreCount G I := by
      calc
        (∑ J ∈ maximalIndependentSets G, fibreCount G J) =
            ∑ J ∈ maximalIndependentSets G, fibreCount G I := by
              apply Finset.sum_congr rfl
              intro J hJ
              exact hU ((mem_maximalIndependentSets_iff G).1 hJ) hI
        _ = (maximalIndependentSets G).card * fibreCount G I := by
              simp [Nat.mul_comm]
    have hprod :
        (vertexOrders (V := V)).card =
          (maximalIndependentSets G).card * fibreCount G I :=
      hsum.symm.trans hconst
    have hprodQ :
        ((vertexOrders (V := V)).card : ℚ) =
          ((maximalIndependentSets G).card : ℚ) * (fibreCount G I : ℚ) := by
      exact_mod_cast hprod
    have hmQ : ((maximalIndependentSets G).card : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (maximalIndependentSets_card_pos G))
    have hcQ : (fibreCount G I : ℚ) ≠ 0 := by
      exact_mod_cast (Nat.ne_of_gt (fibreCount_pos_of_maximal G hI))
    rw [greedyProb, uniformProb, if_pos hI, hprodQ]
    field_simp [hmQ, hcQ]
  · simp [greedyProb, uniformProb, hI,
      fibreCount_eq_zero_of_not_maximal G hI]
end GreedyUniformity
