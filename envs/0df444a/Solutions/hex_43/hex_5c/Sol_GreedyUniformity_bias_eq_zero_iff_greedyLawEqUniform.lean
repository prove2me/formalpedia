-- Prove2me | solution 1 for GreedyUniformity.bias_eq_zero_iff_greedyLawEqUniform
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:01:02.25881+00:00
-- url     : https://prove2.me/submissions/42d997b4-dc42-4dcc-bec4-b6635877d294

module
public import Definitions.hex_9d.hex_7a.Def_GreedyUniformity_Basic
public import Definitions.hex_44.hex_2d.Def_GreedyUniformity_Bridge
public import Theorems.hex_6a.hex_18.Thm_GreedyUniformity_mem_maximalIndependentSets_iff
public import Theorems.hex_93.hex_96.Thm_GreedyUniformity_greedyLawEqUniform_iff_on_maximal
attribute [local simp] GreedyUniformity.mem_maximalIndependentSets_iff

set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
namespace GreedyUniformity
theorem _root_.solution (G : SimpleGraph V) :
    bias G = 0 ↔ GreedyLawEqUniform G := by
  rw [greedyLawEqUniform_iff_on_maximal]
  constructor
  · intro hb I hI
    have hhalf : (1 / 2 : ℚ) ≠ 0 := by norm_num
    have hsum :
        (∑ J ∈ maximalIndependentSets G,
          |greedyProb G J -
            1 / ((maximalIndependentSets G).card : ℚ)|) = 0 := by
      unfold bias at hb
      exact (mul_eq_zero.mp hb).resolve_left hhalf
    have hall :=
      (Finset.sum_eq_zero_iff_of_nonneg
        (fun J hJ => abs_nonneg
          (greedyProb G J -
            1 / ((maximalIndependentSets G).card : ℚ)))).1 hsum
    have hterm :=
      hall I ((mem_maximalIndependentSets_iff G).2 hI)
    exact sub_eq_zero.mp (abs_eq_zero.mp hterm)
  · intro h
    unfold bias
    have hz :
        ∀ I ∈ maximalIndependentSets G,
          |greedyProb G I -
            1 / ((maximalIndependentSets G).card : ℚ)| = 0 := by
      intro I hI
      rw [abs_eq_zero, sub_eq_zero]
      exact h I ((mem_maximalIndependentSets_iff G).1 hI)
    have hsum :
        (∑ I ∈ maximalIndependentSets G,
          |greedyProb G I -
            1 / ((maximalIndependentSets G).card : ℚ)|) = 0 := by
      apply Finset.sum_eq_zero
      intro I hI
      exact hz I hI
    rw [hsum, mul_zero]
end GreedyUniformity
