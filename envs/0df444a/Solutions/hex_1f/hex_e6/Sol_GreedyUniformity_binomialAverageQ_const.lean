-- Prove2me | solution 1 for GreedyUniformity.binomialAverageQ_const
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:08:43.880417+00:00
-- url     : https://prove2.me/submissions/17403169-1ad8-46dc-8eae-d4504642cf9b

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution (k : ℕ) (c : ℚ) :
    binomialAverageQ k (fun _ => c) = c := by
  have hsum :
      (∑ j ∈ Finset.range (k + 1), (k.choose j : ℚ)) =
        (2 ^ k : ℚ) := by
    exact_mod_cast Nat.sum_range_choose k
  unfold binomialAverageQ
  rw [← Finset.sum_mul, hsum]
  have hN : (2 ^ k : ℚ) ≠ 0 := by positivity
  field_simp
end GreedyUniformity
