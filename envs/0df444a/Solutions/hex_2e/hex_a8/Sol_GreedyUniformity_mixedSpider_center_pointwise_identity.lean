-- Prove2me | solution 1 for GreedyUniformity.mixedSpider_center_pointwise_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:14:32.460751+00:00
-- url     : https://prove2.me/submissions/1ba17e47-130d-42e1-af8d-011a6d0096e9

module
public import Definitions.hex_f9.hex_d4.Def_GreedyUniformity_MixedSpiderCertificate
public import Definitions.hex_dd.hex_bc.Def_GreedyUniformity_MixedSpiderBiasFormula
public import Theorems.hex_7d.hex_d9.Thm_GreedyUniformity_mixedSpider_tuned_A_add_W_pos

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k j : ℕ} (hj : j ≤ k) :
    1 / (mixedSpiderA k + mixedSpiderW k j) -
        1 / mixedSpiderA k =
      mixedSpiderW k j ^ 2 /
          (mixedSpiderA k ^ 2 *
            (mixedSpiderA k + mixedSpiderW k j)) -
        mixedSpiderW k j / mixedSpiderA k ^ 2 := by
  have hA : mixedSpiderA k ≠ 0 := by
    unfold mixedSpiderA
    positivity
  have hAW : mixedSpiderA k + mixedSpiderW k j ≠ 0 :=
    ne_of_gt (mixedSpider_tuned_A_add_W_pos hj)
  field_simp
  ring
end GreedyUniformity
