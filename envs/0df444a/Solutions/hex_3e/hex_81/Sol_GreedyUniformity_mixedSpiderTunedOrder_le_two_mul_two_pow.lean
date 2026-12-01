-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderTunedOrder_le_two_mul_two_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:41:11.076147+00:00
-- url     : https://prove2.me/submissions/3a6a9b3b-f266-4669-b484-285beaba7bd8

module
public import Definitions.hex_bc.hex_06.Def_GreedyUniformity_MixedSpiderAsymptotic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Definitions.hex_bb.hex_65.Def_GreedyUniformity_MixedSpiderOrderAsymptotic
public import Theorems.hex_2d.hex_26.Thm_GreedyUniformity_mixedSpider_nat_lt_two_pow


set_option autoImplicit true
@[expose] public section
public section
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    {k : ℕ} (hk : 0 < k) :
    mixedSpiderTunedOrder k ≤ 2 * 2 ^ k := by
  unfold mixedSpiderTunedOrder
  have hlt := mixedSpider_nat_lt_two_pow k
  omega
end GreedyUniformity
