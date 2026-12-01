-- Prove2me | solution 1 for GreedyUniformity.mixedSpiderCenterFormula_eq_powerset_average
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:12:18.190149+00:00
-- url     : https://prove2.me/submissions/ebf84600-2af8-456b-926d-b42d2a0e1a2f

module
public import Definitions.hex_dd.hex_bd.Def_GreedyUniformity_MixedSpiderMIS
public import Mathlib.Data.Nat.Choose.Sum
public import Definitions.hex_7b.hex_97.Def_GreedyUniformity_MixedSpiderFormula
public import Theorems.hex_27.hex_14.Thm_GreedyUniformity_mixedSpider_sum_powerset_by_card

set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
namespace GreedyUniformity
theorem _root_.solution
    (k l : ℕ) :
    mixedSpiderCenterFormula k l =
      (1 / (mixedSpiderN k : ℚ)) *
        ∑ S ∈ (Finset.univ : Finset (Fin k)).powerset,
          1 / (mixedSpiderDenom l S.card : ℚ) := by
  rw [mixedSpiderCenterFormula]
  congr 1
  rw [mixedSpider_sum_powerset_by_card k
    (fun j => 1 / (mixedSpiderDenom l j : ℚ))]
  apply Finset.sum_congr rfl
  intro j hj
  ring
end GreedyUniformity
