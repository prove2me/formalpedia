-- Prove2me | solution 1 for GreedyUniformity.greedyProb_mixedSpiderNoncenter
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T19:19:11.409537+00:00
-- url     : https://prove2.me/submissions/10b47cd8-88aa-4d96-890c-4cb6b94c83b8

module
public import Definitions.hex_80.hex_2e.Def_GreedyUniformity_MixedSpiderFibreCount
public import Definitions.hex_33.hex_b1.Def_GreedyUniformity_MixedSpiderProbability
public import Theorems.hex_4b.hex_26.Thm_GreedyUniformity_mixedSpiderOrientationOrders_ratio
public import Theorems.hex_65.hex_9a.Thm_GreedyUniformity_mixedSpiderExceptionalOrders_ratio
public import Theorems.hex_fc.hex_b2.Thm_GreedyUniformity_fibreCount_mixedSpiderNoncenter
public import Theorems.hex_77.hex_0c.Thm_GreedyUniformity_mixedSpiderExceptionalOrders_subset_orientationOrders
public import Theorems.hex_8a.hex_7b.Thm_GreedyUniformity_mixedSpiderNoncenterFormula_eq


set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators
open GreedyUniformity
variable {k l : ℕ}
namespace GreedyUniformity
theorem _root_.solution
    (hl : 0 < l) (S : Finset (Fin k)) :
    greedyProb (mixedSpider k l)
        (mixedSpiderNoncenterSet (l := l) S) =
      mixedSpiderNoncenterFormula k l S.card := by
  have hsub :=
    mixedSpiderExceptionalOrders_subset_orientationOrders
      (k := k) (l := l) S
  have hle :
      (mixedSpiderExceptionalOrders (l := l) S).card ≤
        (mixedSpiderOrientationOrders (l := l) S).card :=
    Finset.card_le_card hsub
  unfold greedyProb
  rw [fibreCount_mixedSpiderNoncenter hl S]
  rw [Nat.cast_sub hle]
  rw [sub_div]
  rw [mixedSpiderOrientationOrders_ratio S,
    mixedSpiderExceptionalOrders_ratio S,
    mixedSpiderNoncenterFormula_eq]
  have hN : (2 ^ k : ℚ) ≠ 0 := by positivity
  have hm : (l + 2 * S.card + 1 : ℚ) ≠ 0 := by positivity
  field_simp [hN, hm]
  ring
end GreedyUniformity
