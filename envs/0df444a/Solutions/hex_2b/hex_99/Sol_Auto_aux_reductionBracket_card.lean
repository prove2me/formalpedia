-- Prove2me | solution 1 for Auto.aux_reductionBracket_card
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:37.986169+00:00
-- url     : https://prove2.me/submissions/fa2e6b57-4051-4bc8-bad9-a761c78e540e

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) :
    (D.triples.product Finset.univ : Finset (ReductionScaleTriple D.a × Fin 8)).card ≤
      C_increaseDataBracketDominationCard := by
  calc
    (D.triples.product Finset.univ : Finset (ReductionScaleTriple D.a × Fin 8)).card =
        D.triples.card * 8 := by simp
    _ ≤ 5 * 8 := Nat.mul_le_mul_right 8 D.triples_card
    _ ≤ C_increaseDataBracketDominationCard := by
      norm_num [C_increaseDataBracketDominationCard]
end Auto
