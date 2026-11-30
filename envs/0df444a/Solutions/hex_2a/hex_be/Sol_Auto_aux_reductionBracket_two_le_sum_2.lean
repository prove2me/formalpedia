-- Prove2me | solution 2 for Auto.aux_reductionBracket_two_le_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:47:00.160161+00:00
-- url     : https://prove2.me/submissions/2e46ae9b-9041-4af2-9370-f3724d99fce1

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
theorem _root_.solution (f : Fin 8 → ℝ)
    (h2 : 0 ≤ f 2) (h3 : 0 ≤ f 3) (h4 : 0 ≤ f 4) (h5 : 0 ≤ f 5)
    (h6 : 0 ≤ f 6) (h7 : 0 ≤ f 7) :
    f 0 + f 1 ≤ ∑ slot : Fin 8, f slot := by
  simp [Fin.sum_univ_succ]
  nlinarith
end Auto
