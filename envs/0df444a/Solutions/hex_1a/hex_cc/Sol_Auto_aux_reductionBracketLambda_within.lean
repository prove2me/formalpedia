-- Prove2me | solution 1 for Auto.aux_reductionBracketLambda_within
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:46:07.377263+00:00
-- url     : https://prove2.me/submissions/c4d7dde9-910a-48cb-b048-6bac84d64dd8

module
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Theorems.hex_c4.hex_b9.Thm_Auto_aux_withinSequenceDistance_of_sequenceDistance_le
public import Theorems.hex_f9.hex_0e.Thm_Auto_sequenceDistance_pow_two_smul_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (D : ReductionData) (h : ℕ) :
    WithinSequenceDistance D.a (aux_reductionBracketLambda D h) h := by
  apply Auto.aux_withinSequenceDistance_of_sequenceDistance_le
    D.a_spaced
  change SequenceDistance D.a (fun j => (2 : ℝ) ^ h * D.a j) ≤ (h : WithTop ℕ)
  simpa only [zpow_natCast, Int.natAbs_natCast] using
    (sequenceDistance_pow_two_smul_le D.a_spaced (h : ℤ))
end Auto
