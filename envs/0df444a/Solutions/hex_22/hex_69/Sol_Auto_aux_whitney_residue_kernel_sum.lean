-- Prove2me | solution 1 for Auto.aux_whitney_residue_kernel_sum
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:21:37.369346+00:00
-- url     : https://prove2.me/submissions/32d88ca3-cc6b-42d1-87d5-3851c4ba14f6

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_34.hex_05.Thm_Auto_aux_whitney_residue_sum

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (M : KernelSequence 1) (J : ℕ) :
    (fun y => ∑ j ∈ Finset.range J, M (j : ℤ) y) =
      fun y => ∑ s : Fin 11, ∑ q ∈ Finset.range ((J + 10 - s.1) / 11),
        M (11 * (q : ℤ) + (s.1 : ℤ)) y := by
  funext y
  have hsum := aux_whitney_residue_sum (fun j : ℕ => M (j : ℤ) y) J
  rw [hsum]
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.sum_congr rfl
  intro q hq
  push_cast
  ring
end Auto
