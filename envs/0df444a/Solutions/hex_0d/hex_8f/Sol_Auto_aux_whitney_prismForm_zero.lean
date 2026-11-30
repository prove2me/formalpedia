-- Prove2me | solution 1 for Auto.aux_whitney_prismForm_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:19:54.540136+00:00
-- url     : https://prove2.me/submissions/594e3e4f-5ec0-43e0-b3e0-3bddb7a56857

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 1 ≤ n)
    (F : NormalizedFunctionTuple n) :
    prismForm n 1 (by omega) hn (fun _ => 0) (fun q => F.1 q) = 0 := by
  simp [prismForm, mToK, prismBrascampLiebForm]
end Auto
