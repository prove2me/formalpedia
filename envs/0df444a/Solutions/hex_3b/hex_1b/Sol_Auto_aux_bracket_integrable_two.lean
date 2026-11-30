-- Prove2me | solution 1 for Auto.aux_bracket_integrable_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:08:14.352624+00:00
-- url     : https://prove2.me/submissions/c90ea0f0-0517-4300-bd79-eb5945e19edb

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_fd.hex_da.Thm_Auto_aux_twoBump_baseIntegrable


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution : Integrable (fun x : ℝ => bracketBump x ^ 2) := by
  convert aux_twoBump_baseIntegrable 2 (by norm_num) using 1
  funext x
  rw [bracketBump, inv_pow]
  rw [Real.rpow_neg (by positivity)]
  congr 1
  exact (Real.rpow_natCast (1 + |x|) 2).symm
end Auto
