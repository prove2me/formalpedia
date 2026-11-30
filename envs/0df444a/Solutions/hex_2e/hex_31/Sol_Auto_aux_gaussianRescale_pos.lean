-- Prove2me | solution 1 for Auto.aux_gaussianRescale_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:36:01.229334+00:00
-- url     : https://prove2.me/submissions/30d00d74-4271-412e-b87e-c3e259113f7b

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_9f.hex_40.Thm_Auto_aux_gaussian_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {t x : ℝ} (ht : 0 < t) :
    0 < gaussianRescale t x := by
  unfold gaussianRescale
  exact mul_pos (inv_pos.mpr ht) (aux_gaussian_pos _)
end Auto
