-- Prove2me | solution 1 for Auto.aux_integral_product_gaussianRescale
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:37:52.122116+00:00
-- url     : https://prove2.me/submissions/16bc853b-26fd-4cc2-b07f-14ce23da8d33

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_59.hex_a6.Thm_Auto_aux_integral_gaussianRescale

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution (q : Fin 2 → ℝ)
    (hq : ∀ r, 0 < q r) :
    (∫ v : RealPlane,
      gaussianRescale (q 0) v.1 * gaussianRescale (q 1) v.2) = 1 := by
  rw [Measure.volume_eq_prod, integral_prod_mul,
    aux_integral_gaussianRescale (q 0) (hq 0),
    aux_integral_gaussianRescale (q 1) (hq 1)]
  norm_num
end Auto
