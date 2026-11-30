-- Prove2me | solution 1 for Auto.aux_fixed_telescope
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:39:52.979634+00:00
-- url     : https://prove2.me/submissions/0341ec1c-34dc-45f8-b2c9-55133333f94a

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_3c.hex_e5.Thm_Auto_aux_fin_telescope

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) (j : ℤ)
    (y : RealVector γ.k × RealVector γ.k) :
    (∑ i, sandwichKernel γ (gaussianDifference γ) i j y) =
      aux_gammaBoundaryProduct γ (j - 1) y - aux_gammaBoundaryProduct γ j y := by
  unfold sandwichKernel gaussianDifference aux_gammaBoundaryProduct
  simpa [mul_assoc] using
    (aux_fin_telescope
      (fun m => gammaGaussian γ m (j - 1) (y.1 m, y.2 m))
      (fun m => gammaGaussian γ m j (y.1 m, y.2 m)))
end Auto
