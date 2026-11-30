-- Prove2me | solution 1 for Auto.aux_integral_abs_gammaBoundaryProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:42:47.934346+00:00
-- url     : https://prove2.me/submissions/390798a1-e4ac-4f89-907e-773e0b97c76b

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_85.hex_2d.Thm_Auto_aux_integral_abs_gammaGaussian

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) (j : ℤ) :
    (∫ y, |aux_gammaBoundaryProduct γ j y|) = 1 := by
  let e := MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin γ.k)
  have he := MeasureTheory.volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin γ.k)
  have hchange : (∫ x : Fin γ.k → RealPlane,
      |aux_gammaBoundaryProduct γ j (e x)|) =
      ∫ y, |aux_gammaBoundaryProduct γ j y| :=
    he.integral_comp e.measurableEmbedding (fun y => |aux_gammaBoundaryProduct γ j y|)
  calc
    (∫ y, |aux_gammaBoundaryProduct γ j y|) =
        ∫ x : Fin γ.k → RealPlane, |aux_gammaBoundaryProduct γ j (e x)| := hchange.symm
    _ = ∫ x : Fin γ.k → RealPlane,
        ∏ i, |gammaGaussian γ i j (x i)| := by
      apply integral_congr_ae
      filter_upwards [] with x
      change |∏ i, gammaGaussian γ i j (x i)| =
        ∏ i, |gammaGaussian γ i j (x i)|
      rw [Finset.abs_prod]
    _ = ∏ i, ∫ x : RealPlane, |gammaGaussian γ i j x| := by
      simpa only using
        (MeasureTheory.integral_fintype_prod_volume_eq_prod
          (fun i => fun x : RealPlane => |gammaGaussian γ i j x|))
    _ = 1 := by simp [aux_integral_abs_gammaGaussian]
end Auto
