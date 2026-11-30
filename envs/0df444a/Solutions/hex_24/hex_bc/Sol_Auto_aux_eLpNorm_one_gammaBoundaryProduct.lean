-- Prove2me | solution 1 for Auto.aux_eLpNorm_one_gammaBoundaryProduct
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:44:23.277662+00:00
-- url     : https://prove2.me/submissions/0be5b896-8c9f-4f20-ac71-b1e530b5c121

module
public import Definitions.hex_ad.hex_26.Def_LeanNct_Auto_WienerSpace
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Definitions.hex_86.hex_00.Def_LeanNct_Auto_Preliminaries_MultiplicativelySpacedMonotoneSequences
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Theorems.hex_31.hex_26.Thm_Auto_aux_integral_abs_gammaBoundaryProduct
public import Theorems.hex_35.hex_95.Thm_Auto_aux_gammaBoundaryProduct_memW0
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n) (j : ℤ) :
    eLpNorm (aux_gammaBoundaryProduct γ j) 1 volume = 1 := by
  let : Measure.IsAddHaarMeasure (volume : Measure (RealVector γ.k)) :=
    isAddHaarMeasure_volume_pi (Fin γ.k)
  let : Measure.IsAddHaarMeasure
      (volume : Measure (RealVector γ.k × RealVector γ.k)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  have hI : Integrable (aux_gammaBoundaryProduct γ j) :=
    Auto.aux_memW0_integrable_of_addHaar
      (aux_gammaBoundaryProduct_memW0 γ j)
  rw [eLpNorm_one_eq_lintegral_enorm,
    ← ofReal_integral_norm_eq_lintegral_enorm hI]
  simpa [Real.norm_eq_abs] using congrArg ENNReal.ofReal
    (aux_integral_abs_gammaBoundaryProduct γ j)
end Auto
