-- Prove2me | solution 1 for Auto.aux_memW0_convolutionAlong
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T03:57:27.778025+00:00
-- url     : https://prove2.me/submissions/874b61cd-9b73-4e9e-8e0b-adc4cda779f0

module
public import Definitions.hex_0b.hex_0d.Def_LeanNct_Auto_Preliminaries_KKernels
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Theorems.hex_fc.hex_9e.Thm_Auto_MemW0_aux_mul_prod
public import Theorems.hex_85.hex_74.Thm_Auto_aux_memW0_comp_continuousLinearEquiv
public import Theorems.hex_0f.hex_17.Thm_Auto_aux_memW0_integral_slice_of_addHaar


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
namespace Auto
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [ProperSpace E] [MeasureSpace E]
    [BorelSpace E] [Measure.IsAddHaarMeasure (volume : Measure E)]
    (rho : E → ℝ) (hrho : MemW0 rho) (phi : ℝ → ℝ) (hphi : MemW0 phi)
    (alpha : E) :
    MemW0 (fun x : E => ∫ q : ℝ, rho (x - q • alpha) * phi q) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (E × ℝ)) :=
    Measure.prod.instIsAddHaarMeasure _ _
  let H : E × ℝ → ℝ := fun p => rho p.1 * phi p.2
  have hH : MemW0 H := by
    simpa [H] using hrho.aux_mul_prod hphi
  have hShear : MemW0 (H ∘ aux_convolutionAlongShear alpha) :=
    aux_memW0_comp_continuousLinearEquiv hH (aux_convolutionAlongShear alpha)
  have hIntegral := aux_memW0_integral_slice_of_addHaar hShear
  simpa [H, Function.comp_def, aux_convolutionAlongShear] using hIntegral
end Auto
