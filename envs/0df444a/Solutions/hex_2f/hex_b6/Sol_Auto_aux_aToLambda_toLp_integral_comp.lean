-- Prove2me | solution 1 for Auto.aux_aToLambda.toLp_integral_comp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T17:26:59.784802+00:00
-- url     : https://prove2.me/submissions/fbf44028-0cfc-4333-addc-f495de9980ab

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
open Auto.aux_aToLambda
variable {n : ℕ}
namespace Auto.aux_aToLambda
theorem _root_.solution {d : ℕ}
    (g : EuclideanSpace ℝ (Fin (d + 1)) → ℝ)
    (hg : Integrable g) :
    (∫ x : RealVector (d + 1), g (WithLp.toLp 2 x)) = ∫ z, g z := by
  let h := PiLp.volume_preserving_toLp (Fin (d + 1))
  have hmeas : AEStronglyMeasurable g (Measure.map (WithLp.toLp 2) volume) := by
    rw [h.map_eq]
    exact hg.aestronglyMeasurable
  calc
    (∫ x : RealVector (d + 1), g (WithLp.toLp 2 x)) =
        ∫ z, g z ∂Measure.map (WithLp.toLp 2) volume :=
      (MeasureTheory.integral_map h.measurable.aemeasurable hmeas).symm
    _ = ∫ z, g z := by rw [h.map_eq]
end Auto.aux_aToLambda
