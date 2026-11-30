-- Prove2me | solution 1 for Auto.aux_formPosShear_measurePreserving
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:17:50.651867+00:00
-- url     : https://prove2.me/submissions/f0af40d9-efd6-4da9-b458-9a25836fb01a

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_b0.hex_eb.Thm_Auto_aux_continuous_coordinateSum
public import Theorems.hex_c9.hex_29.Thm_Auto_aux_volume_preserving_prod_swap


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (d : ℕ) :
    MeasurePreserving (aux_formPosShear d) volume volume := by
  let A := RealVector (d + 1)
  have hpair (x : A) : MeasurePreserving
      (fun y : ℝ × ℝ => (y.2 + Auto.coordinateSum x,
        y.1 + Auto.coordinateSum x)) volume volume := by
    have hswap : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) volume volume := by
      simpa only [Measure.volume_eq_prod] using
        (aux_volume_preserving_prod_swap (volume : Measure ℝ) (volume : Measure ℝ))
    have htranslate : MeasurePreserving
        (fun r : ℝ => r + Auto.coordinateSum x) volume volume :=
      measurePreserving_add_right (volume : Measure ℝ)
        (Auto.coordinateSum x)
    have hproduct : MeasurePreserving
        (Prod.map (fun r : ℝ => r + Auto.coordinateSum x)
          (fun r : ℝ => r + Auto.coordinateSum x)) volume volume := by
      simpa only [Measure.volume_eq_prod] using htranslate.prod htranslate
    have hcomp := hproduct.comp hswap
    change MeasurePreserving (fun y : ℝ × ℝ =>
      (y.2 + Auto.coordinateSum x,
        y.1 + Auto.coordinateSum x)) volume volume
    convert hcomp using 1
    funext y
    rfl
  refine MeasurePreserving.skew_product
    (μa := (volume : Measure A)) (μb := (volume : Measure A))
    (μc := (volume : Measure (ℝ × ℝ))) (μd := (volume : Measure (ℝ × ℝ)))
    (f := id) (g := fun x y =>
      (y.2 + Auto.coordinateSum x,
        y.1 + Auto.coordinateSum x))
    (MeasurePreserving.id (volume : Measure A)) ?_ ?_
  · exact (((continuous_snd.comp continuous_snd).add
      ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst)).prodMk
      ((continuous_fst.comp continuous_snd).add
        ((aux_continuous_coordinateSum (d + 1)).comp continuous_fst))).measurable
  · filter_upwards [] with x
    exact (hpair x).map_eq
end Auto
