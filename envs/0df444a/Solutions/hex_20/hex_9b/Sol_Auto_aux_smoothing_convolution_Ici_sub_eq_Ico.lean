-- Prove2me | solution 1 for Auto.aux_smoothing_convolution_Ici_sub_eq_Ico
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:23:10.904719+00:00
-- url     : https://prove2.me/submissions/d21de1c1-98f7-4c7a-b167-a7ac52f09480

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_14.hex_24.Thm_Auto_aux_smoothing_indicator_Ico_eq_sub_Ici

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (g : ℝ → ℝ) (hg : Integrable g) :
    aux_realConvolution (aux_indicator (Set.Ici 0)) g +
        (-aux_realConvolution (aux_indicator (Set.Ici 1)) g) =
      aux_realConvolution (aux_indicator (Set.Ico 0 1)) g := by
  funext x
  have hshift : Integrable (fun y : ℝ => g (x - y)) := hg.comp_sub_left x
  have h0 : Integrable (fun y : ℝ => aux_indicator (Set.Ici 0) y * g (x - y)) := by
    rw [show (fun y : ℝ => aux_indicator (Set.Ici 0) y * g (x - y)) =
      Set.indicator (Set.Ici (0 : ℝ)) (fun y => g (x - y)) by
        funext y
        simp [aux_indicator, Set.indicator_apply]]
    exact hshift.indicator measurableSet_Ici
  have h1 : Integrable (fun y : ℝ => aux_indicator (Set.Ici 1) y * g (x - y)) := by
    rw [show (fun y : ℝ => aux_indicator (Set.Ici 1) y * g (x - y)) =
      Set.indicator (Set.Ici (1 : ℝ)) (fun y => g (x - y)) by
        funext y
        simp [aux_indicator, Set.indicator_apply]]
    exact hshift.indicator measurableSet_Ici
  unfold aux_realConvolution
  change (∫ y : ℝ, aux_indicator (Set.Ici 0) y * g (x-y)) +
      -(∫ y : ℝ, aux_indicator (Set.Ici 1) y * g (x-y)) =
        ∫ y : ℝ, aux_indicator (Set.Ico 0 1) y * g (x-y)
  rw [← sub_eq_add_neg, ← integral_sub h0 h1]
  apply integral_congr_ae
  filter_upwards [] with y
  rw [aux_smoothing_indicator_Ico_eq_sub_Ici]
  ring
end Auto
