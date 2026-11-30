-- Prove2me | solution 1 for Auto.aux_fourScale_rpow_neg_one_mul_sqrt_sq_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:59:16.507151+00:00
-- url     : https://prove2.me/submissions/31fcb10a-01c6-4e6c-b3ea-32214f41e340

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution (c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) = c := by
  by_cases hgzero : g = 0
  · rw [hzero hgzero]
    simp
  · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hgzero)
    have hsq : Real.sqrt g * Real.sqrt g = g := by
      calc
        Real.sqrt g * Real.sqrt g = Real.sqrt g ^ 2 := by ring
        _ = g := Real.sq_sqrt hg
    have hscalar : g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g = 1 := by
      calc
        g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g =
            g ^ (-1 : ℝ) * (Real.sqrt g * Real.sqrt g) := by ring
        _ = g⁻¹ * g := by rw [Real.rpow_neg_one, hsq]
        _ = 1 := inv_mul_cancel₀ (ne_of_gt hgpos)
    have hscalarC : ((g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g : ℝ) : ℂ) = 1 := by
      exact_mod_cast hscalar
    calc
      (c * ((g ^ (-1 : ℝ) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) * (Real.sqrt g : ℂ) =
          c * ((g ^ (-1 : ℝ) * Real.sqrt g * Real.sqrt g : ℝ) : ℂ) := by
        push_cast
        ring
      _ = c := by rw [hscalarC, mul_one]
end Auto
