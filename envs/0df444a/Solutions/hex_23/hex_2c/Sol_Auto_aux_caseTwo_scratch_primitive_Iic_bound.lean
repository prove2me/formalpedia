-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_primitive_Iic_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:23:24.708073+00:00
-- url     : https://prove2.me/submissions/42cb4135-43ae-4b4d-9972-dbc88dbb6a8e

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_4c.hex_93.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_nat_eq_real
public import Theorems.hex_0a.hex_ec.Thm_Auto_aux_caseTwo_scratch_scaledBracketBump_neg
public import Theorems.hex_27.hex_af.Thm_Auto_aux_caseTwo_scratch_integral_Ioi_scaledBracketBump_three
public import Theorems.hex_d8.hex_fe.Thm_Auto_aux_integrable_scaledBracketBumpReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution
    {rho : ℝ → ℝ} (A s : ℝ) (hA : 0 ≤ A) (hs : 0 < s)
    (hrho : Integrable rho) (hzero : (∫ x : ℝ, rho x) = 0)
    (hdecay : ∀ x : ℝ, |rho x| ≤ A * scaledBracketBump 3 s x) (p : ℝ) :
    |∫ x : ℝ in Set.Iic p, rho x| ≤
      (A / 2) * s * scaledBracketBump 2 s p := by
  have _hA : 0 ≤ A := hA
  have hBint : Integrable (fun x : ℝ => A * scaledBracketBump 3 s x) := by
    convert (aux_integrable_scaledBracketBumpReal 3 s (by norm_num) hs).const_mul A using 1
    funext x
    norm_num [scratch_scaledBracketBump_nat_eq_real]
  have hmajorIoi (a : ℝ) :
      |∫ x : ℝ in Set.Ioi a, rho x| ≤
        ∫ x : ℝ in Set.Ioi a, A * scaledBracketBump 3 s x := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le (f := rho) (g := fun x : ℝ => A * scaledBracketBump 3 s x)
        hBint.integrableOn (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hdecay x))
  have hmajorIic (a : ℝ) :
      |∫ x : ℝ in Set.Iic a, rho x| ≤
        ∫ x : ℝ in Set.Iic a, A * scaledBracketBump 3 s x := by
    simpa only [Real.norm_eq_abs] using
      (norm_integral_le_of_norm_le (f := rho) (g := fun x : ℝ => A * scaledBracketBump 3 s x)
        hBint.integrableOn (ae_of_all _ fun x => by simpa [Real.norm_eq_abs] using hdecay x))
  by_cases hp : 0 ≤ p
  · have hsplit := intervalIntegral.integral_Iic_add_Ioi
      hrho.integrableOn hrho.integrableOn (b := p)
    rw [hzero] at hsplit
    have hIic : (∫ x : ℝ in Set.Iic p, rho x) = -∫ x : ℝ in Set.Ioi p, rho x := by
      linarith
    rw [hIic, abs_neg]
    calc
      |∫ x : ℝ in Set.Ioi p, rho x| ≤
          ∫ x : ℝ in Set.Ioi p, A * scaledBracketBump 3 s x := hmajorIoi p
      _ = A * (∫ x : ℝ in Set.Ioi p, scaledBracketBump 3 s x) := by
        rw [integral_const_mul]
      _ = A * ((1 / 2 : ℝ) * s * scaledBracketBump 2 s p) := by
        rw [scratch_integral_Ioi_scaledBracketBump_three s p hs hp]
      _ = (A / 2) * s * scaledBracketBump 2 s p := by ring
  · have hp' : 0 ≤ -p := by linarith
    calc
      |∫ x : ℝ in Set.Iic p, rho x| ≤
          ∫ x : ℝ in Set.Iic p, A * scaledBracketBump 3 s x := hmajorIic p
      _ = ∫ x : ℝ in Set.Iic p, A * scaledBracketBump 3 s (-x) := by
        apply integral_congr_ae
        filter_upwards [] with x
        rw [scratch_scaledBracketBump_neg]
      _ = ∫ x : ℝ in Set.Ioi (-p), A * scaledBracketBump 3 s x := by
        simpa only using
          (integral_comp_neg_Iic p (fun x : ℝ => A * scaledBracketBump 3 s x))
      _ = A * (∫ x : ℝ in Set.Ioi (-p), scaledBracketBump 3 s x) := by
        rw [integral_const_mul]
      _ = A * ((1 / 2 : ℝ) * s * scaledBracketBump 2 s (-p)) := by
        rw [scratch_integral_Ioi_scaledBracketBump_three s (-p) hs hp']
      _ = (A / 2) * s * scaledBracketBump 2 s p := by
        rw [scratch_scaledBracketBump_neg]
        ring
end Auto.aux_caseTwo
