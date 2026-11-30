-- Prove2me | solution 1 for Auto.aux_phiJ_thetaReal_deriv_bound_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:25:40.26131+00:00
-- url     : https://prove2.me/submissions/fd5dc129-54c6-44c3-978b-f7b013ae2011

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_ea.hex_46.Thm_Auto_aux_phiJ_theta_eq_ofReal
public import Theorems.hex_22.hex_c8.Thm_Auto_aux_phiJ_thetaReal_smooth
public import Theorems.hex_b9.hex_9a.Thm_Auto_aux_phiJ_theta_deriv_bound_sharp
public import Theorems.hex_bc.hex_a2.Thm_Auto_aux_gaussianBumpEstimate_iteratedDeriv_ofReal


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    |iteratedDeriv m (aux_phiJ_thetaReal phi0 phi1) xi| ≤
      (2 : ℝ) ^ (5 * m + 1) * C_uniPair := by
  have hsmooth : ContDiff ℝ (m + 1) (aux_phiJ_thetaReal phi0 phi1) :=
    (aux_phiJ_thetaReal_smooth phi0 phi1).of_le
      (show (m + 1 : WithTop ℕ∞) ≤ (↑(⊤ : ℕ∞) : WithTop ℕ∞) by
        exact WithTop.coe_le_coe.mpr le_top)
  have hreal := Auto.aux_gaussianBumpEstimate_iteratedDeriv_ofReal
    m (aux_phiJ_thetaReal phi0 phi1) hsmooth xi
  calc
    |iteratedDeriv m (aux_phiJ_thetaReal phi0 phi1) xi| =
        ‖((iteratedDeriv m (aux_phiJ_thetaReal phi0 phi1) xi : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs]
    _ = ‖iteratedDeriv m (fun y : ℝ => (aux_phiJ_thetaReal phi0 phi1 y : ℂ)) xi‖ := by
          rw [hreal]
    _ = ‖iteratedDeriv m (aux_phiJ_theta phi0 phi1) xi‖ := by
          rw [aux_phiJ_theta_eq_ofReal phi0 phi1 hpair]
    _ ≤ _ := aux_phiJ_theta_deriv_bound_sharp phi0 phi1 hpair m hm xi
end Auto
