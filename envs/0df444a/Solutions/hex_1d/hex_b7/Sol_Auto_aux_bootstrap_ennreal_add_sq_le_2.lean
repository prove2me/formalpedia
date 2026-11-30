-- Prove2me | solution 2 for Auto.aux_bootstrap_ennreal_add_sq_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:32:03.146138+00:00
-- url     : https://prove2.me/submissions/e02b9212-9939-4ec0-ac75-5f13e505f617

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (u v : ℝ≥0∞) :
    (u + v) ^ 2 ≤ 2 * (u ^ 2 + v ^ 2) := by
  by_cases hu : u = ∞
  · simp [hu]
  by_cases hv : v = ∞
  · simp [hv]
  have hu2 : u ^ 2 ≠ ∞ := ENNReal.pow_ne_top hu
  have hv2 : v ^ 2 ≠ ∞ := ENNReal.pow_ne_top hv
  have hsum : u ^ 2 + v ^ 2 ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hu2, hv2⟩
  have hrhs : 2 * (u ^ 2 + v ^ 2) ≠ ∞ := ENNReal.mul_ne_top (by simp) hsum
  rw [← ENNReal.toReal_le_toReal (by simp [hu, hv]) hrhs,
    ENNReal.toReal_pow, ENNReal.toReal_add hu hv,
    ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_add hu2 hv2, ENNReal.toReal_pow,
    ENNReal.toReal_pow]
  nlinarith [sq_nonneg (u.toReal - v.toReal)]
end Auto
