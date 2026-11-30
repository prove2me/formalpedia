-- Prove2me | solution 1 for Auto.constantInductPositiveTermsTheorem
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:34:22.79802+00:00
-- url     : https://prove2.me/submissions/d347c7be-4531-408c-b062-d653ed43440a

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Definitions.hex_0e.hex_bb.Def_LeanNct_Auto_MainArgument_MainInduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open Filter Topology
open scoped BigOperators ENNReal Real
noncomputable section
namespace Auto
theorem _root_.solution :
    C_inductPositiveTermsTheorem < (2 : ℝ) ^ (359 : ℕ) := by
  unfold C_inductPositiveTermsTheorem
  have hproduct :
      C_gaussianDominationCombined * C_inductPositiveTermsImplyIncreaseData =
        ((18 : ℝ) * (2 : ℝ) ^ (158 : ℕ)) ^ (2 : ℕ) := by
    unfold C_inductPositiveTermsImplyIncreaseData
      C_gaussianDominationCombinedCard C_gaussianDominationCombinedDistance
      C_gaussianDominationCombined
    norm_num
  rw [hproduct, Real.sqrt_sq_eq_abs, abs_of_nonneg (by positivity)]
  have hsqrt : Real.sqrt 2 < (2 : ℝ) ^ (175 : ℕ) := by
    calc
      Real.sqrt 2 < 2 := by
        rw [Real.sqrt_lt' (by norm_num : (0 : ℝ) < 2)]
        norm_num
      _ ≤ (2 : ℝ) ^ (175 : ℕ) := by norm_num
  have hsum :
      (2 : ℝ) ^ (17 : ℕ) * ((18 : ℝ) * (2 : ℝ) ^ (158 : ℕ)) + Real.sqrt 2 <
        (19 : ℝ) * (2 : ℝ) ^ (175 : ℕ) := by
    calc
      (2 : ℝ) ^ (17 : ℕ) * ((18 : ℝ) * (2 : ℝ) ^ (158 : ℕ)) + Real.sqrt 2 =
          (18 : ℝ) * (2 : ℝ) ^ (175 : ℕ) + Real.sqrt 2 := by norm_num
      _ < (18 : ℝ) * (2 : ℝ) ^ (175 : ℕ) + (2 : ℝ) ^ (175 : ℕ) := by gcongr
      _ = (19 : ℝ) * (2 : ℝ) ^ (175 : ℕ) := by ring
  calc
    ((2 : ℝ) ^ (17 : ℕ) * ((18 : ℝ) * (2 : ℝ) ^ (158 : ℕ)) + Real.sqrt 2) ^ (2 : ℕ) <
        ((19 : ℝ) * (2 : ℝ) ^ (175 : ℕ)) ^ (2 : ℕ) :=
      (sq_lt_sq₀ (by positivity) (by positivity)).mpr hsum
    _ = (19 : ℝ) ^ (2 : ℕ) * (2 : ℝ) ^ (175 * 2 : ℕ) := by
      rw [mul_pow, ← pow_mul]
    _ = (361 : ℝ) * (2 : ℝ) ^ (350 : ℕ) := by norm_num
    _ < (2 : ℝ) ^ (9 : ℕ) * (2 : ℝ) ^ (350 : ℕ) := by
      gcongr
      norm_num
    _ = (2 : ℝ) ^ (359 : ℕ) := by
      rw [← pow_add]
end Auto
