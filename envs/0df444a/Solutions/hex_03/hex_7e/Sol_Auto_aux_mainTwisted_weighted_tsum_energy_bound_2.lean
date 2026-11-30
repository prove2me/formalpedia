-- Prove2me | solution 2 for Auto.aux_mainTwisted_weighted_tsum_energy_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:55:34.398944+00:00
-- url     : https://prove2.me/submissions/71811e4c-1ed7-4df2-9ee5-54ff154ce8b5

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_3c.hex_9d.Thm_Auto_aux_mainTwisted_weighted_tsum_sq_of_sq_le

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
open Filter Finset Topology
open Filter Finset MeasureTheory
open scoped BigOperators ENNReal NNReal Real
namespace Auto
theorem _root_.solution {J : ℕ}
    (a : ℕ → Fin J → ℝ≥0∞) (v B : ℕ → ℝ≥0∞) (P U V : ℝ≥0∞)
    (hv0 : ∀ q, v q ≠ 0) (hvt : ∀ q, v q ≠ ∞)
    (henergy : ∀ q, ∑ j, (a q j) ^ 2 ≤ B q * P)
    (hU : (∑' q, (v q)⁻¹) ≤ U)
    (hV : (∑' q, v q * B q) ≤ V) :
    ∑ j, (∑' q, a q j) ^ 2 ≤ U * (V * P) := by
  let u : ℕ → ℝ≥0∞ := fun q ↦ (v q)⁻¹
  let e : ℕ → Fin J → ℝ≥0∞ := fun q j ↦ v q * (a q j) ^ 2
  have hpoint (q : ℕ) (j : Fin J) : (a q j) ^ 2 ≤ u q * e q j := by
    dsimp [u, e]
    rw [← mul_assoc, ENNReal.inv_mul_cancel (hv0 q) (hvt q), one_mul]
  have hmain := aux_mainTwisted_weighted_tsum_sq_of_sq_le a u e hpoint
  have hinner (q : ℕ) : ∑ j, e q j = v q * ∑ j, (a q j) ^ 2 := by
    dsimp [e]
    rw [← Finset.mul_sum]
  calc
    ∑ j, (∑' q, a q j) ^ 2 ≤ (∑' q, u q) * ∑' q, ∑ j, e q j := hmain
    _ = (∑' q, (v q)⁻¹) * ∑' q, v q * ∑ j, (a q j) ^ 2 := by
      dsimp [u]
      congr 1
      apply tsum_congr
      intro q
      exact hinner q
    _ ≤ (∑' q, (v q)⁻¹) * ∑' q, (v q * B q) * P := by
      have hterm (q : ℕ) : v q * ∑ j, (a q j) ^ 2 ≤ (v q * B q) * P := by
        calc
          v q * ∑ j, (a q j) ^ 2 ≤ v q * (B q * P) :=
            mul_le_mul_right (henergy q) (v q)
          _ = (v q * B q) * P := by ring
      apply mul_le_mul_right
      apply ENNReal.tsum_le_tsum
      exact hterm
    _ = (∑' q, (v q)⁻¹) * ((∑' q, v q * B q) * P) := by
      rw [ENNReal.tsum_mul_right]
    _ ≤ U * (V * P) := by gcongr
end Auto
