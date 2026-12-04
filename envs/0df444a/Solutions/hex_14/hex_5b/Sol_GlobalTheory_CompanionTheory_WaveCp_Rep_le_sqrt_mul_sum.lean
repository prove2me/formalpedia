-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveCp.Rep.le_sqrt_mul_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T22:37:03.155798+00:00
-- url     : https://prove2.me/submissions/56d336db-73a3-4b7e-b7cb-d01134ab991c

import Mathlib
import Definitions.hex_bc.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerToL
import Definitions.hex_15.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableAtOfSmooth
import Definitions.hex_05.hex_20.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WaveKernelUniqueness
import Definitions.hex_a3.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LTLTInv
import Definitions.hex_1f.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRepUnique
import Definitions.hex_b2.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemLpTwoOfCpt
import Definitions.hex_86.hex_fd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeSqrtMulSum
import Theorems.hex_45.hex_6d.Thm_GlobalTheory_LeviIso_IsFrame_sum_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveCp GlobalTheory.CompanionTheory.WaveCp.Rep
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.WaveCp
open PositivityTheory.RgTw (Mat G)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveCp.Rep
theorem _root_.solution {ι : Type} {S : Finset ι} {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i) {t C : ℝ} (ht : 0 ≤ t)
    (h : t ^ 2 ≤ C * ∑ i ∈ S, a i ^ 2) : t ≤ Real.sqrt (max C 0) * ∑ i ∈ S, a i := by
  have h0 : 0 ≤ ∑ i ∈ S, a i := Finset.sum_nonneg fun i _ => ha i
  have h1 : ∑ i ∈ S, a i ^ 2 ≤ (∑ i ∈ S, a i) ^ 2 := by
    rw [sq (∑ i ∈ S, a i), Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => ha j) hi) (ha i)
  have h2 : t ^ 2 ≤ max C 0 * (∑ i ∈ S, a i) ^ 2 := by
    have h3 : 0 ≤ ∑ i ∈ S, a i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
    calc t ^ 2 ≤ C * ∑ i ∈ S, a i ^ 2 := h
      _ ≤ max C 0 * ∑ i ∈ S, a i ^ 2 := mul_le_mul_of_nonneg_right (le_max_left _ _) h3
      _ ≤ max C 0 * (∑ i ∈ S, a i) ^ 2 := mul_le_mul_of_nonneg_left h1 (le_max_right _ _)
  have h4 : (Real.sqrt (max C 0) * ∑ i ∈ S, a i) ^ 2 = max C 0 * (∑ i ∈ S, a i) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (le_max_right _ _)]
  exact abs_le_of_sq_le_sq' (h4 ▸ h2) (mul_nonneg (Real.sqrt_nonneg _) h0) |>.2
end GlobalTheory.CompanionTheory.WaveCp.Rep
