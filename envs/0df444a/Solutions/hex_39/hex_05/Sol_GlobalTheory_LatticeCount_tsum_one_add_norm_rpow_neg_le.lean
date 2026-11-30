-- Prove2me | solution 1 for GlobalTheory.LatticeCount.tsum_one_add_norm_rpow_neg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:39:52.968579+00:00
-- url     : https://prove2.me/submissions/40ada1ed-79a3-4931-accc-d84830d3f617

import Mathlib
import Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
import Theorems.hex_fe.hex_6a.Thm_GlobalTheory_LatticeCount_sum_le_mul_rpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
open MeasureTheory Metric Module
open scoped ENNReal
namespace GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
private lemma rpow_neg_mul_one_add_le_two_mul {D : ℝ} (hD : 1 ≤ D) {r : ℝ} (hr : 0 < r) :
    r ^ (-D) * (1 + r) ≤ 2 * (r ^ (-D) + 1) := by
  have h0 : 0 ≤ r ^ (-D) := by positivity
  rcases le_total r 1 with h | h
  · have : r ^ (-D) * r ≤ r ^ (-D) := mul_le_of_le_one_right h0 h
    nlinarith
  · have h1 : r ^ (-D) * r ≤ 1 := by
      rw [← Real.rpow_add_one hr.ne']
      exact Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
    have h2 : r ^ (-D) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h (by linarith)
    nlinarith
end GlobalTheory.LatticeCount
end

set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
open GlobalTheory GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
namespace GlobalTheory.LatticeCount
theorem _root_.solution (hD : 1 ≤ finrank ℝ V) {M : ℝ}
    (hM : (finrank ℝ V : ℝ) < M) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Λ : AddSubgroup V) (r : ℝ), 0 < r → (∀ x ∈ Λ, x ≠ 0 → r ≤ ‖x‖) →
      Summable (fun x : ((Λ : Set V) \ {0} : Set V) => (1 + ‖(x : V)‖) ^ (-M)) ∧
      ∑' x : ((Λ : Set V) \ {0} : Set V), (1 + ‖(x : V)‖) ^ (-M) ≤
        C * (r ^ (-(finrank ℝ V : ℝ)) + 1) * (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by
  let _ : MeasurableSpace V := borel V
  have _ : BorelSpace V := ⟨rfl⟩
  have _ : Nontrivial V := Module.nontrivial_of_finrank_pos (R := ℝ) (by omega)
  have hD1 : (1 : ℝ) ≤ (finrank ℝ V : ℝ) := by exact_mod_cast hD
  set s : ℝ := min M ((finrank ℝ V : ℝ) + 1) with hsdef
  have hsD : (finrank ℝ V : ℝ) < s := lt_min hM (by linarith)
  have hsM : s ≤ M := min_le_left _ _
  have hsD1 : s ≤ (finrank ℝ V : ℝ) + 1 := min_le_right _ _
  set K : ℝ := 2 ^ s * (∫⁻ y, ENNReal.ofReal ((1 + ‖y‖) ^ (-s)) ∂(Measure.addHaar : Measure V)).toReal *
    2 ^ finrank ℝ V / ((Measure.addHaar : Measure V) (ball 0 1)).toReal with hK
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  refine ⟨2 * K + 1, by positivity, fun Λ r hr hmin => ?_⟩
  have hfs : ∀ u : Finset ((Λ : Set V) \ {0} : Set V),
      ∑ x ∈ u, (1 + ‖(x : V)‖) ^ (-s) ≤ K * r ^ (-(finrank ℝ V : ℝ)) :=
    fun u => sum_le_mul_rpow (Measure.addHaar : Measure V) hsD Λ hr hmin u
  have hf0 : ∀ x : ((Λ : Set V) \ {0} : Set V), 0 ≤ (1 + ‖(x : V)‖) ^ (-s) :=
    fun x => by positivity
  have hsum : Summable (fun x : ((Λ : Set V) \ {0} : Set V) => (1 + ‖(x : V)‖) ^ (-s)) :=
    summable_of_sum_le hf0 hfs
  have hle : ∀ x : ((Λ : Set V) \ {0} : Set V),
      (1 + ‖(x : V)‖) ^ (-M) ≤ (1 + ‖(x : V)‖) ^ (-s) * (1 + r) ^ (s - M) := by
    intro x
    have hx : r ≤ ‖(x : V)‖ := hmin _ (SetLike.mem_coe.mp x.2.1) (by simpa using x.2.2)
    have hpos : 0 < 1 + ‖(x : V)‖ := by positivity
    calc (1 + ‖(x : V)‖) ^ (-M) = (1 + ‖(x : V)‖) ^ (-s) * (1 + ‖(x : V)‖) ^ (s - M) := by
          rw [← Real.rpow_add hpos]; congr 1; ring
      _ ≤ (1 + ‖(x : V)‖) ^ (-s) * (1 + r) ^ (s - M) := by
          apply mul_le_mul_of_nonneg_left _ (hf0 x)
          exact Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
  have hsumM : Summable (fun x : ((Λ : Set V) \ {0} : Set V) => (1 + ‖(x : V)‖) ^ (-M)) :=
    Summable.of_nonneg_of_le (fun x => by positivity) hle (hsum.mul_right _)
  refine ⟨hsumM, ?_⟩
  have hpow := rpow_neg_mul_one_add_le_two_mul hD1 hr
  have hsplit : (1 + r) ^ (s - M) = (1 + r) ^ (s - finrank ℝ V) * (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by
    rw [← Real.rpow_add (by linarith)]; congr 1; ring
  have hsD' : (1 + r) ^ (s - finrank ℝ V) ≤ 1 + r := by
    calc (1 + r) ^ (s - finrank ℝ V) ≤ (1 + r) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
      _ = 1 + r := Real.rpow_one _
  have hA : 0 ≤ r ^ (-(finrank ℝ V : ℝ)) := by positivity
  have hB : 0 ≤ (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by positivity
  calc ∑' x : ((Λ : Set V) \ {0} : Set V), (1 + ‖(x : V)‖) ^ (-M)
      ≤ ∑' x : ((Λ : Set V) \ {0} : Set V), (1 + ‖(x : V)‖) ^ (-s) * (1 + r) ^ (s - M) :=
        Summable.tsum_le_tsum hle hsumM (hsum.mul_right _)
    _ = (∑' x : ((Λ : Set V) \ {0} : Set V), (1 + ‖(x : V)‖) ^ (-s)) * (1 + r) ^ (s - M) :=
        tsum_mul_right
    _ ≤ (K * r ^ (-(finrank ℝ V : ℝ))) * (1 + r) ^ (s - M) :=
        mul_le_mul_of_nonneg_right (hsum.tsum_le_of_sum_le hfs) (by positivity)
    _ = K * (r ^ (-(finrank ℝ V : ℝ)) * (1 + r) ^ (s - finrank ℝ V)) *
          (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by rw [hsplit]; ring
    _ ≤ K * (r ^ (-(finrank ℝ V : ℝ)) * (1 + r)) * (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by
        gcongr
    _ ≤ K * (2 * (r ^ (-(finrank ℝ V : ℝ)) + 1)) * (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by
        gcongr
    _ ≤ (2 * K + 1) * (r ^ (-(finrank ℝ V : ℝ)) + 1) * (1 + r) ^ ((finrank ℝ V : ℝ) - M) := by
        nlinarith [mul_nonneg (add_nonneg hA zero_le_one) hB]
end GlobalTheory.LatticeCount
