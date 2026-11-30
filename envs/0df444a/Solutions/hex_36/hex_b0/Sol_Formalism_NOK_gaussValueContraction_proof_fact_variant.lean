-- Prove2me | solution 1 for Formalism.NOK.gaussValueContraction_proof_fact_variant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T19:30:34.957661+00:00
-- url     : https://prove2.me/submissions/7b7d6519-5f92-4c8a-a837-85067cbf569e

import Definitions.hex_15.hex_08.Def_Formalism_GaussValuationBounds_Statement
import Definitions.hex_1d.hex_35.Def_Formalism_WindowSums_PowerSeriesRelationList
import Definitions.hex_6b.hex_8e.Def_Formalism_WachModuleLifts_WachModuleProofs_LemmaHLift
import Definitions.hex_5a.hex_d5.Def_Formalism_GaussValuationBounds_GaussValueContraction_GaussValueContractionProofFactVariant
import Theorems.hex_1d.hex_4b.Thm_Formalism_CL_legendreBound
import Theorems.hex_b3.hex_f2.Thm_Formalism_WindowSums_arc_C2Lower


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.NOK
namespace Formalism.NOK
theorem _root_.solution : Rel2 := by
  intro O _ ℓ hℓ h3 ε u' w b r
  have hLeg := Formalism.CL.legendreBound ℓ r
  have h3R : (3 : ℝ) ≤ ℓ := by exact_mod_cast h3
  have hd : (0 : ℝ) < (ℓ : ℝ) - 1 := by linarith
  have hL : (0 : ℝ) < ℓ := by linarith
  set v := r + padicValNat ℓ r.factorial with hv
  set σ := ⌊(b : ℝ) / ((ℓ : ℝ) - 1) ^ 2⌋₊ + 1 with hσ
  have hσb : (b : ℝ) / ((ℓ : ℝ) - 1) ^ 2 < σ := by
    rw [hσ]; push_cast; exact Nat.lt_floor_add_one _
  have hvR : (v : ℝ) * ((ℓ : ℝ) - 1) ≤ r * ℓ := by
    rw [hv]; push_cast; rwa [le_div_iff₀ hd] at hLeg
  have hσR : (b : ℝ) < σ * ((ℓ : ℝ) - 1) ^ 2 := by rwa [div_lt_iff₀ (by positivity)] at hσb
  have hx : (w * (PowerSeries.X - PowerSeries.C (ℓ : O)) * PowerSeries.X ^ (ℓ - 1) *
      (Formalism.WindowSums.p1 ℓ ε u') ^ (ℓ - 1)) ^ r
      = (w * (PowerSeries.X - PowerSeries.C (ℓ : O)) * PowerSeries.X ^ (ℓ - 1)) ^ r *
        (Formalism.WindowSums.p1 ℓ ε u') ^ ((ℓ - 1) * r) := by
    rw [mul_pow, ← pow_mul]
  unfold Formalism.WindowSums.IdLQ
  by_cases h1 : v ≤ σ
  · apply Ideal.mul_mem_right
    rw [show (ℓ : O) ^ σ = (ℓ : O) ^ (σ - v) * (ℓ : O) ^ v by
      rw [← pow_add, Nat.sub_add_cancel h1], map_mul]
    exact Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp))
  push Not at h1
  have hnum : ((v - σ : ℕ) : ℝ) ≤ (((ℓ - 1) * r : ℕ) : ℝ) + 1 - (b : ℝ) / (ℓ : ℝ) := by
    rw [Nat.cast_sub h1.le, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ ℓ), Nat.cast_one]
    set β := (b : ℝ) / (ℓ : ℝ) with hβdef
    have hβ : β * ℓ = b := by rw [hβdef]; field_simp
    have h1R : (σ : ℝ) < v := by exact_mod_cast h1
    have hv2 : (v : ℝ) * ((ℓ : ℝ) - 1) ^ 2 ≤ r * ℓ * ((ℓ : ℝ) - 1) := by
      have := mul_le_mul_of_nonneg_right hvR hd.le
      nlinarith
    by_cases hc : ((ℓ : ℝ) - 1) * r * ℓ < b
    · exfalso
      have hlt : (v : ℝ) * ((ℓ : ℝ) - 1) ^ 2 < σ * ((ℓ : ℝ) - 1) ^ 2 := by nlinarith
      have := lt_of_mul_lt_mul_right hlt (by positivity)
      linarith
    · push Not at hc
      have hβr : β ≤ ((ℓ : ℝ) - 1) * r := by
        by_contra hh; push Not at hh
        have := mul_lt_mul_of_pos_right hh hL
        linarith
      have hA : ((ℓ : ℝ) - ((ℓ : ℝ) - 1) ^ 2) * (((ℓ : ℝ) - 1) * r - β) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by nlinarith) (by linarith)
      have hlt : (v : ℝ) * ((ℓ : ℝ) - 1) ^ 2 <
          (σ + ((ℓ : ℝ) - 1) * r - β) * ((ℓ : ℝ) - 1) ^ 2 := by nlinarith
      have := lt_of_mul_lt_mul_right hlt (by positivity)
      linarith
  have hC2 := Formalism.WindowSums.arc_C2Lower O ℓ ε u' ((ℓ - 1) * r) b (v - σ) hnum
  unfold Formalism.WindowSums.IdLQ at hC2
  obtain ⟨s, t, hst⟩ := Ideal.mem_span_pair.mp hC2
  rw [hx, ← hst]
  have e1 : PowerSeries.C ((ℓ : O) ^ σ) * PowerSeries.C ((ℓ : O) ^ (v - σ)) =
      PowerSeries.C ((ℓ : O) ^ v) := by
    rw [← map_mul, ← pow_add, Nat.add_sub_cancel' h1.le]
  set W := (w * (PowerSeries.X - PowerSeries.C (ℓ : O)) * PowerSeries.X ^ (ℓ - 1)) ^ r
  have e : PowerSeries.C ((ℓ : O) ^ σ) * (W * (s * PowerSeries.C ((ℓ : O) ^ (v - σ)) +
      t * PowerSeries.X ^ b)) = (W * s) * PowerSeries.C ((ℓ : O) ^ v) +
      (PowerSeries.C ((ℓ : O) ^ σ) * W * t) * PowerSeries.X ^ b := by
    linear_combination (W * s) * e1
  rw [e]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span (by simp)))
end Formalism.NOK
