-- Prove2me | solution 1 for BOLDSelect.Balance.gammaRate_bounded_of_frozen
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-30T23:08:33.054775+00:00
-- url     : https://prove2.me/submissions/9fad0e27-3470-44ff-a12e-df0e7e2af148

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_fd.hex_38.Def_BOLDSelect_Balance_RateFunction
import Definitions.hex_20.hex_b5.Def_BOLDSelect_Balance_Algorithm
import Definitions.hex_11.hex_54.Def_BOLDSelect_Balance_Assumptions
import Theorems.hex_9f.hex_55.Thm_BOLDSelect_Balance_rateI_self_eq_zero
import Theorems.hex_e9.hex_d6.Thm_BOLDSelect_Balance_rateI_toReal_convexOn
import Theorems.hex_5c.hex_03.Thm_BOLDSelect_Balance_gammaRate_le_of_mem_uIcc

open MeasureTheory Filter Topology Set
open scoped ENNReal
open BOLDSelect.Balance

theorem solution {M : ℕ} (Fam : Fin M → ℝ → Measure ℝ)
    (hFam : ∀ x θ, IsProbabilityMeasure (Fam x θ)) (μ : Fin M → ℝ)
    (Θ : Fin M → Set ℝ) (a b : Fin M → ℝ) (hΘ : ParameterSpace Fam μ Θ a b)
    (N : ℕ → Fin M → ℕ) (θ : ℕ → Fin M → ℝ) (s z : Fin M) (hμs : μ s ∈ Ioo (a s) (b s))
    (p : ℝ) (hp : p ∈ Θ z) (K : ℕ)
    (hNz : ∀ᶠ n in atTop, N n z = K) (hθz : ∀ᶠ n in atTop, θ n z = p)
    (hθs : ∀ n, θ n s ∈ Θ s) (hθsl : Tendsto (fun n => θ n s) atTop (𝓝 (μ s))) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ᶠ n in atTop, gammaRate Fam (N n) (θ n) s z ≤ C := by
  set r := min ((μ s - a s) / 2) ((b s - μ s) / 2)
  have hr1 : r ≤ (μ s - a s) / 2 := min_le_left _ _
  have hr2 : r ≤ (b s - μ s) / 2 := min_le_right _ _
  have hrpos : 0 < r := lt_min (by linarith [hμs.1]) (by linarith [hμs.2])
  have hIcc : Icc (μ s - r) (μ s + r) ⊆ Θ s := fun v hv =>
    (hΘ.1 s).2.2.1 ⟨by linarith [hv.1], by linarith [hv.2]⟩
  have hdom : ∀ v ∈ Icc (μ s - r) (μ s + r), (v, p) ∈ effDom Fam z := fun v hv =>
    hΘ.2.2 z s p hp v (hIcc hv) v right_mem_uIcc
  have hc := rateI_toReal_convexOn Fam z p (hFam z p) (Icc (μ s - r) (μ s + r)) (convex_Icc _ _)
    (fun v hv => interior_subset (hdom v hv))
  set B := max (rateI Fam z (μ s - r) p).toReal (rateI Fam z (μ s + r) p).toReal
  refine ⟨(K : ℝ≥0∞) * ENNReal.ofReal B, ENNReal.mul_ne_top (by simp) (by simp), ?_⟩
  have hnear : ∀ᶠ n in atTop, θ n s ∈ Icc (μ s - r) (μ s + r) :=
    hθsl (Icc_mem_nhds (by linarith) (by linarith))
  filter_upwards [hNz, hθz, hnear] with n hN hθ hv
  have hzΘ : θ n z ∈ Θ z := hθ ▸ hp
  obtain ⟨his, hms⟩ := hΘ.2.1 s _ (hθs n)
  obtain ⟨hiz, hmz⟩ := hΘ.2.1 z _ hzΘ
  have hle := gammaRate_le_of_mem_uIcc Fam (N n) (θ n) s z (hFam _ _) his hms (hFam _ _) hiz hmz
    (fun u hu => hΘ.2.2 s z _ (hθs n) _ hzΘ u hu)
    (fun u hu => hΘ.2.2 z s _ hzΘ _ (hθs n) u (by rwa [uIcc_comm])) (θ n s) left_mem_uIcc
  have h0 : rateE Fam s (θ n s) (θ n s) = 0 := by
    unfold rateE; rw [rateI_self_eq_zero Fam s _ (hFam _ _) his hms]; simp
  have hfin : rateI Fam z (θ n s) p ≠ ⊤ := interior_subset (hdom _ hv)
  have h1 : rateE Fam z (θ n s) p ≤ ENNReal.ofReal B := by
    unfold rateE EReal.toENNReal
    rw [if_neg hfin]
    exact ENNReal.ofReal_le_ofReal (hc.le_max_of_mem_Icc ⟨le_rfl, by linarith⟩
      ⟨by linarith, le_rfl⟩ hv)
  rw [h0, mul_zero, zero_add, hN, hθ] at hle
  exact hle.trans (by gcongr)

