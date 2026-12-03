-- Prove2me | solution 1 for MarketplaceLeakage.Communication.etaStar_unique_crossing
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:27:08.269152+00:00
-- url     : https://prove2.me/submissions/741cbae1-748c-4564-aaa0-69644b140b8f

import Mathlib
import Definitions.hex_25.hex_87.Def_MarketplaceLeakage_Communication_piH
import Definitions.hex_a9.hex_75.Def_MarketplaceLeakage_Communication_piL
import Definitions.hex_20.hex_1a.Def_MarketplaceLeakage_Communication_etaStar
import Theorems.hex_a0.hex_62.Thm_MarketplaceLeakage_Communication_piL_deriv_and_monotonicity

set_option autoImplicit false
open MarketplaceLeakage.Communication

private theorem crossing_root_algebra {B D K T : ℝ}
    (hB : 0 < B) (hDB : 0 < D - B) (hK : 0 < K)
    (hT : 0 ≤ T) (hdisc : B ^ 2 - T ^ 2 = D * K) :
    0 < (B - T) / D ∧ (B - T) / D < 1 ∧
      D * ((B - T) / D) ^ 2 - 2 * B * ((B - T) / D) + K = 0 := by
  have hD : 0 < D := by linarith only [hDB, hB]
  have hN : 0 < B - T := by
    by_contra hn
    have hbt : B ≤ T := by linarith only [hn]
    have hp : 0 ≤ (T - B) * (T + B) :=
      mul_nonneg (sub_nonneg.mpr hbt) (by linarith only [hT, hB])
    have hdk : 0 < D * K := mul_pos hD hK
    nlinarith only [hdisc, hp, hdk]
  have hr0 : 0 < (B - T) / D := div_pos hN hD
  have hr1 : (B - T) / D < 1 := by
    apply (div_lt_one₀ hD).mpr
    linarith only [hDB, hT]
  have hrden : D * ((B - T) / D) = B - T := by
    field_simp [ne_of_gt hD]
  have hrootM : D * (D * ((B - T) / D) ^ 2 - 2 * B * ((B - T) / D) + K) = 0 := by
    calc
      D * (D * ((B - T) / D) ^ 2 - 2 * B * ((B - T) / D) + K) =
          (D * ((B - T) / D)) ^ 2 - 2 * B * (D * ((B - T) / D)) + D * K := by ring
      _ = (B - T) ^ 2 - 2 * B * (B - T) + D * K := by rw [hrden]
      _ = 0 := by nlinarith only [hdisc]
  exact ⟨hr0, hr1, (mul_eq_zero.mp hrootM).resolve_left (ne_of_gt hD)⟩

theorem solution {q v c : ℝ} (hc : 0 < c) (hcv : c < v) (hq0 : 0 < q)
    (hq1 : q < 1) (hqv : c < q * v) :
    0 < etaStar q v c ∧ etaStar q v c < 1 ∧
      ∀ η : ℝ, 0 ≤ η → η < 1 →
        (etaStar q v c ≤ η → piL q v c η ≤ piH q v c η) ∧
        (η ≤ etaStar q v c → piH q v c η ≤ piL q v c η) ∧
        (piH q v c η = piL q v c η → η = etaStar q v c) := by
  have hv : 0 < v := lt_trans hc hcv
  have hqv0 : 0 < q * v := lt_trans hc hqv
  have h1q : 0 < 1 - q := sub_pos.mpr hq1
  let K := q * v - c
  let B := q * v * (2 - q) - c
  let D := q * v * (3 * (1 - q) + q ^ 2) - c
  let T := q * Real.sqrt ((1 - q) * v * (v - c))
  let r := etaStar q v c
  have hK : 0 < K := sub_pos.mpr hqv
  have hBK : B = K + q * v * (1 - q) := by dsimp [B, K]; ring
  have hB : 0 < B := by
    rw [hBK]
    exact add_pos hK (mul_pos hqv0 h1q)
  have hDB : 0 < D - B := by
    have hid : D - B = q * v * (1 - q) ^ 2 := by dsimp [D, B]; ring
    rw [hid]
    exact mul_pos hqv0 (sq_pos_of_pos h1q)
  have hD : 0 < D := by linarith only [hDB, hB]
  have hT : 0 ≤ T := mul_nonneg hq0.le (Real.sqrt_nonneg _)
  have hrad : 0 ≤ (1 - q) * v * (v - c) :=
    le_of_lt (mul_pos (mul_pos h1q hv) (sub_pos.mpr hcv))
  have hdisc : B ^ 2 - T ^ 2 = D * K := by
    dsimp only [T]
    rw [mul_pow, Real.sq_sqrt hrad]
    dsimp [B, D, K]
    ring
  have halg := crossing_root_algebra hB hDB hK hT hdisc
  have hrdef : r = (B - T) / D := rfl
  have hr0 : 0 < r := by simpa only [hrdef] using halg.1
  have hr1 : r < 1 := by simpa only [hrdef] using halg.2.1
  have hroot : D * r ^ 2 - 2 * B * r + K = 0 := by
    simpa only [hrdef] using halg.2.2
  have hscaled (η : ℝ) (hη : η ≠ 1) :
      (1 - η) * (piL q v c η - piH q v c η) = D * η ^ 2 - 2 * B * η + K := by
    have hd : 1 - η ≠ 0 := sub_ne_zero.mpr (Ne.symm hη)
    dsimp [piL, piH, D, B, K]
    field_simp [hd]
    ring
  have hzero : (1 - r) * (piL q v c r - piH q v c r) = 0 := by
    rw [hscaled r (ne_of_lt hr1), hroot]
  have hcross : piL q v c r = piH q v c r :=
    sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (ne_of_gt (sub_pos.mpr hr1)))
  have hmon := MarketplaceLeakage.Communication.piL_deriv_and_monotonicity hc hcv hq0 hq1 hqv
  have hanti := hmon.2.2.2.1
  have hmono := hmon.2.2.2.2
  have hrmem : r ∈ Set.Ico (0 : ℝ) 1 := Set.mem_Ico.mpr ⟨hr0.le, hr1⟩
  refine ⟨hr0, hr1, ?_⟩
  intro η hη0 hη1
  have hηmem : η ∈ Set.Ico (0 : ℝ) 1 := Set.mem_Ico.mpr ⟨hη0, hη1⟩
  refine ⟨?_, ?_, ?_⟩
  · intro hle
    calc
      piL q v c η ≤ piL q v c r := hanti.antitoneOn hrmem hηmem hle
      _ = piH q v c r := hcross
      _ ≤ piH q v c η := hmono.monotone hle
  · intro hle
    calc
      piH q v c η ≤ piH q v c r := hmono.monotone hle
      _ = piL q v c r := hcross.symm
      _ ≤ piL q v c η := hanti.antitoneOn hηmem hrmem hle
  · intro heq
    rcases lt_trichotomy η r with hlt | hsame | hgt
    · have hlt' : piH q v c η < piL q v c η := calc
        piH q v c η < piH q v c r := hmono hlt
        _ = piL q v c r := hcross.symm
        _ < piL q v c η := hanti hηmem hrmem hlt
      exact False.elim ((ne_of_lt hlt') heq)
    · exact hsame
    · have hlt' : piL q v c η < piH q v c η := calc
        piL q v c η < piL q v c r := hanti hrmem hηmem hgt
        _ = piH q v c r := hcross
        _ < piH q v c η := hmono hgt
      exact False.elim ((ne_of_lt hlt') heq.symm)
