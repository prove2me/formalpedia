-- Prove2me | solution 1 for ReservationPolicy.proposition_5
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T10:49:23.643098+00:00
-- url     : https://prove2.me/submissions/265335a1-b088-45cc-a17d-1267a3b47858

import Mathlib
import Definitions.hex_bd.hex_6f.Def_ReservationPolicy_Params_Valid
import Definitions.hex_86.hex_21.Def_ReservationPolicy_IsInvestCandidate
import Definitions.hex_d3.hex_d9.Def_ReservationPolicy_IsPolicyEq
import Definitions.hex_f8.hex_da.Def_ReservationPolicy_Feasible
import Definitions.hex_85.hex_8d.Def_ReservationPolicy_welfare
import Definitions.hex_25.hex_93.Def_ReservationPolicy_Params_sStar
import Definitions.hex_87.hex_f5.Def_ReservationPolicy_Params_zPrime
import Theorems.hex_de.hex_a8.Thm_ReservationPolicy_eq_28
import Theorems.hex_fd.hex_bd.Thm_ReservationPolicy_eq_56

namespace ReservationPolicy

lemma p5_den_pos (k q a : ℝ) (hk : 1 / 4 < k) (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) : 0 < 32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q)) := by
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hk), mul_pos (sub_pos.2 hk) (sub_pos.2 hq1),
    mul_pos (sub_pos.2 hk) (sub_pos.2 ha1), mul_pos (sub_pos.2 hq1) (sub_pos.2 ha1),
    mul_pos (mul_pos (sub_pos.2 hk) (sub_pos.2 hq1)) (sub_pos.2 ha1)]

lemma p5_zd_pos (k q : ℝ) (hk : 1 / 4 < k) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < 96 * k ^ 2 - 16 * k * q - 16 * k + 3 * q := by
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hk), mul_pos (sub_pos.2 hk) (sub_pos.2 hq1)]

lemma p5_Nz_pos (k q a : ℝ) (hk : 1 / 4 < k) (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a) :
    0 < 32 * k ^ 2 + q - 8 * k * (1 - a + a * q) := by
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hk), mul_pos (mul_pos ha0 (sub_pos.2 hq1))
    (by linarith : (0:ℝ) < k)]

lemma p5_NX1_pos (k q : ℝ) (hk : 1 / 4 < k) (hq0 : 0 < q) (hq1 : q < 1) :
    0 < 32 * k ^ 2 + q - 8 * k - 4 * k * q := by
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hk), mul_pos (sub_pos.2 hk) (sub_pos.2 hq1)]

lemma p5_G2_pos (k q a : ℝ) (hk : 1 / 4 < k) (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) : 0 < (16 * k - 3) * (4 * k - q) - 4 * a * (1 - q) * (4 * k - 1) := by
  nlinarith [mul_pos (sub_pos.2 hk) (sub_pos.2 hk), mul_pos (sub_pos.2 hk) (sub_pos.2 hq1),
    mul_pos (mul_pos (sub_pos.2 hk) (sub_pos.2 hq1)) (sub_pos.2 ha1)]

lemma p5_H1_pos (k q a : ℝ) (hk : 1 / 4 < k) (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) :
    0 < 256 * k ^ 3 - 144 * k ^ 2 * q - 32 * k ^ 2 + 16 * k * q ^ 2 + 24 * k * q - 2 * q ^ 2 - q -
      a * (96 * k ^ 2 * (1 - q) + 16 * k * q ^ 2 - 16 * k - 2 * q ^ 2 + 2 * q) := by
  have hu := sub_pos.2 hk
  have hv := sub_pos.2 hq1
  have hw := sub_pos.2 ha1
  nlinarith [mul_pos hu hu, mul_pos (mul_pos hu hu) hu, mul_pos hu hv, mul_pos (mul_pos hu hu) hv,
    mul_pos (mul_pos hu hv) hv, mul_pos hv hq0, mul_pos (mul_pos hu hv) hq0,
    mul_pos (mul_pos hu hu) ha0, mul_pos (mul_pos hu hu) hw, mul_pos (mul_pos hu hv) hw,
    mul_pos (mul_pos hu hv) ha0, mul_pos (mul_pos hv hq0) hw, mul_pos (mul_pos hv hq0) ha0,
    mul_pos (mul_pos (mul_pos hu hu) hv) ha0, mul_pos (mul_pos (mul_pos hu hu) hv) hw,
    mul_pos (mul_pos (mul_pos hu hv) hq0) ha0, mul_pos (mul_pos (mul_pos hu hv) hq0) hw]

lemma p5_core (k q a z M : ℝ) (hk : 1 / 4 < k) (hq0 : 0 < q) (hq1 : q < 1) (ha0 : 0 < a)
    (ha1 : a < 1) (hz : z < 1 / 2)
    (hM : M = 16 * k * (16 * k ^ 2 - 3 * k - 5 * k * a + a) +
      (-3 * a + 8 * k * (3 - 16 * k + 10 * k * a)) * q + (16 * k - 3) * (1 - a) * q ^ 2)
    (hMpos : 0 < M) :
    (0 <
        (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) *
            ((8 * k - 1) * (8 * k - q) *
                (z * (96 * k ^ 2 - 16 * k * q - 16 * k + 3 * q) - (32 * k ^ 2 + q - 8 * k * (1 - a + a * q))) /
              (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q)))) /
          ((8 * k - 1) * (8 * k - q) * M) ↔
      (32 * k ^ 2 + q - 8 * k * (1 - a + a * q)) / (3 * (32 * k ^ 2 + q) - 16 * k * (1 + q)) < z) ∧
    (0 <
        (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) *
            ((8 * k - 1) * (8 * k - q) *
                (z * (96 * k ^ 2 - 16 * k * q - 16 * k + 3 * q) - (32 * k ^ 2 + q - 8 * k * (1 - a + a * q))) /
              (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q)))) /
          ((8 * k - 1) * (8 * k - q) * M) →
      (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) *
              ((8 * k - 1) * (8 * k - q) *
                  (z * (96 * k ^ 2 - 16 * k * q - 16 * k + 3 * q) - (32 * k ^ 2 + q - 8 * k * (1 - a + a * q))) /
                (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q)))) /
            ((8 * k - 1) * (8 * k - q) * M) <
          a *
            ((32 * k ^ 2 * z + z * q + 4 * k * (1 - a) * (1 - q) - 4 * k * z * (2 + q)) /
              (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q)))) ∧
        (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) *
              ((8 * k - 1) * (8 * k - q) *
                  (z * (96 * k ^ 2 - 16 * k * q - 16 * k + 3 * q) - (32 * k ^ 2 + q - 8 * k * (1 - a + a * q))) /
                (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q)))) /
            ((8 * k - 1) * (8 * k - q) * M) <
          (1 - a) *
            (1 -
              (32 * k ^ 2 * z + z * q - 4 * k * (z + a + 2 * z * q - a * q)) /
                (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q))))) := by
  have hden := p5_den_pos k q a hk hq0 hq1 ha0 ha1
  have hzd := p5_zd_pos k q hk hq0 hq1
  have hNz := p5_Nz_pos k q a hk hq0 hq1 ha0
  have hNX1 := p5_NX1_pos k q hk hq0 hq1
  have hG2 := p5_G2_pos k q a hk hq0 hq1 ha0 ha1
  have hH1 := p5_H1_pos k q a hk hq0 hq1 ha0 ha1
  have hk1 : 0 < 4 * k - 1 := by linarith
  have hk8 : 0 < 8 * k - 1 := by linarith
  have hkq : 0 < 4 * k - q := by linarith
  have hkq8 : 0 < 8 * k - q := by linarith
  have hq1' : 0 < 1 - q := by linarith
  have ha1' : 0 < 1 - a := by linarith
  set den := 32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q)) with hden_def
  set Zd := 96 * k ^ 2 - 16 * k * q - 16 * k + 3 * q with hZd_def
  set Nz := 32 * k ^ 2 + q - 8 * k * (1 - a + a * q) with hNz_def
  have hS : (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) *
      ((8 * k - 1) * (8 * k - q) * (z * Zd - Nz) / den) / ((8 * k - 1) * (8 * k - q) * M) =
      (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) * (z * Zd - Nz) / (den * M) := by
    have key : ∀ C X Y d m : ℝ, Y ≠ 0 → C * (Y * X / d) / (Y * m) = C * X / (d * m) := by
      intro C X Y d m hY
      rcases eq_or_ne d 0 with rfl | hd
      · simp
      rcases eq_or_ne m 0 with rfl | hm
      · simp
      field_simp
    exact key _ _ _ _ _ (by positivity)
  have hC : 0 < (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) := by positivity
  have hiff : 0 < (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) * (z * Zd - Nz) / (den * M) ↔
      Nz < z * Zd := by
    rw [div_pos_iff_of_pos_right (by positivity), mul_pos_iff_of_pos_left hC, sub_pos]
  rw [hS]
  refine ⟨?_, ?_⟩
  · rw [hiff, div_lt_iff₀ (by rw [hZd_def] at hzd; linarith), mul_comm]
    constructor <;> intro h <;> linarith [show 3 * (32 * k ^ 2 + q) - 16 * k * (1 + q) = Zd by ring]
  intro hpos
  have hN : Nz < z * Zd := hiff.1 hpos
  have hgap : 0 < Zd / 2 - Nz := by nlinarith
  constructor
  · rw [← sub_pos]
    have hg : 0 < M * (4 * k * (1 - a) * (1 - q) + z * (32 * k ^ 2 + q - 8 * k - 4 * k * q)) -
        (4 * k - 1) * (1 - a) * (4 * k - q) * (1 - q) * (z * Zd - Nz) := by
      have h1 : 0 < (Zd / 2 - Nz) * (M * (4 * k * (1 - a) * (1 - q) +
          z * (32 * k ^ 2 + q - 8 * k - 4 * k * q)) -
          (4 * k - 1) * (1 - a) * (4 * k - q) * (1 - q) * (z * Zd - Nz)) := by
        have e : (Zd / 2 - Nz) * (M * (4 * k * (1 - a) * (1 - q) +
            z * (32 * k ^ 2 + q - 8 * k - 4 * k * q)) -
            (4 * k - 1) * (1 - a) * (4 * k - q) * (1 - q) * (z * Zd - Nz)) =
            (1 / 2 - z) * (M * (Zd * (4 * k * (1 - a) * (1 - q)) +
              (32 * k ^ 2 + q - 8 * k - 4 * k * q) * Nz)) +
            (z * Zd - Nz) * (den * (256 * k ^ 3 - 144 * k ^ 2 * q - 32 * k ^ 2 + 16 * k * q ^ 2 +
              24 * k * q - 2 * q ^ 2 - q -
              a * (96 * k ^ 2 * (1 - q) + 16 * k * q ^ 2 - 16 * k - 2 * q ^ 2 + 2 * q)) / 2) := by
          rw [hM]; ring
        rw [e]
        have : 0 < M * (Zd * (4 * k * (1 - a) * (1 - q)) +
              (32 * k ^ 2 + q - 8 * k - 4 * k * q) * Nz) := by positivity
        have : 0 < z * Zd - Nz := by linarith
        positivity
      exact pos_of_mul_pos_right h1 hgap.le
    have e : a * ((32 * k ^ 2 * z + z * q + 4 * k * (1 - a) * (1 - q) - 4 * k * z * (2 + q)) / den) -
        (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) * (z * Zd - Nz) / (den * M) =
        a * (M * (4 * k * (1 - a) * (1 - q) + z * (32 * k ^ 2 + q - 8 * k - 4 * k * q)) -
        (4 * k - 1) * (1 - a) * (4 * k - q) * (1 - q) * (z * Zd - Nz)) / (den * M) := by
      field_simp
      ring
    rw [e]
    positivity
  · rw [← sub_pos]
    have hg : 0 < (1 - z) * ((8 * k - 1) * (4 * k - q)) * M -
        (4 * k - 1) * a * (4 * k - q) * (1 - q) * (z * Zd - Nz) := by
      have e : (1 - z) * ((8 * k - 1) * (4 * k - q)) * M -
          (4 * k - 1) * a * (4 * k - q) * (1 - q) * (z * Zd - Nz) =
          (4 * k - q) * den * ((16 * k - 3) * (4 * k - q) - 4 * a * (1 - q) * (4 * k - 1)) / 2 +
          (1 / 2 - z) * ((8 * k - 1) * (4 * k - q) * M +
            (4 * k - 1) * a * (4 * k - q) * (1 - q) * Zd) := by
        rw [hM]; ring
      rw [e]
      have : 0 < 1 / 2 - z := by linarith
      positivity
    have e : (1 - a) * (1 - (32 * k ^ 2 * z + z * q - 4 * k * (z + a + 2 * z * q - a * q)) / den) -
        (4 * k - 1) * (1 - a) * a * (4 * k - q) * (1 - q) * (z * Zd - Nz) / (den * M) =
        (1 - a) * ((1 - z) * ((8 * k - 1) * (4 * k - q)) * M -
        (4 * k - 1) * a * (4 * k - q) * (1 - q) * (z * Zd - Nz)) / (den * M) := by
      field_simp
      ring
    rw [e]
    positivity

end ReservationPolicy

open ReservationPolicy in
theorem solution (P : Params) (hP : P.Valid) (b : Benchmark) (hb : IsInvestCandidate P b) :
    Feasible P b P.sStar ∧ P.sStar < 1 ∧ (0 < P.sStar ↔ P.zPrime < P.z) ∧
    (∀ (s₁ s₂ : ℝ) (o₁ o₂ : PolicyOutcome), Feasible P b s₁ → Feasible P b s₂ →
      IsPolicyEq P b s₁ o₁ → IsPolicyEq P b s₂ o₂ → s₁ < s₂ → s₂ ≤ P.sStar →
        welfare P o₁ < welfare P o₂) ∧
    (∀ (s₁ s₂ : ℝ) (o₁ o₂ : PolicyOutcome), Feasible P b s₁ → Feasible P b s₂ →
      IsPolicyEq P b s₁ o₁ → IsPolicyEq P b s₂ o₂ → P.sStar ≤ s₁ → s₁ < s₂ →
        welfare P o₂ < welfare P o₁) := by
  obtain ⟨hρY0, hρYX, hρX1, h28⟩ := eq_28 P hP
  obtain ⟨hbx, hby⟩ := h28 b hb
  obtain ⟨hmu2, c, U₀, hc, hU⟩ := eq_56 P hP b hb
  have hρX0 : 0 < P.rhoXStar := by linarith
  -- algebra on the closed forms
  have halg : (0 < P.sVertex ↔ P.zPrime < P.z) ∧
      (0 < P.sVertex → P.sVertex < P.α * P.rhoXStar ∧
        P.sVertex < (1 - P.α) * (1 - P.rhoYStar)) := by
    obtain ⟨k, ϕ, a, z, κ⟩ := P
    obtain ⟨hk, hϕ0, hϕ1, ha0, ha1, -, -, hz⟩ := hP
    simp only [Params.sVertex, Params.zPrime, Params.rhoXStar, Params.rhoYStar]
    have hk' : 1 / 4 < k := hk
    have ha0' : 0 < a := ha0
    have ha1' : a < 1 := ha1
    have hz' : z < 1 / 2 := hz
    set q := ϕ ^ 2 with hq
    have hq0 : 0 < q := by positivity
    have hq1 : q < 1 := by
      have : (0:ℝ) < ϕ := hϕ0
      have : ϕ < 1 := hϕ1
      nlinarith
    have hden := p5_den_pos k q a hk' hq0 hq1 ha0' ha1'
    have hmu1 : Params.mu1 ⟨k, ϕ, a, z, κ⟩ =
        (8 * k - 1) * (8 * k - q) * (z * (96 * k ^ 2 - 16 * k * q - 16 * k + 3 * q) -
          (32 * k ^ 2 + q - 8 * k * (1 - a + a * q))) /
        (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q))) := by
      rw [eq_div_iff hden.ne']
      have hD : (8 * k - q) * (8 * k - 1 - a) - q * (1 - a) * (8 * k - 1) =
          2 * (32 * k ^ 2 + q - 4 * k * (1 + 2 * q + a * (1 - q))) := by ring
      have hDne : (8 * k - q) * (8 * k - 1 - a) - q * (1 - a) * (8 * k - 1) ≠ 0 := by
        rw [hD]; positivity
      have hd : Params.dStar ⟨k, ϕ, a, z, κ⟩ *
          ((8 * k - q) * (8 * k - 1 - a) - q * (1 - a) * (8 * k - 1)) =
          (8 * k - q) * ((8 * k - 1) * (1 - 2 * z) + a) + q * (1 - a) * (8 * k - 1) :=
        div_mul_cancel₀ _ hDne
      simp only [Params.mu1]
      linear_combination (-(16 * k * (6 * k - 1) - (16 * k - 3) * q) / 2) * hd
    have hM : Params.mu2 ⟨k, ϕ, a, z, κ⟩ = 16 * k * (16 * k ^ 2 - 3 * k - 5 * k * a + a) +
        (-3 * a + 8 * k * (3 - 16 * k + 10 * k * a)) * q + (16 * k - 3) * (1 - a) * q ^ 2 := by
      simp only [Params.mu2]; rw [hq]; ring
    rw [hmu1]
    exact p5_core k q a z _ hk' hq0 hq1 ha0' ha1' hz' hM hmu2
  obtain ⟨hiff, hfe⟩ := halg
  have hα0 : 0 < P.α := hP.2.2.2.1
  have hα1 : P.α < 1 := hP.2.2.2.2.1
  have hS0 : 0 ≤ P.sStar := le_max_left _ _
  have hSv : P.sVertex ≤ P.sStar := le_max_right _ _
  have hfeas : Feasible P b P.sStar := by
    refine ⟨hS0, ?_, ?_⟩
    · rw [hbx]
      rcases le_or_gt P.sVertex 0 with h | h
      · rw [Params.sStar, max_eq_left h]; positivity
      · rw [Params.sStar, max_eq_right h.le]; exact (hfe h).1
    · rw [hby]
      rcases le_or_gt P.sVertex 0 with h | h
      · rw [Params.sStar, max_eq_left h]
        have : 0 < 1 - P.rhoYStar := by linarith
        have : 0 < 1 - P.α := by linarith
        positivity
      · rw [Params.sStar, max_eq_right h.le]; exact (hfe h).2
  refine ⟨hfeas, ?_, ?_, ?_, ?_⟩
  · have h1 := hfeas.2.1
    rw [hbx] at h1
    nlinarith
  · rw [Params.sStar, lt_max_iff, ← hiff]
    simp
  · intro s₁ s₂ o₁ o₂ hf₁ _ he₁ he₂ hlt hle
    rw [hU s₁ o₁ he₁, hU s₂ o₂ he₂]
    rcases le_or_gt P.sVertex 0 with h | h
    · rw [Params.sStar, max_eq_left h] at hle
      linarith [hf₁.1]
    · rw [Params.sStar, max_eq_right h.le] at hle
      nlinarith [mul_pos hc (mul_pos (sub_pos.2 hlt) (by linarith : (0:ℝ) < 2 * P.sVertex - s₁ - s₂))]
  · intro s₁ s₂ o₁ o₂ _ _ he₁ he₂ hle hlt
    rw [hU s₁ o₁ he₁, hU s₂ o₂ he₂]
    nlinarith [mul_pos hc (mul_pos (sub_pos.2 hlt) (by linarith : (0:ℝ) < s₁ + s₂ - 2 * P.sVertex))]
