-- Prove2me | solution 1 for SellVsPPU.Duopoly.a21_ppu_best_response
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:43.264078+00:00
-- url     : https://prove2.me/submissions/387604a4-2e27-4f99-83e5-5b44c679d847

import Mathlib
import Definitions.hex_89.hex_3e.Def_SellVsPPU_Duopoly_Model

open MeasureTheory SellVsPPU.Duopoly

private noncomputable def cutoff (P : Params) (s p : ℝ) : ℝ :=
  if 0 < p then min P.qm (s / p) else P.qm

private lemma cutoff_spec (P : Params) (hq : 0 < P.qm) (s p : ℝ)
    (hs : 0 < s) (hp : p ≤ P.a) :
    0 ≤ cutoff P s p ∧ cutoff P s p * p ≤ s ∧
    profitU P s p = (p - cu P) * (cutoff P s p ^ 2 / 2) / P.qm := by
  have mem (q : ℝ) : q ∈ ppuSet P s p ↔ q ∈ Set.Icc 0 P.qm ∧ q * p ≤ s := by
    change (q ∈ Set.Icc 0 P.qm ∧ 0 ≤ q * (P.a - p) ∧
      q * P.a - s ≤ q * (P.a - p)) ↔ _
    rw [mul_sub, sub_le_sub_iff_left]
    exact ⟨fun h => ⟨h.1, h.2.2⟩, fun h =>
      ⟨h.1, sub_nonneg.mpr (mul_le_mul_of_nonneg_left hp h.1.1), h.2⟩⟩
  have spec : 0 ≤ cutoff P s p ∧ cutoff P s p * p ≤ s ∧
      ppuSet P s p = Set.Icc 0 (cutoff P s p) := by
    unfold cutoff
    split_ifs with h
    · refine ⟨le_min hq.le (div_pos hs h).le,
        (le_div_iff₀ h).mp (min_le_right _ _), ?_⟩
      ext q
      rw [mem, Set.mem_Icc, Set.mem_Icc, le_min_iff, le_div_iff₀ h, and_assoc]
    · have bound (q : ℝ) (hq' : 0 ≤ q) : q * p ≤ s :=
        (mul_nonpos_of_nonneg_of_nonpos hq' (le_of_not_gt h)).trans hs.le
      refine ⟨hq.le, bound _ hq.le, ?_⟩
      ext q
      rw [mem]
      exact ⟨And.left, fun hq' => ⟨hq', bound _ hq'.1⟩⟩
  obtain ⟨ht, hb, heq⟩ := spec
  refine ⟨ht, hb, ?_⟩
  unfold profitU
  rw [heq, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht,
    integral_id, zero_pow (by decide : 2 ≠ 0), sub_zero]

private lemma compare_payoffs {c m p b t : ℝ} (hm : 0 < m) (hc : c ≤ m)
    (ht : 0 ≤ t) (hspend : t * p ≤ b * m) (hcap : 0 ≤ (2 * c - m) * (m - p)) :
    (p - c) * (t ^ 2 / 2) ≤ (m - c) * (b ^ 2 / 2) := by
  apply (mul_le_mul_iff_right₀ hm).mp
  apply sub_nonneg.mp
  have hmargin := sub_nonneg.mpr hc
  have hslack := sub_nonneg.mpr hspend
  calc
    0 ≤ (m * (m - c) * (b - t) ^ 2 + 2 * (m - c) * t * (b * m - t * p) +
        (2 * c - m) * (m - p) * t ^ 2) / 2 := by positivity
    _ = _ := by ring

theorem solution (P : Params) (hP : P.Admissible)
    (ps : ℝ) (hps : 0 < ps) (hpsq : ps ≤ P.qm * min (2 * cu P) P.a) :
    min (2 * cu P) P.a ≤ P.a ∧
    ∀ pu' : ℝ, pu' ≤ P.a →
      profitU P ps pu' ≤ profitU P ps (min (2 * cu P) P.a) := by
  obtain ⟨ha, hq, hc, hd, hca⟩ := hP
  have hcu : 0 < cu P := add_pos_of_pos_of_nonneg (div_pos hc hq) hd
  let m := min (2 * cu P) P.a
  have hma : m ≤ P.a := min_le_right _ _
  have hcm : cu P ≤ m := le_min (by linarith only [hcu]) hca
  have hm : 0 < m := hcu.trans_le hcm
  have hbind : cutoff P ps m * m = ps := by
    rw [cutoff, if_pos hm, min_eq_right ((div_le_iff₀ hm).mpr hpsq),
      div_mul_cancel₀ _ hm.ne']
  refine ⟨hma, ?_⟩
  intro p hp
  obtain ⟨ht, hb, hprofit⟩ := cutoff_spec P hq ps p hps hp
  rw [hprofit, (cutoff_spec P hq ps m hps hma).2.2]
  apply div_le_div_of_nonneg_right _ hq.le
  apply compare_payoffs hm hcm ht (hb.trans_eq hbind.symm)
  unfold m
  rcases le_total (2 * cu P) P.a with h | h
  · rw [min_eq_left h, sub_self, zero_mul]
  · rw [min_eq_right h]
    exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp)
