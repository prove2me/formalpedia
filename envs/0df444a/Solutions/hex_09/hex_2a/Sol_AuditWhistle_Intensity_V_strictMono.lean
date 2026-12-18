-- Prove2me | solution 1 for AuditWhistle.Intensity.V_strictMono
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-17T20:21:49.889006+00:00
-- url     : https://prove2.me/submissions/40865d31-9ada-4f3f-8cbe-fd080f9f082e

import Mathlib
import Definitions.hex_15.hex_fc.Def_AuditWhistle_Intensity_Setting
import Definitions.hex_d4.hex_6e.Def_AuditWhistle_Intensity_Reaction

open AuditWhistle.Intensity Set

namespace AuditSolB

lemma frac_anti (c0 c1 Y a b : ℝ) (hc0 : 0 < c0) (hc1 : 0 < c1) (hY : 0 < Y) (hab : a ≤ b)
    (hb : b ≤ 1) :
    c0 * (1 - b) * c1 / (c0 * (1 - b) * c1 + Y) ≤ c0 * (1 - a) * c1 / (c0 * (1 - a) * c1 + Y) := by
  have hb' : 0 ≤ 1 - b := by linarith
  have ha' : 0 ≤ 1 - a := by linarith
  have h1 : 0 ≤ c0 * (1 - b) * c1 := by positivity
  have h2 : 0 ≤ c0 * (1 - a) * c1 := by positivity
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have : c0 * (1 - b) * c1 ≤ c0 * (1 - a) * c1 := by
    have := mul_le_mul_of_nonneg_left (show 1 - b ≤ 1 - a by linarith) hc0.le
    exact mul_le_mul_of_nonneg_right this hc1.le
  nlinarith

lemma frac_nonneg (c0 c1 Y a : ℝ) (hc0 : 0 < c0) (hc1 : 0 < c1) (hY : 0 < Y) (ha : a ≤ 1) :
    0 ≤ c0 * (1 - a) * c1 / (c0 * (1 - a) * c1 + Y) := by
  have : 0 ≤ 1 - a := by linarith
  have : 0 ≤ c0 * (1 - a) * c1 := by positivity
  exact div_nonneg this (by linarith)

lemma frac_pos (c0 c1 Y a : ℝ) (hc0 : 0 < c0) (hc1 : 0 < c1) (hY : 0 < Y) (ha : a < 1) :
    0 < c0 * (1 - a) * c1 / (c0 * (1 - a) * c1 + Y) := by
  have : 0 < 1 - a := by linarith
  have : 0 < c0 * (1 - a) * c1 := by positivity
  exact div_pos this (by linarith)

/-- Enforcer best response: the clamp `min 1 c` with `c = q R / γ ≥ 0`. -/
lemma enforcer_iff (M : Model) (q e : ℝ) (hq : 0 ≤ q) :
    IsEnforcerBR M q e ↔ e = min 1 (M.R / M.γ * q) := by
  have hγ := M.hγ
  set c := M.R / M.γ * q with hc
  have hc0 : 0 ≤ c := by have := M.hR; positivity
  have hobj : ∀ e, enforcerObj M q e = M.γ * (c * e - e ^ 2 / 2) := by
    intro e; unfold enforcerObj; rw [hc]; field_simp
  have hopt : ∀ e' ∈ Icc (0:ℝ) 1, c * e' - e' ^ 2 / 2 ≤ c * min 1 c - (min 1 c) ^ 2 / 2 := by
    intro e' he'
    rcases le_total 1 c with h | h
    · rw [min_eq_left h]; nlinarith [he'.1, he'.2]
    · rw [min_eq_right h]; nlinarith [sq_nonneg (c - e')]
  have hmem : min 1 c ∈ Icc (0:ℝ) 1 := ⟨le_min zero_le_one hc0, min_le_left _ _⟩
  constructor
  · rintro ⟨he, hbr⟩
    have h1 := hbr _ hmem
    rw [hobj, hobj] at h1
    have h2 : c * min 1 c - (min 1 c) ^ 2 / 2 ≤ c * e - e ^ 2 / 2 := by
      have := le_of_mul_le_mul_left h1 hγ; linarith
    rcases le_total 1 c with h | h
    · rw [min_eq_left h] at h2 ⊢
      nlinarith [he.1, he.2]
    · rw [min_eq_right h] at h2 ⊢
      nlinarith [sq_nonneg (c - e)]
  · rintro rfl
    refine ⟨hmem, fun e' he' => ?_⟩
    rw [hobj, hobj]
    exact mul_le_mul_of_nonneg_left (hopt e' he') hγ.le

/-- Auditor best response: `a = (1-p) d P`. -/
lemma auditor_iff (M : Model) (P a : ℝ) (ha : a ∈ Ioo (0:ℝ) 1) :
    IsAuditorBR M P a ↔ a = (1 - M.p) * (M.D / M.k) * P := by
  have hk := M.hk
  set s := (1 - M.p) * (M.D / M.k) * P with hs
  have hloss : ∀ x, auditorLoss M P x = (1 - M.p) * P * M.D + M.k / 2 * ((x - s) ^ 2 - s ^ 2) := by
    intro x; unfold auditorLoss; rw [hs]; field_simp; ring
  constructor
  · rintro ⟨_, hbr⟩
    by_contra hne
    have key : ∃ a' ∈ Ioo (0:ℝ) 1, (a' - s) ^ 2 < (a - s) ^ 2 := by
      by_cases h1 : 1 ≤ s
      · refine ⟨(a + 1) / 2, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
        nlinarith [ha.2]
      by_cases h0 : s ≤ 0
      · refine ⟨a / 2, ⟨by linarith [ha.1], by linarith [ha.2]⟩, ?_⟩
        nlinarith [ha.1]
      push Not at h1 h0
      refine ⟨s, ⟨h0, h1⟩, ?_⟩
      have : a - s ≠ 0 := sub_ne_zero.2 hne
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
      positivity
    obtain ⟨a', ha', hlt⟩ := key
    have := hbr a' ha'
    rw [hloss, hloss] at this
    nlinarith
  · intro h
    refine ⟨ha, fun a' _ => ?_⟩
    rw [hloss, hloss, h, sub_self]
    nlinarith [sq_nonneg (a' - s)]

end AuditSolB

open AuditSolB in
theorem solution (M : Model) (τ : ℝ) (hτ : τ ∈ Set.Ioo (0:ℝ) 1) :
    (∀ a ∈ Set.Ioo (0:ℝ) 1, (∃ e1 e0 : ℝ, IsEquilibrium M τ a e1 e0) ↔ V M τ a = 0) ∧
    StrictMonoOn (V M τ) (Set.Icc (0:ℝ) 1) ∧ V M τ 0 < 0 ∧ V M τ 1 = 1 := by
  have hp0 := M.hp0
  have hp1 := M.hp1
  have hβ0 := M.hβ0
  have hβ1 := M.hβ1
  have hτ0 := hτ.1
  have hτ1 := hτ.2
  have hr : 0 < M.R / M.γ := div_pos M.hR M.hγ
  have hd : 0 < M.D / M.k := div_pos M.hD M.hk
  have c0 : 0 < 1 - M.p := by linarith
  have cβ : 0 < 1 - M.β := by linarith
  have cβτ : 0 < 1 - M.β * τ := by nlinarith
  have cY1 : 0 < M.p * (1 - M.β) := mul_pos hp0 cβ
  have cY0 : 0 < M.p * (1 - (1 - M.β) * τ) := mul_pos hp0 (by nlinarith)
  have hβτ : 0 < M.β * τ := by nlinarith
  -- e0Of never exceeds 1
  have he0le : ∀ a ∈ Icc (0:ℝ) 1, e0Of M τ a ≤ 1 := by
    intro a ha
    unfold e0Of
    set X := (1 - M.p) * (1 - a) * (1 - M.β * τ)
    set Y := M.p * (1 - (1 - M.β) * τ)
    have ha2 : 0 ≤ 1 - a := by linarith [ha.2]
    have hX : 0 ≤ X := by positivity
    have hq : X / (X + Y) ≤ 1 - M.p := by
      rw [div_le_iff₀ (by linarith)]
      have h1 : (1 - a) * (1 - M.β * τ) ≤ 1 - (1 - M.β) * τ := by
        have : 0 ≤ 1 - a := by linarith [ha.2]
        nlinarith [ha.1]
      have : M.p * X ≤ (1 - M.p) * Y := by
        simp only [X, Y]
        have := mul_le_mul_of_nonneg_left h1 (mul_nonneg hp0.le c0.le)
        nlinarith
      nlinarith
    have hRγ := M.hRγ
    have hRγ' : M.R / M.γ * (1 - M.p) < 1 := by
      rw [lt_div_iff₀ c0] at hRγ; linarith
    have hq0 : 0 ≤ X / (X + Y) := div_nonneg hX (by linarith)
    nlinarith [mul_le_mul_of_nonneg_left hq hr.le]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a ha
    have haI : a ∈ Icc (0:ℝ) 1 := ⟨ha.1.le, ha.2.le⟩
    -- posteriors
    have hpost1 : postW1 M τ a = (1 - M.p) * (1 - a) * M.β /
        ((1 - M.p) * (1 - a) * M.β + M.p * (1 - M.β)) := by
      unfold postW1 jointBW1 jointGW1
      have : 0 < (1 - M.p) * (1 - a) * M.β + M.p * (1 - M.β) := by
        have := frac_pos (1 - M.p) M.β (M.p * (1 - M.β)) a c0 (by linarith) cY1 ha.2
        have : 0 < 1 - a := by linarith [ha.2]
        positivity
      field_simp
    have hpost0 : postW0 M τ a = (1 - M.p) * (1 - a) * (1 - M.β * τ) /
        ((1 - M.p) * (1 - a) * (1 - M.β * τ) + M.p * (1 - (1 - M.β) * τ)) := rfl
    have hq1 : 0 ≤ postW1 M τ a := by
      rw [hpost1]; exact frac_nonneg _ _ _ a c0 (by linarith) cY1 ha.2.le
    have hq0 : 0 ≤ postW0 M τ a := by
      rw [hpost0]; exact frac_nonneg _ _ _ a c0 cβτ cY0 ha.2.le
    have he1 : min 1 (M.R / M.γ * postW1 M τ a) = e1Of M a := by
      rw [hpost1]; rfl
    have he0 : min 1 (M.R / M.γ * postW0 M τ a) = e0Of M τ a := by
      rw [hpost0, min_eq_right]; · rfl
      exact he0le a haI
    have hVeq : V M τ a = a - (1 - M.p) * (M.D / M.k) * detectProb M τ (e1Of M a) (e0Of M τ a) := by
      unfold V detectProb; ring
    constructor
    · rintro ⟨e1, e0, hA, hE1, hE0⟩
      rw [enforcer_iff M _ _ hq1, he1] at hE1
      rw [enforcer_iff M _ _ hq0, he0] at hE0
      rw [auditor_iff M _ a ha, hE1, hE0] at hA
      rw [hVeq]; linarith
    · intro hV
      refine ⟨e1Of M a, e0Of M τ a, ?_, ?_, ?_⟩
      · rw [auditor_iff M _ a ha]; rw [hVeq] at hV; linarith
      · rw [enforcer_iff M _ _ hq1, he1]
      · rw [enforcer_iff M _ _ hq0, he0]
  · intro a ha b hb hab
    have h1 : e1Of M b ≤ e1Of M a := by
      unfold e1Of
      apply min_le_min_left
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact frac_anti _ _ _ a b c0 (by linarith) cY1 hab.le hb.2
    have h0 : e0Of M τ b ≤ e0Of M τ a := by
      unfold e0Of
      apply mul_le_mul_of_nonneg_left _ hr.le
      exact frac_anti _ _ _ a b c0 cβτ cY0 hab.le hb.2
    unfold V
    have k1 : 0 ≤ (1 - M.p) * (M.D / M.k) := by positivity
    have := mul_le_mul_of_nonneg_left h1 hβτ.le
    have := mul_le_mul_of_nonneg_left h0 cβτ.le
    have : M.β * τ * e1Of M b + (1 - M.β * τ) * e0Of M τ b ≤
        M.β * τ * e1Of M a + (1 - M.β * τ) * e0Of M τ a := by linarith
    have := mul_le_mul_of_nonneg_left this k1
    linarith
  · unfold V
    have e1p : 0 < e1Of M 0 := by
      unfold e1Of
      apply lt_min one_pos
      exact mul_pos hr (frac_pos _ _ _ 0 c0 (by linarith) cY1 (by norm_num))
    have e0p : 0 < e0Of M τ 0 := by
      unfold e0Of
      exact mul_pos hr (frac_pos _ _ _ 0 c0 cβτ cY0 (by norm_num))
    have : 0 < M.β * τ * e1Of M 0 + (1 - M.β * τ) * e0Of M τ 0 := by positivity
    have : 0 < (1 - M.p) * (M.D / M.k) * (M.β * τ * e1Of M 0 + (1 - M.β * τ) * e0Of M τ 0) := by
      positivity
    linarith
  · unfold V e1Of e0Of
    simp
