-- Prove2me | solution 1 for AutobidInapprox.seq_welfare_hard_imp_opt_gap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:28:24.888878+00:00
-- url     : https://prove2.me/submissions/0dd6ebbe-0e87-4ab2-bf2f-bcbb45ffbbd0

import Mathlib
import Definitions.hex_e4.hex_cb.Def_AutobidInapprox_SeqProblems
import Theorems.hex_69.hex_91.Thm_AutobidInapprox_seq_welfare_le_opt
import Theorems.hex_10.hex_b3.Thm_AutobidInapprox_responsive_welfare_near_opt

noncomputable section
open Classical
open AutobidInapprox

theorem solution (ρ α β μ : ℝ) (hα : 0 < α) (hβ : 0 < β) (hμ0 : 0 < μ)
    (hμ1 : μ < 1) (h : SeqWelfareHard ρ α β μ) :
    ∃ s : ℝ, 0 < s ∧ PromiseNPHard
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ max 1 ρ * s ≤ c.inst.optAllocWelfare}
      {w | ∃ c : Code, c.Valid ∧ w = c.enc ∧ c.inst.optAllocWelfare ≤ s} := by
  obtain ⟨s, hs, hH⟩ := h
  refine ⟨s, hs, ?_⟩
  intro Sym _ _ L hL
  obtain ⟨f, hf, hfx⟩ := hH Sym L hL
  refine ⟨f, hf, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · obtain ⟨c, hc, hw, hT⟩ := (hfx x).1 hx
    obtain ⟨m, y, hr, hw2⟩ := hT 1 le_rfl
    exact ⟨c, hc, hw, hw2.trans (seq_welfare_le_opt c.inst 1 le_rfl m y hr.1.2.1)⟩
  · obtain ⟨c, hc, hw, hT⟩ := (hfx x).2 hx
    refine ⟨c, hc, hw, ?_⟩
    haveI : Nonempty (Fin c.n) := ⟨⟨0, hc.1⟩⟩
    have hv : ∀ i j, 0 ≤ c.inst.val i j := fun i j => by
      show (0 : ℝ) ≤ (c.val i j : ℝ); exact_mod_cast hc.2.2.1 i j
    have hM : 1 ≤ c.inst.M := by
      show (1 : ℝ) ≤ (c.M : ℝ); exact_mod_cast hc.2.1
    obtain ⟨T₀, hT₀⟩ := responsive_welfare_near_opt c.inst hv hM μ hμ0 hμ1 α β hα hβ
    by_contra hlt
    push_neg at hlt
    set O := c.inst.optAllocWelfare with hO
    set n : ℝ := (Fintype.card (Fin c.n) : ℝ) with hn
    have hOs : 0 < O - s := by linarith
    set T : ℕ := max T₀ (⌈n * O / (O - s)⌉₊ + 1) with hTdef
    obtain ⟨m, y, hr, hw2⟩ := hT₀ T (le_max_left _ _)
    have hlt2 := hT T m y hr
    have hT1 : (⌈n * O / (O - s)⌉₊ + 1 : ℕ) ≤ T := le_max_right _ _
    have hTr : (⌈n * O / (O - s)⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by exact_mod_cast hT1
    have hc := Nat.le_ceil (n * O / (O - s))
    have hTpos : (0 : ℝ) < T := by
      have : (0 : ℝ) ≤ (⌈n * O / (O - s)⌉₊ : ℝ) := Nat.cast_nonneg _
      linarith
    have hnT : n * O < (O - s) * T := by
      have : n * O / (O - s) < T := by linarith
      rw [div_lt_iff₀ hOs] at this; linarith
    have key : s ≤ (1 - n / T) * O := by
      have h3 : n * O / T < O - s := by rw [div_lt_iff₀ hTpos]; linarith
      have e : (1 - n / T) * O = O - n * O / T := by ring
      rw [e]; linarith
    linarith
