-- Prove2me | solution 1 for PlatformEntry.Regimes.lemma3_b
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:37.489245+00:00
-- url     : https://prove2.me/submissions/cbd4ff27-a3bd-4382-bcdd-7e92cd7bfe18

import Mathlib
import Definitions.hex_1c.hex_ab.Def_PlatformEntry_Regimes_Model

open PlatformEntry.Regimes

private lemma p11_mono {δ β x y : ℝ} (hd : δ ≤ 1) (hb : 0 ≤ β) (hb' : β ≤ 1)
    (hxy : x ≤ y) (hy : y ≤ 1) : P11 δ x β ≤ P11 δ y β := by
  have h₁ : 0 ≤ 2 - β ^ 2 := by nlinarith
  have h₂ : 0 ≤ 1 - β := sub_nonneg.mpr hb'
  have h₃ : 0 ≤ 1 - δ := sub_nonneg.mpr hd
  have h₄ : 0 ≤ 4 - 3 * β := by linarith
  have h₅ : 0 ≤ 2 - x - y := by linarith
  have h₆ : 0 ≤ y - x := sub_nonneg.mpr hxy
  apply sub_nonneg.mp
  calc
    0 ≤ (y - x) * ((2 - β ^ 2) * (2 * δ - β) ^ 2 +
        2 * β ^ 2 * (1 - β) * (1 - δ) + β ^ 3 * (4 - 3 * β) +
        β ^ 2 * ((β - δ) ^ 2 + δ ^ 2) * (2 - x - y)) := by positivity
    _ = P11 δ y β - P11 δ x β := by unfold P11; ring

theorem solution :
    ∀ δ β : ℝ, 0 ≤ δ → δ ≤ 1 → 0 ≤ β → β ≤ 1 →
      ∃ ft : ℝ, ∀ f : ℝ, 0 ≤ f → f < 1 → (0 < P11 δ f β ↔ ft < f) := by
  intro δ β _ hd hb hb'
  by_cases h : 0 < P11 δ 0 β
  · refine ⟨-1, fun f hf hf' => iff_of_true ?_ ?_⟩
    · exact h.trans_le (p11_mono hd hb hb' hf hf'.le)
    · linarith
  have hc : Continuous (fun f : ℝ => P11 δ f β) := by unfold P11; fun_prop
  have hs : IsCompact (Set.Icc (0 : ℝ) 1 ∩ {f | P11 δ f β ≤ 0}) :=
    isCompact_Icc.inter_right (isClosed_le hc continuous_const)
  obtain ⟨t, ht, hmax⟩ := hs.exists_isGreatest ⟨0, ⟨le_rfl, zero_le_one⟩, le_of_not_gt h⟩
  refine ⟨t, fun f hf hf' => ⟨fun hp => ?_, fun htf => ?_⟩⟩
  · exact lt_of_not_ge fun hft => hp.not_ge ((p11_mono hd hb hb' hft ht.1.2).trans ht.2)
  · exact lt_of_not_ge fun hp => htf.not_ge (hmax ⟨⟨hf, hf'.le⟩, hp⟩)
