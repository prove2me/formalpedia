-- Prove2me | solution 1 for AutobidInapprox.seq_opt_slack_limit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T05:17:08.618433+00:00
-- url     : https://prove2.me/submissions/ed404966-6e2c-4cf7-bf4d-7dc0a045b816

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_ea.hex_9e.Thm_AutobidInapprox_seq_optima_attained
import Theorems.hex_36.hex_85.Thm_AutobidInapprox_seq_small_slack

noncomputable section
open Classical Filter Topology
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) :
    Tendsto (fun β : ℝ => sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x})
        (𝓝[≥] 0) (𝓝 (sSup {r | ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ r = I.seqRevenue T m x})) ∧
      Tendsto (fun β : ℝ => sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x})
        (𝓝[≥] 0) (𝓝 (sSup {w | ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ w = I.seqWelfare T x})) := by
  have mono : ∀ β, 0 ≤ β → ∀ m x, I.IsSecondPriceSeq T 0 m x → I.IsSecondPriceSeq T β m x := by
    rintro β hβ m x ⟨h1, hA, hR⟩
    exact ⟨h1, hA, fun i => by have := hR i; linarith⟩
  have hge0 : ∀ᶠ β in 𝓝[≥] (0 : ℝ), 0 ≤ β := self_mem_nhdsWithin
  have hsmall : ∀ δ > 0, ∀ᶠ β in 𝓝[≥] (0 : ℝ), β ≤ δ := fun δ hδ =>
    nhdsWithin_le_nhds (Iic_mem_nhds hδ)
  constructor
  · obtain ⟨m0, x0, h0, hmax0⟩ := (seq_optima_attained I hV hNR T hT 0 le_rfl).1
    have hE : sSup {r | ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ r = I.seqRevenue T m x} =
        I.seqRevenue T m0 x0 :=
      IsGreatest.csSup_eq ⟨⟨m0, x0, h0, rfl⟩, by rintro _ ⟨m, x, h, rfl⟩; exact hmax0 m x h⟩
    have hbdd : ∀ β, 0 ≤ β →
        BddAbove {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} := by
      intro β hβ
      obtain ⟨m1, x1, _, hmax1⟩ := (seq_optima_attained I hV hNR T hT β hβ).1
      exact ⟨_, by rintro _ ⟨m, x, h, rfl⟩; exact hmax1 m x h⟩
    rw [hE]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [hge0] with β hβ
      exact lt_of_lt_of_le ha (le_csSup (hbdd β hβ) ⟨m0, x0, mono β hβ m0 x0 h0, rfl⟩)
    · obtain ⟨δ, hδ, hsl⟩ := seq_small_slack I hV hNR T hT ((b - I.seqRevenue T m0 x0) / 2)
        (by linarith)
      filter_upwards [hge0, hsmall δ hδ] with β hβ0 hβδ
      have hle : sSup {r | ∃ m x, I.IsSecondPriceSeq T β m x ∧ r = I.seqRevenue T m x} ≤
          I.seqRevenue T m0 x0 + (b - I.seqRevenue T m0 x0) / 2 := by
        refine csSup_le ⟨_, m0, x0, mono β hβ0 m0 x0 h0, rfl⟩ ?_
        rintro _ ⟨m, x, h, rfl⟩
        obtain ⟨⟨m', x', h', hle'⟩, _⟩ := hsl β hβδ m x h
        have := hmax0 m' x' h'
        linarith
      linarith
  · obtain ⟨m0, x0, h0, hmax0⟩ := (seq_optima_attained I hV hNR T hT 0 le_rfl).2.2.1
    have hE : sSup {w | ∃ m x, I.IsSecondPriceSeq T 0 m x ∧ w = I.seqWelfare T x} =
        I.seqWelfare T x0 :=
      IsGreatest.csSup_eq ⟨⟨m0, x0, h0, rfl⟩, by rintro _ ⟨m, x, h, rfl⟩; exact hmax0 m x h⟩
    have hbdd : ∀ β, 0 ≤ β →
        BddAbove {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} := by
      intro β hβ
      obtain ⟨m1, x1, _, hmax1⟩ := (seq_optima_attained I hV hNR T hT β hβ).2.2.1
      exact ⟨_, by rintro _ ⟨m, x, h, rfl⟩; exact hmax1 m x h⟩
    rw [hE]
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · filter_upwards [hge0] with β hβ
      exact lt_of_lt_of_le ha (le_csSup (hbdd β hβ) ⟨m0, x0, mono β hβ m0 x0 h0, rfl⟩)
    · obtain ⟨δ, hδ, hsl⟩ := seq_small_slack I hV hNR T hT ((b - I.seqWelfare T x0) / 2)
        (by linarith)
      filter_upwards [hge0, hsmall δ hδ] with β hβ0 hβδ
      have hle : sSup {w | ∃ m x, I.IsSecondPriceSeq T β m x ∧ w = I.seqWelfare T x} ≤
          I.seqWelfare T x0 + (b - I.seqWelfare T x0) / 2 := by
        refine csSup_le ⟨_, m0, x0, mono β hβ0 m0 x0 h0, rfl⟩ ?_
        rintro _ ⟨m, x, h, rfl⟩
        obtain ⟨_, ⟨m', x', h', hle'⟩⟩ := hsl β hβδ m x h
        have := hmax0 m' x' h'
        linarith
      linarith
