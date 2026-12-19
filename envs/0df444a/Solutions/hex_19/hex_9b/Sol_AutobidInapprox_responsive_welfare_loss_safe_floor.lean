-- Prove2me | solution 1 for AutobidInapprox.responsive_welfare_loss_safe_floor
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:36:44.9795+00:00
-- url     : https://prove2.me/submissions/f0d92bf0-0ff4-4b83-a7f0-d3e098ae4f4e

import Mathlib
import Definitions.hex_06.hex_93.Def_AutobidInapprox_Responsive
import Definitions.hex_20.hex_f4.Def_AutobidInapprox_Objectives
import Theorems.hex_d3.hex_a5.Thm_AutobidInapprox_seq_welfare_loss_le_revenue_spread

noncomputable section
open Classical
open AutobidInapprox

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N]
    (I : Instance N S) (hv : ∀ i j, 0 ≤ I.val i j) (T : ℕ) (α β μ : ℝ)
    (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (h : I.IsResponsive T α β μ m x) (L : ℝ) (hL : 0 < L)
    (hfloor : ∀ i, L ≤ I.msafe μ i) :
    I.M * (I.optAllocWelfare - I.seqWelfare T x) ≤ (I.M - L) * I.seqRevenue T m x := by
  obtain ⟨hseq, hsafe, -⟩ := h
  have hκ : ∀ t ∈ Finset.Icc 1 T, ∀ i i', m t i ≤ (I.M / L) * m t i' := by
    intro t ht i i'
    obtain ⟨hm, -⟩ := hseq.2.1 t ht
    have h1 : L ≤ m t i' := le_trans (hfloor i') (hsafe i' t ht)
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    nlinarith [(hm i).2, (hm i).1]
  have key := seq_welfare_loss_le_revenue_spread I hv T hseq.1 m x hseq.2.1 (I.M / L) hκ
  have e1 : L * ((I.M / L) * (I.optAllocWelfare - I.seqWelfare T x))
      = I.M * (I.optAllocWelfare - I.seqWelfare T x) := by
    field_simp
  have e2 : L * ((I.M / L - 1) * I.seqRevenue T m x) = (I.M - L) * I.seqRevenue T m x := by
    field_simp
  rw [← e1, ← e2]
  exact mul_le_mul_of_nonneg_left key hL.le
