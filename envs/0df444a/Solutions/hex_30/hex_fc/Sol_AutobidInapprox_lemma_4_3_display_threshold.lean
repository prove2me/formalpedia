-- Prove2me | solution 1 for AutobidInapprox.lemma_4_3_display_threshold
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:51:21.636827+00:00
-- url     : https://prove2.me/submissions/ed77eaa5-f5b7-48b4-8577-e5da686046a2

import Mathlib
import Definitions.hex_36.hex_58.Def_AutobidInapprox_Gadgets
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_ef.hex_8b.Thm_AutobidInapprox_lemma_4_3

noncomputable section
open Classical
open AutobidInapprox

theorem solution {L : Type} [Fintype L] (hL : 2 ≤ Fintype.card L)
    (η M K : ℝ) (hη : 0 < η) (hM : 1 ≤ M) (hK : 0 < K)
    (T : ℕ) (β : ℝ) (m : ℕ → L → ℝ) (x : ℕ → L → Option L → ℝ)
    (hseq : (labelGadget L η M K).IsSecondPriceSeq T β m x) (lam : ℝ)
    (hlam : (Fintype.card L : ℝ) < lam * (Fintype.card L - 1)) (hβ : β ≤ η * M) :
    (T : ℝ) * (1 - 2 * Fintype.card L / (lam * (Fintype.card L - 1))) ≤
      (((Finset.Icc 1 T).filter
        (fun t => secondHighest (m t) ≤ lam * M * (Fintype.card L - 1) / K + 1)).card : ℝ) := by
  set n : ℝ := (Fintype.card L : ℝ) with hn
  have hn2 : (2 : ℝ) ≤ n := by rw [hn]; exact_mod_cast hL
  have hn0 : 0 < n := by linarith
  have hn1 : 0 < n - 1 := by linarith
  set lam' := lam * (n - 1) / n with hlam'
  have hl1 : 1 < lam' := by rw [hlam', lt_div_iff₀ hn0]; linarith
  have hlpos : 0 < lam := by
    by_contra hc; push_neg at hc
    have : lam * (n - 1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hn1.le
    linarith
  have h := lemma_4_3 η M K hη hM hK T β m x hseq lam' hl1 hβ
  have hthr : lam' * M * n / K + 1 = lam * M * (n - 1) / K + 1 := by
    rw [hlam']; field_simp
  have hcnt : (T : ℝ) * (lam' - 2) / lam' = (T : ℝ) * (1 - 2 * n / (lam * (n - 1))) := by
    rw [hlam']; field_simp
  rw [← hcnt]
  have hfilt : ((Finset.Icc 1 T).filter
      (fun t => secondHighest (m t) ≤ lam' * M * n / K + 1)) =
      ((Finset.Icc 1 T).filter
      (fun t => secondHighest (m t) ≤ lam * M * (n - 1) / K + 1)) := by
    rw [hthr]
  rw [← hfilt]
  exact h
