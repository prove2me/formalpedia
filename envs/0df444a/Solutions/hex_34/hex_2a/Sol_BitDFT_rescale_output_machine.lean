-- Prove2me | solution 1 for BitDFT.rescale_output_machine
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-18T06:10:12.274383+00:00
-- url     : https://prove2.me/submissions/d10d6005-868c-4d33-ac44-76f08e801b85

import Theorems.hex_72.hex_a8.Thm_BitDFT_input_rewrite_machine
import Theorems.hex_47.hex_ea.Thm_BitDFT_multiplier_time_linear
import Theorems.hex_c4.hex_c1.Thm_BitDFT_vector_encoding_length
import Theorems.hex_d8.hex_0a.Thm_BitDFT_compose_keep_input
import Theorems.hex_40.hex_b5.Thm_BitDFT_fourier_output_scaler
set_option autoImplicit false
noncomputable section
open BitDFT

/-- Length of a self-delimiting natural: `2 * size n + 1 ≤ 2 * n + 1`. -/
private lemma encNat_length_le (n : ℕ) : (encNat n).length ≤ 2 * n + 1 := by
  have hs : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simp [encNat, IntMul.bin]
  omega

/-- The Fourier input at precision `q` has at most `12 n q` bits. -/
private lemma fourierInput_length_le {n : ℕ} (q : ℕ) (U : Fin n → ℤ × ℤ)
    (hn : 1 ≤ n) (hq : 1 ≤ q) : (fourierInput q U).length ≤ 12 * n * q := by
  have h1 := encNat_length_le n
  have h2 := encNat_length_le q
  have h3 := BitDFT.vector_encoding_length (q + 1) U
  simp only [fourierInput, List.length_append, h3]
  have : 1 ≤ n * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hn' : n ≤ n * q := Nat.le_mul_of_pos_right n hq
  have hq' : q ≤ n * q := Nat.le_mul_of_pos_left q hn
  have e : 2 * n * (q + 1 + 1) = 2 * (n * q) + 4 * n := by ring
  have e2 : 12 * n * q = 12 * (n * q) := by ring
  rw [e, e2]
  omega

/-- The linear term `n q` is dominated by the transfer cost. -/
private lemma nq_le_transferCost (M : IntMul.MultitapeTM) (T : ℕ → ℝ) (hM : Multiplier M T)
    (n q : ℕ) (hn : 1 ≤ n) (hq : 1 ≤ q) : ((n : ℝ) * q) ≤ transferCost T n q := by
  have hnq : 1 ≤ n * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hT1 := BitDFT.multiplier_time_linear M (n * q) (T (n * q)) (hM (n * q) hnq)
  have hT2 := BitDFT.multiplier_time_linear M q (T q) (hM q hq)
  have h1 : (0 : ℝ) ≤ T (n * q) := le_trans (by positivity) hT1
  have h2 : (0 : ℝ) ≤ T q := le_trans (by positivity) hT2
  unfold transferCost
  have : (0 : ℝ) ≤ (n : ℝ) * T q := mul_nonneg (by positivity) h2
  have : (0 : ℝ) ≤ (q : ℝ) * (IntMul.lg q : ℝ) ^ 2 := by positivity
  linarith

theorem solution
    (M : IntMul.MultitapeTM) (T : ℕ → ℝ) (hM : Multiplier M T)
    (A : IntMul.MultitapeTM) (C : ℝ) (hC : 0 < C) :
    ∃ B : IntMul.MultitapeTM, ∃ D : ℝ, 0 < D ∧
      ∀ n b : ℕ, 1 ≤ n → 1 ≤ b →
        ∀ U W : Fin n → ℤ × ℤ,
          vectorDisc (guardPrecision n b) U →
          vectorDisc (guardPrecision n b) W →
          Computes A (fourierInput (guardPrecision n b) U)
            (encVector (guardPrecision n b + 1) W)
            (C * transferCost T n (guardPrecision n b)) →
          Computes B (requestedInput b U)
            (encVector (guardPrecision n b + IntMul.lg n + 1)
              (fun k => ((n : ℤ) * (W k).1, (n : ℤ) * (W k).2)))
            (D * transferCost T n (guardPrecision n b)) := by
  obtain ⟨S, D, hD, hS⟩ := BitDFT.fourier_output_scaler M T hM
  obtain ⟨B₀, c, hc, hB₀⟩ := BitDFT.compose_keep_input A S
  obtain ⟨B, E, hE, hB⟩ :=
    BitDFT.input_rewrite_machine M T hM B₀ (c * (C + D + 13)) (by positivity)
  refine ⟨B, E, hE, ?_⟩
  intro n b hn hb U W _hU hW hA
  apply hB n b hn hb U
  set q := guardPrecision n b with hqdef
  have hq : 1 ≤ q := by rw [hqdef]; unfold guardPrecision; omega
  obtain ⟨t, ht, hhalt⟩ := hS n b hn hb U W hW
  obtain ⟨s, hs, hrun⟩ := hB₀ _ _ _ _ _ hA ⟨t, ht, hhalt⟩
  refine ⟨s, le_trans hs ?_, hrun⟩
  have hlen : ((fourierInput q U).length : ℝ) ≤ 12 * n * q := by
    exact_mod_cast fourierInput_length_le q U hn hq
  have hnq := nq_le_transferCost M T hM n q hn hq
  have hone : (1 : ℝ) ≤ (n : ℝ) * q := by
    have : (1 : ℕ) ≤ n * q := Nat.one_le_iff_ne_zero.mpr (by positivity)
    exact_mod_cast this
  have key : C * transferCost T n q + D * transferCost T n q +
      ((fourierInput q U).length : ℝ) + 1 ≤ (C + D + 13) * transferCost T n q := by
    nlinarith
  calc c * (C * transferCost T n q + D * transferCost T n q +
        ((fourierInput q U).length : ℝ) + 1)
      ≤ c * ((C + D + 13) * transferCost T n q) := by gcongr
    _ = c * (C + D + 13) * transferCost T n q := by ring
