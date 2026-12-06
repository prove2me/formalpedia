-- Prove2me | Definitions.hex_f0.hex_ae.Def_RNotes_PartII_Chapter04_Entry_4_2_7_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_7_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:24:26.55695+00:00
-- url     : https://prove2.me/theorems/f0aeb53c-1b0d-5f99-a1d9-4fe79d676b82
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_7_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_7_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 31 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_7_WatsonLimit of the rnote repository at 10f18208.

import Definitions.hex_ef.hex_68.Def_RNotes_PartII_Chapter04_Entry_4_2_7_Watson
import Definitions.hex_3a.hex_a6.Def_RNotes_PartII_Chapter03_Entry_3_6_6_WatsonLimit
import Definitions.hex_56.hex_d9.Def_RNotes_PartII_Chapter03_Entry_3_6_4

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 4.2.7: endpoint algebra and Watson limit

The finite homogeneous identity is converted here into two cutoff sums.  The
cutoff coefficients are the same Euler-product ratios already controlled in
the proof of Entry 3.6.6; only the limiting summands change.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_7.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

noncomputable def endpointFourTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ N) (q ^ 2) k *
      Upstream.finiteQPoch q (q ^ 2) k /
    (Upstream.finiteQPochhammer (q ^ 2) k *
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k) *
    q ^ ((2 * N + 1) * k)

noncomputable def sourceInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * Upstream.finiteQPoch q (q ^ 2) k * q ^ (k ^ 2) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k)

noncomputable def finiteSourceTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k)) *
    sourceInfiniteTerm q k

theorem extendedFourTerm_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourTerm q 1 0 N k = endpointFourTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 :=
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hC : q * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero N (inv_ne_zero hQ0))
  have htri : Q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hQ0
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k = 1 := by
    simp [Upstream.finiteQPoch]
  unfold extendedFourTerm endpointFourTerm
  dsimp only
  rw [scaledInverseParameterDeformation_at_zero,
    scaledInverseParameterDeformation_at_zero]
  simp only [one_mul, mul_zero, neg_zero]
  rw [show Upstream.finiteQPoch (0 : ℂ) Q k = 1 by exact hzero]
  simp only [mul_one, one_mul]
  have hpower :
      (-1 : ℂ) ^ k * Q ^ k =
        (-(q * Q⁻¹ ^ N)) ^ k * q ^ ((2 * N + 1) * k) := by
    have hneg : -(q * Q⁻¹ ^ N) = (-1 : ℂ) * (q * Q⁻¹ ^ N) := by ring
    have hqexp : q ^ ((2 * N + 1) * k) = q ^ k * Q ^ (N * k) := by
      calc
        q ^ ((2 * N + 1) * k) = q ^ (k + 2 * (N * k)) := by
          congr 1
          ring
        _ = q ^ k * q ^ (2 * (N * k)) := by rw [pow_add]
        _ = q ^ k * Q ^ (N * k) := by
          rw [show q ^ (2 * (N * k)) = (q ^ 2) ^ (N * k) by
            rw [← pow_mul]]
    have hcancel : (Q⁻¹ ^ N) ^ k * Q ^ (N * k) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hQ0, one_pow]
    rw [hneg, mul_pow, mul_pow, hqexp]
    symm
    calc
      (-1 : ℂ) ^ k * (q ^ k * (Q⁻¹ ^ N) ^ k) *
          (q ^ k * Q ^ (N * k)) =
          (-1 : ℂ) ^ k * Q ^ k *
            ((Q⁻¹ ^ N) ^ k * Q ^ (N * k)) := by
        dsimp [Q]
        ring
      _ = (-1 : ℂ) ^ k * Q ^ k := by rw [hcancel, mul_one]
  have hratio :
      (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
          ((-(q * Q⁻¹ ^ N)) ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
        q ^ ((2 * N + 1) * k) := by
    have hnegC : (-(q * Q⁻¹ ^ N)) ^ k ≠ 0 :=
      pow_ne_zero k (neg_ne_zero.mpr hC)
    calc
      _ = (((-1 : ℂ) ^ k * Q ^ k) /
          (-(q * Q⁻¹ ^ N)) ^ k) := by
        field_simp [htri, hnegC]
      _ = _ := (div_eq_iff hnegC).2 (by
        simpa [mul_comm] using hpower)
  dsimp only [Q] at hhammer hnegQ hratio ⊢
  have hT :
      (-(q * (q ^ 2)⁻¹ ^ N)) ^ k * (q ^ 2) ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (by simpa [Q] using hC)))
      (by simpa [Q] using htri)
  have hclear := hratio
  field_simp [hT] at hclear
  have hclear' := congrArg (fun z : ℂ => z *
    (Upstream.finiteQPoch q (q ^ 2) k *
      Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ N) (q ^ 2) k)) hclear
  field_simp [hhammer, hnegQ, hT]
  convert hclear' using 1 <;> (try rfl) <;> ring

theorem endpointFourTerm_eq_finiteSourceTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm q N k = finiteSourceTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 :=
    RNotes.PartII.Chapter03.Entry_3_6_6.Watson.norm_sq_lt_one q hq
  have hNmK : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have hden : Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    mul_ne_zero hQNk hNmK
  have hterm := terminatingParameter_cleared Q hQ0 N k hk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hexponent :
      Q ^ Nat.choose k 2 * q ^ ((2 * N + 1) * k) /
          Q ^ (N * k) = q ^ (k ^ 2) := by
    have hsplit : q ^ ((2 * N + 1) * k) = q ^ k * Q ^ (N * k) := by
      calc
        q ^ ((2 * N + 1) * k) = q ^ (k + 2 * (N * k)) := by
          congr 1
          ring
        _ = q ^ k * q ^ (2 * (N * k)) := by rw [pow_add]
        _ = q ^ k * Q ^ (N * k) := by
          rw [show q ^ (2 * (N * k)) = (q ^ 2) ^ (N * k) by
            rw [← pow_mul]]
    have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
      RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    have htriangular : Q ^ Nat.choose k 2 * q ^ k = q ^ (k ^ 2) := by
      dsimp [Q]
      rw [show (q ^ 2) ^ Nat.choose k 2 =
          q ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
      rw [← pow_add, hchoose]
    rw [hsplit]
    calc
      Q ^ Nat.choose k 2 * (q ^ k * Q ^ (N * k)) / Q ^ (N * k) =
          Q ^ Nat.choose k 2 * q ^ k := by field_simp [hQNk]
      _ = q ^ (k ^ 2) := htriangular
  have hQhammerEq :
      Upstream.finiteQPoch Q Q k = Upstream.finiteQPochhammer Q k := by
    simpa only using RNotesQseries.qPoch_q_eq_qPochhammer Q k
  unfold endpointFourTerm finiteSourceTerm sourceInfiniteTerm
  rw [hsolve, ← hQhammerEq]
  have hQk := finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ := finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q
    (by simpa) hQ k
  have hqPoch := finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
  dsimp only [Q] at hQNk hNmK hQk hnegQ hqPoch hexponent ⊢
  field_simp [hQNk, hNmK, hQk, hnegQ, hqPoch]
  have hclear := (div_eq_iff hQNk).mp hexponent
  have hclear' := congrArg
    (fun z : ℂ => z * Upstream.finiteQPoch (q ^ 2) (q ^ 2) N) hclear
  simpa [mul_assoc, mul_left_comm, mul_comm] using hclear'

theorem extendedPrefactor_endpoint_eq
    (q : ℂ) (N : ℕ) :
    extendedPrefactor q 1 0 N =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch q (q ^ 2) N := by
  unfold extendedPrefactor
  simp [Upstream.finiteQPoch]

noncomputable def endpointEightPositiveTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  2 * ((-1 : ℂ) ^ k *
      Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ N) (q ^ 2) k *
      (q ^ 2) ^ (2 * Nat.choose k 2) * q ^ ((2 * N + 3) * k) /
    Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) k)

noncomputable def finiteThetaTerm
    (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N ^ 2 /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + k))) *
    q ^ (3 * k ^ 2)

@[simp] theorem extendedEightTerm_endpoint_zero
    (q : ℂ) (N : ℕ) :
    extendedEightTerm q 1 0 N 0 = 1 := by
  simp [extendedEightTerm, vwpContinuation,
    scaledInverseParameterDeformation, Upstream.finiteQPoch]

theorem extendedEightTerm_endpoint_succ_eq
    (q : ℂ) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedEightTerm q 1 0 N (k + 1) =
      endpointEightPositiveTerm q N (k + 1) := by
  let Q : ℂ := q ^ 2
  let m : ℕ := k + 1
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hQpoch : Upstream.finiteQPoch Q Q m ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ m
  have hQprev : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ : Upstream.finiteQPoch (-Q) Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ m
  have hnegQprev : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hqPoch : Upstream.finiteQPoch q Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ m
  have htailNorm : ‖Q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail : Upstream.finiteQPoch (Q ^ (N + 1)) Q m ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q htailNorm hQ m
  have hm : 0 < m := by
    dsimp [m]
    omega
  have hplus : 1 + Q ^ m ≠ 0 := by
    intro hzero
    have hpow : Q ^ m = -1 := eq_neg_of_add_eq_zero_right hzero
    have hnorm := congrArg norm hpow
    rw [norm_pow, norm_neg, norm_one] at hnorm
    have hlt := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.ne_of_gt hm)
    linarith
  have hminus : 1 - Q ^ m ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hlt := pow_lt_one₀ (norm_nonneg Q) hQ (Nat.ne_of_gt hm)
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_one] at hnorm
    linarith
  have hQsucc : Upstream.finiteQPoch Q Q m =
      Upstream.finiteQPoch Q Q k * (1 - Q ^ m) := by
    dsimp [m]
    rw [pow_succ]
    ring
  have hnegQsucc : Upstream.finiteQPoch (-Q) Q m =
      Upstream.finiteQPoch (-Q) Q k * (1 + Q ^ m) := by
    dsimp [m]
    rw [pow_succ]
    ring
  have hzeroPoch : Upstream.finiteQPoch (0 : ℂ) Q m = 1 := by
    simp [Upstream.finiteQPoch]
  have hfactor : 1 - Q ^ (2 * m) =
      (1 - Q ^ m) * (1 + Q ^ m) := by
    rw [show 2 * m = m * 2 by omega, pow_mul]
    ring
  unfold extendedEightTerm endpointEightPositiveTerm
  dsimp only [Q, m]
  rw [scaledInverseParameterDeformation_at_zero,
    finitePoch_neg_one_succ]
  simp only [one_mul, mul_zero]
  rw [hQsucc]
  simp only [neg_one_mul]
  rw [show Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) (k + 1) =
      Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k *
        (1 + (q ^ 2) ^ (k + 1)) by
      simpa only [Q, m] using hnegQsucc]
  simp only [vwpContinuation]
  simp only [one_mul, mul_zero]
  rw [show 1 - (q ^ 2) ^ (2 * (k + 1)) =
      (1 - (q ^ 2) ^ (k + 1)) * (1 + (q ^ 2) ^ (k + 1)) by
        simpa only [Q, m] using hfactor]
  rw [show Upstream.finiteQPoch (0 : ℂ) (q ^ 2) (k + 1) = 1 by
    simpa only [Q, m] using hzeroPoch]
  simp only [mul_one, one_mul]
  dsimp only [Q, m] at hQprev hnegQprev hqPoch htail hminus hplus ⊢
  field_simp [hQprev, hnegQprev, hqPoch, htail, hminus, hplus]
  ring_nf
  rw [show (-1 : ℂ) ^ (k * 2) = 1 by
    rw [show k * 2 = 2 * k by omega, pow_mul]
    norm_num]
  simp

theorem endpointEightPositiveTerm_eq_finiteThetaTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hkN : k ≤ N) :
    endpointEightPositiveTerm q N k = 2 * finiteThetaTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hPN : Upstream.finiteQPoch Q Q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ N
  have hPNmk : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hPNpk : Upstream.finiteQPoch Q Q (N + k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N + k)
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have htailNorm : ‖Q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail : Upstream.finiteQPoch (Q ^ (N + 1)) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q htailNorm hQ k
  have hterm := terminatingParameter_cleared Q hQ0 N k hkN
  have hden : Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    mul_ne_zero hQNk hPNmk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have htailEq :
      Upstream.finiteQPoch (Q ^ (N + 1)) Q k =
        Upstream.finiteQPoch Q Q (N + k) /
          Upstream.finiteQPoch Q Q N := by
    apply (eq_div_iff hPN).2
    have hadd := finiteQPoch_add Q Q N k
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hadd.symm
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hsplit :
      q ^ ((2 * N + 3) * k) = Q ^ (N * k) * q ^ (3 * k) := by
    calc
      q ^ ((2 * N + 3) * k) = q ^ (2 * (N * k) + 3 * k) := by
        congr 1
        ring
      _ = q ^ (2 * (N * k)) * q ^ (3 * k) := by rw [pow_add]
      _ = Q ^ (N * k) * q ^ (3 * k) := by
        rw [show q ^ (2 * (N * k)) = (q ^ 2) ^ (N * k) by
          rw [← pow_mul]]
  have hexponent :
      Q ^ Nat.choose k 2 * Q ^ (2 * Nat.choose k 2) *
          q ^ ((2 * N + 3) * k) / Q ^ (N * k) =
        q ^ (3 * k ^ 2) := by
    rw [hsplit]
    calc
      Q ^ Nat.choose k 2 * Q ^ (2 * Nat.choose k 2) *
          (Q ^ (N * k) * q ^ (3 * k)) / Q ^ (N * k) =
          Q ^ Nat.choose k 2 * Q ^ (2 * Nat.choose k 2) *
            q ^ (3 * k) := by
        field_simp [hQNk]
      _ = q ^ (3 * k ^ 2) := by
        have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
          RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
        dsimp [Q]
        rw [show (q ^ 2) ^ Nat.choose k 2 =
            q ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
        rw [show (q ^ 2) ^ (2 * Nat.choose k 2) =
            q ^ (4 * Nat.choose k 2) by rw [← pow_mul]; congr 1; omega]
        rw [← pow_add, ← pow_add]
        congr 1
        omega
  unfold endpointEightPositiveTerm finiteThetaTerm
  rw [hsolve, htailEq]
  dsimp only [Q] at hPN hPNmk hPNpk hQNk htail hexponent ⊢
  field_simp [hPN, hPNmk, hPNpk, hQNk, htail]
  rw [pow_two, hsign, one_mul]
  have hclear := (div_eq_iff hQNk).mp hexponent
  simpa [mul_assoc, mul_left_comm, mul_comm] using hclear

theorem extendedEightSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedEightSum q 1 0 N =
      1 + 2 * (∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1)) := by
  unfold extendedEightSum
  rw [Finset.sum_range_succ']
  simp only [extendedEightTerm_endpoint_zero]
  rw [add_comm _ 1, add_right_inj, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k + 1 ≤ N :=
    Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hk)
  rw [extendedEightTerm_endpoint_succ_eq q hq,
    endpointEightPositiveTerm_eq_finiteThetaTerm q hq0 hq N (k + 1) hkN]

theorem extendedFourSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedFourSum q 1 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k := by
  unfold extendedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedFourTerm_endpoint_eq q hq0 hq,
    endpointFourTerm_eq_finiteSourceTerm q hq0 hq N k hkN]

theorem finiteWatsonEndpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    1 + 2 * (∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1)) =
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
        Upstream.finiteQPoch q (q ^ 2) N) *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) := by
  rw [← extendedEightSum_endpoint_eq q hq0 hq,
    ← extendedFourSum_endpoint_eq q hq0 hq,
    ← extendedPrefactor_endpoint_eq q]
  exact extendedFiniteIdentity_endpoint q hq0 hq N

/-! ## Dominated convergence of the two cutoff sums -/

noncomputable def thetaPositiveTerm (q : ℂ) (m : ℕ) : ℂ :=
  q ^ (3 * (m + 1) ^ 2)

noncomputable def thetaCutoffTerm (q : ℂ) (N m : ℕ) : ℂ :=
  lambertCutoffCoeff q N m * thetaPositiveTerm q m

private theorem thetaPositiveTerm_eq_thetaNatTerm
    (q : ℂ) (m : ℕ) :
    thetaPositiveTerm q m =
      thetaNatTerm (q ^ 3) (q ^ 6) (m + 1) := by
  have hchoose : 2 * Nat.choose (m + 1) 2 + (m + 1) = (m + 1) ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq (m + 1)
  unfold thetaPositiveTerm thetaNatTerm
  rw [show (q ^ 3) ^ (m + 1) = q ^ (3 * (m + 1)) by rw [← pow_mul]]
  rw [show (q ^ 6) ^ Nat.choose (m + 1) 2 =
      q ^ (6 * Nat.choose (m + 1) 2) by rw [← pow_mul]]
  rw [← pow_add]
  congr 1
  omega

theorem thetaPositiveTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (thetaPositiveTerm q) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hbase := summable_thetaNatTerm (q ^ 3) (q ^ 6) hq6
  exact ((summable_nat_add_iff 1).2 hbase).congr fun m =>
    (thetaPositiveTerm_eq_thetaNatTerm q m).symm

theorem thetaCutoffTerm_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => thetaCutoffTerm q N m) atTop
      (nhds (thetaPositiveTerm q m)) := by
  simpa [thetaCutoffTerm] using
    (lambertCutoffCoeff_tendsto q hq m).mul_const (thetaPositiveTerm q m)

theorem thetaCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' m : ℕ, thetaCutoffTerm q N m) atTop
      (nhds (∑' m : ℕ, thetaPositiveTerm q m)) := by
  obtain ⟨C, hC0, hC⟩ := exists_lambertCutoffCoeff_norm_bound q hq
  have hbound : Summable
      (fun m : ℕ => C * ‖thetaPositiveTerm q m‖) :=
    (thetaPositiveTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun m => thetaCutoffTerm_tendsto q hq m)
  exact Eventually.of_forall fun N m => by
    rw [thetaCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N m)
      (norm_nonneg (thetaPositiveTerm q m))

theorem finiteThetaSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1)) =
      ∑' m : ℕ, thetaCutoffTerm q N m := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmN : m + 1 ≤ N :=
      Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    unfold finiteThetaTerm thetaCutoffTerm lambertCutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.eulerFinite thetaPositiveTerm
    rw [if_pos hmN]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m hm
    have hmN : ¬m + 1 ≤ N := by
      intro hle
      apply hm
      exact Finset.mem_range.mpr (by omega)
    simp [thetaCutoffTerm, lambertCutoffCoeff,
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff, hmN]

theorem finiteThetaSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        finiteThetaTerm q N (k + 1)) atTop
      (nhds (∑' m : ℕ, thetaPositiveTerm q m)) := by
  simpa only [finiteThetaSum_eq_cutoff_tsum] using
    thetaCutoffTerm_tsum_tendsto q hq

noncomputable def sourceCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff q N k * sourceInfiniteTerm q k

private theorem sourceQuadratic_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (k ^ 2) = thetaNatTerm q (q ^ 2) k := by
  have hchoose : 2 * Nat.choose k 2 + k = k ^ 2 :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  unfold thetaNatTerm
  rw [show (q ^ 2) ^ Nat.choose k 2 =
      q ^ (2 * Nat.choose k 2) by rw [← pow_mul]]
  rw [← pow_add]
  congr 1
  omega

theorem sourceInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (sourceInfiniteTerm q) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  obtain ⟨C₀, hC₀⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hQ
  have hQInf : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) (q ^ 2) hQ hQInf
  have hnegInf : qPochhammerInfinity (-(q ^ 2)) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-(q ^ 2)) (q ^ 2) (by simpa using hQ) hQ
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-(q ^ 2)) (q ^ 2) hQ hnegInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₁ 0)
  have hmajor : Summable
      (fun k : ℕ => (C₀ * C₁ * C₂) *
        ‖thetaNatTerm q (q ^ 2) k‖) :=
    (summable_thetaNatTerm q (q ^ 2) hQ).norm.mul_left (C₀ * C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourceQuadratic_eq_thetaNatTerm,
    div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul, norm_mul, norm_mul]
  rw [show ‖(-1 : ℂ) ^ k‖ = 1 by
    rw [norm_pow, norm_neg, norm_one, one_pow]]
  simp only [one_mul]
  calc
    ‖Upstream.finiteQPoch q (q ^ 2) k‖ *
          ‖thetaNatTerm q (q ^ 2) k‖ *
          (‖(Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k)⁻¹‖ *
            ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) k)⁻¹‖) =
        (‖Upstream.finiteQPoch q (q ^ 2) k‖ *
          ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) k)⁻¹‖ *
          ‖(Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k)⁻¹‖) *
            ‖thetaNatTerm q (q ^ 2) k‖ := by ring
    _ ≤ (C₀ * C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul (hC₀ k) (hC₁ k) (norm_nonneg _) hC₀0)
          (hC₂ k) (norm_nonneg _) (mul_nonneg hC₀0 hC₁0))
        (norm_nonneg _)

theorem sourceCutoffTerm_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => sourceCutoffTerm q N k) atTop
      (nhds (sourceInfiniteTerm q k)) := by
  simpa [sourceCutoffTerm] using
    (mockCutoffCoeff_tendsto q hq k).mul_const (sourceInfiniteTerm q k)

theorem sourceCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, sourceCutoffTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  obtain ⟨C, hC0, hC⟩ := exists_mockCutoffCoeff_norm_bound q hq
  have hbound : Summable
      (fun k : ℕ => C * ‖sourceInfiniteTerm q k‖) :=
    (sourceInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => sourceCutoffTerm_tendsto q hq k)
  exact Eventually.of_forall fun N k => by
    rw [sourceCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k)
      (norm_nonneg (sourceInfiniteTerm q k))

theorem finiteSourceSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) =
      ∑' k : ℕ, sourceCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold finiteSourceTerm sourceCutoffTerm mockCutoffCoeff
    rw [if_pos hkN]
    simp only [div_eq_mul_inv]
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [sourceCutoffTerm, mockCutoffCoeff, hkN]

theorem finiteSourceSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k)
      atTop (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  simpa only [finiteSourceSum_eq_cutoff_tsum] using
    sourceCutoffTerm_tsum_tendsto q hq

theorem watsonLimitIdentity
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    1 + 2 * (∑' m : ℕ, thetaPositiveTerm q m) =
      (qPochhammerInfinity (q ^ 2) (q ^ 2) /
        qPochhammerInfinity q (q ^ 2)) *
        (∑' k : ℕ, sourceInfiniteTerm q k) := by
  have hleft : Tendsto
      (fun N : ℕ => 1 + 2 *
        (∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1))) atTop
      (nhds (1 + 2 * (∑' m : ℕ, thetaPositiveTerm q m))) := by
    exact tendsto_const_nhds.add ((finiteThetaSum_tendsto q hq).const_mul 2)
  have hright : Tendsto
      (fun N : ℕ =>
        (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
          Upstream.finiteQPoch q (q ^ 2) N) *
          (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k)) atTop
      (nhds ((qPochhammerInfinity (q ^ 2) (q ^ 2) /
          qPochhammerInfinity q (q ^ 2)) *
        (∑' k : ℕ, sourceInfiniteTerm q k))) :=
    (specializedPrefactor_tendsto q hq).mul (finiteSourceSum_tendsto q hq)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N => (finiteWatsonEndpoint q hq0 hq N).symm

/-! ## Identification of the symmetric theta limit -/

theorem phi_cube_eq_theta_limit
    (q : ℂ) (hq : ‖q‖ < 1) :
    RNotes.PartII.Chapter03.Entry_3_6_4.phi (q ^ 3) =
      1 + 2 * (∑' m : ℕ, thetaPositiveTerm q m) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hpositive : Summable (thetaNatTerm (q ^ 3) (q ^ 6)) :=
    summable_thetaNatTerm (q ^ 3) (q ^ 6) hq6
  have hnegative : Summable
      (fun n : ℕ => thetaNatTerm (q ^ 3) (q ^ 6) (n + 1)) :=
    (summable_nat_add_iff 1).2 hpositive
  have hterms : ramanujanThetaTerm (q ^ 3) (q ^ 3) =
      Int.rec (motive := fun _ => ℂ)
        (thetaNatTerm (q ^ 3) (q ^ 6))
        (fun n => thetaNatTerm (q ^ 3) (q ^ 6) (n + 1)) := by
    funext z
    cases z with
    | ofNat n =>
        change ramanujanThetaTerm (q ^ 3) (q ^ 3) (n : ℤ) =
          thetaNatTerm (q ^ 3) (q ^ 6) n
        rw [ramanujanThetaTerm_natCast]
        rw [show q ^ 3 * q ^ 3 = q ^ 6 by ring]
    | negSucc n =>
        change ramanujanThetaTerm (q ^ 3) (q ^ 3) (Int.negSucc n) =
          thetaNatTerm (q ^ 3) (q ^ 6) (n + 1)
        rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
          ramanujanThetaTerm_neg_natCast]
        rw [show q ^ 3 * q ^ 3 = q ^ 6 by ring]
  have htail :
      (∑' n : ℕ, thetaNatTerm (q ^ 3) (q ^ 6) (n + 1)) =
        ∑' m : ℕ, thetaPositiveTerm q m := by
    apply tsum_congr
    intro m
    exact (thetaPositiveTerm_eq_thetaNatTerm q m).symm
  unfold RNotes.PartII.Chapter03.Entry_3_6_4.phi ramanujanTheta
  rw [hterms, tsum_int_rec hpositive hnegative,
    hpositive.tsum_eq_zero_add, htail]
  norm_num [thetaNatTerm]
  ring

end RNotes.PartII.Chapter04.Entry_4_2_7.Watson


