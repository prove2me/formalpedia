-- Prove2me | Definitions.hex_c4.hex_47.Def_RNotes_PartII_Chapter04_Entry_4_2_12_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_12_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:47:29.948196+00:00
-- url     : https://prove2.me/theorems/c447bb81-eea1-53fb-a30a-e0c45bc3176a
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_12_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_12_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 33 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_12_WatsonLimit of the rnote repository at ff7e780a.

import Definitions.hex_b5.hex_4a.Def_RNotes_PartII_Chapter04_Entry_4_2_12_Watson
import Definitions.hex_a4.hex_8d.Def_RNotes_PartII_Chapter04_Entry_4_2_8_WatsonLimit

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.12: endpoint algebra and Watson limit

At `alpha = q`, the very-well-poised factor cancels the quotient of the two
odd finite products.  The resulting terminating identity has a triangular
kernel on one side and the source summand on the other.  Both finite cutoffs
are then removed by dominated convergence.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_12.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

noncomputable def sourceInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q k * q ^ (k ^ 2 + k) /
    (Upstream.finiteQPoch q q k *
      Upstream.finiteQPoch q (q ^ 2) (k + 1))

noncomputable def finiteSourceTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch q q N /
      Upstream.finiteQPoch q q (N - k)) * sourceInfiniteTerm q k

noncomputable def thetaInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  q ^ (3 * RNotesQseries.triangular k)

noncomputable def finiteThetaTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch q q N * Upstream.finiteQPoch q q (N + 1) /
      (Upstream.finiteQPoch q q (N - k) *
        Upstream.finiteQPoch q q (N + k + 1))) * thetaInfiniteTerm q k

noncomputable def endpointFourTerm (q : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      (((-1 : ℂ) ^ k * q ^ Nat.choose k 2) ^ 2) *
      Upstream.finiteQPoch (-q) q k /
    (Upstream.finiteQPoch q q k *
      Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
      ((-(q⁻¹ ^ N / q)) ^ k * q ^ Nat.choose k 2)) * q ^ k

theorem oddPoch_succ (q : ℂ) (k : ℕ) :
    Upstream.finiteQPoch q (q ^ 2) (k + 1) =
      (1 - q) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) k := by
  convert RNotes.PartII.Chapter02.Entry_2_2_1.finitePochhammer_succ_eq_initial_mul_shift
    q (q ^ 2) k using 1 <;> (try rfl) <;> ring

theorem extendedFourTerm_endpoint_eq
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N k : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourTerm
      q r q 0 N k = endpointFourTerm q N k := by
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hhammer := finiteEulerPochhammer_ne_zero q hq k
  have hodd := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ 3) (q ^ 2) hq3 hq2 k
  have hC : q⁻¹ ^ N / q ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hq0
  have hdeform : (-(q⁻¹ ^ N / q)) ^ k * q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)
  obtain ⟨hqr, hqnr⟩ := root_lower_parameters q r hr hr0
  have hpair := RNotes.PartII.Chapter01.Entry_1_4_6.finitePoch_mul_neg
    (q * r) q k
  have hpair' :
      Upstream.finiteQPoch (q * r) q k *
          Upstream.finiteQPoch (-(q * r)) q k =
        Upstream.finiteQPoch (q ^ 3) (q ^ 2) k := by
    rw [show (q * r) ^ 2 = q ^ 3 by rw [mul_pow, hr]; ring] at hpair
    exact hpair
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourTerm
    endpointFourTerm
  rw [scaledInverseParameterDeformation_at_zero]
  rw [show (0 : ℂ) ^ 2 = 0 by norm_num,
    scaledInverseParameterDeformation_at_zero]
  rw [hqr, hqnr]
  have hhammerEq : Upstream.finiteQPochhammer q k =
      Upstream.finiteQPoch q q k := by
    simpa only using (RNotesQseries.qPoch_q_eq_qPochhammer q k).symm
  have hdenEq :
      Upstream.finiteQPochhammer q k * Upstream.finiteQPoch (q * r) q k *
          Upstream.finiteQPoch (-(q * r)) q k *
          ((-(q⁻¹ ^ N / q)) ^ k * q ^ Nat.choose k 2) =
        Upstream.finiteQPoch q q k *
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
          ((-(q⁻¹ ^ N / q)) ^ k * q ^ Nat.choose k 2) := by
    rw [hhammerEq]
    calc
      Upstream.finiteQPoch q q k * Upstream.finiteQPoch (q * r) q k *
            Upstream.finiteQPoch (-(q * r)) q k *
            ((-(q⁻¹ ^ N / q)) ^ k * q ^ Nat.choose k 2) =
          Upstream.finiteQPoch q q k *
            (Upstream.finiteQPoch (q * r) q k *
              Upstream.finiteQPoch (-(q * r)) q k) *
            ((-(q⁻¹ ^ N / q)) ^ k * q ^ Nat.choose k 2) := by ring
      _ = _ := by rw [hpair']
  rw [hdenEq]

theorem endpointFourTerm_eq_scaled_finiteSourceTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm q N k = (1 - q) * finiteSourceTerm q N k := by
  have hPNk := finiteEulerPochhammer_ne_zero q hq (N - k)
  have hPN := finiteEulerPochhammer_ne_zero q hq N
  have hPk := finiteEulerPochhammer_ne_zero q hq k
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hodd := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2 (k + 1)
  have hoddTail := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ 3) (q ^ 2) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hq2 k
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero _ hq0
  have hterm := terminatingParameter_cleared q hq0 N k hk
  have hden : q ^ (N * k) * Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    mul_ne_zero hqNk hPNk
  have hsolve : Upstream.finiteQPoch (q⁻¹ ^ N) q k =
      ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
        Upstream.finiteQPoch q q N) /
        (q ^ (N * k) * Upstream.finiteQPoch q q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hC : q⁻¹ ^ N / q ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hq0
  have hraw : (-(q⁻¹ ^ N / q)) ^ k * q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)
  have hcancel :
      q ^ (N * k) * (-(q⁻¹ ^ N / q)) ^ k =
        (-1 : ℂ) ^ k * q⁻¹ ^ k := by
    rw [show -(q⁻¹ ^ N / q) = (-1 : ℂ) * q⁻¹ ^ N * q⁻¹ by
      field_simp [hq0],
      mul_pow, mul_pow, ← pow_mul]
    have hinv : q⁻¹ ^ (N * k) * q ^ (N * k) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq0, one_pow]
    calc
      q ^ (N * k) * ((-1 : ℂ) ^ k * q⁻¹ ^ (N * k) * q⁻¹ ^ k) =
          (-1 : ℂ) ^ k * (q⁻¹ ^ (N * k) * q ^ (N * k)) * q⁻¹ ^ k := by
        ring
      _ = (-1 : ℂ) ^ k * q⁻¹ ^ k := by rw [hinv, mul_one]
  have hpower : q ^ (k ^ 2 + k) =
      q ^ (2 * Nat.choose k 2) * q ^ (2 * k) := by
    rw [← pow_add]
    congr 1
    have hsquare := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    omega
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num [show k * 2 = 2 * k by omega]
  rw [endpointFourTerm, finiteSourceTerm, sourceInfiniteTerm, hsolve,
    oddPoch_succ]
  field_simp [hPNk, hPN, hPk, hodd, hoddTail, hqNk, hraw,
    one_sub_ne_zero q hq]
  have hC' : (1 / q) ^ N / q ≠ 0 := by
    simpa only [one_div] using hC
  have hcancel' :
      q ^ (N * k) * (-((1 / q) ^ N / q)) ^ k =
        (-1 : ℂ) ^ k * (1 / q) ^ k := by
    simpa only [one_div] using hcancel
  apply (div_eq_iff (pow_ne_zero k (neg_ne_zero.mpr hC'))).2
  rw [show q ^ (N * k) * Upstream.finiteQPoch (-q) q k *
      q ^ (k ^ 2 + k) * (-((1 / q) ^ N / q)) ^ k =
      Upstream.finiteQPoch (-q) q k * q ^ (k ^ 2 + k) *
        (q ^ (N * k) * (-((1 / q) ^ N / q)) ^ k) by ring,
    hcancel']
  rw [show ((-1 : ℂ) ^ k) ^ 3 = (-1 : ℂ) ^ k by
    calc
      ((-1 : ℂ) ^ k) ^ 3 = ((-1 : ℂ) ^ k) ^ 2 * (-1 : ℂ) ^ k := by ring
      _ = (-1 : ℂ) ^ k := by rw [hsign, one_mul]]
  field_simp [hq0]
  rw [hpower]
  have hpowcancel : q ^ (k * 2) * q⁻¹ ^ k = q ^ k := by
    rw [show q ^ (k * 2) = q ^ k * q ^ k by
      rw [← pow_add]
      congr 1
      omega]
    calc
      q ^ k * q ^ k * q⁻¹ ^ k = q ^ k * (q ^ k * q⁻¹ ^ k) := by ring
      _ = q ^ k := by rw [← mul_pow, mul_inv_cancel₀ hq0, one_pow, mul_one]
  calc
    (q ^ Nat.choose k 2) ^ 2 * Upstream.finiteQPoch (-q) q k * q ^ k =
        q ^ (2 * Nat.choose k 2) * Upstream.finiteQPoch (-q) q k * q ^ k := by
      rw [show (q ^ Nat.choose k 2) ^ 2 =
        q ^ (2 * Nat.choose k 2) by
          rw [← pow_mul]
          congr 1
          omega]
    _ = q ^ (2 * Nat.choose k 2) * Upstream.finiteQPoch (-q) q k *
        (q ^ (k * 2) * q⁻¹ ^ k) := by rw [hpowcancel]
    _ = Upstream.finiteQPoch (-q) q k *
        (q ^ (2 * Nat.choose k 2) * q ^ (2 * k)) * (1 / q) ^ k := by
      simp only [one_div]
      ring

theorem extendedFourSum_endpoint_eq
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    extendedFourSum q r 0 N =
      (1 - q) * ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k := by
  unfold extendedFourSum
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedFourSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedFourTerm_endpoint_eq q r hq0 hq hr,
    endpointFourTerm_eq_scaled_finiteSourceTerm q hq0 hq N k hkN]

theorem extendedPrefactor_endpoint_eq (q : ℂ) (N : ℕ) :
    extendedPrefactor q 0 N = Upstream.finiteQPoch (q ^ 2) q N := by
  unfold extendedPrefactor
  simp [RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedPrefactor,
    Upstream.finiteQPoch, show q * q = q ^ 2 by ring]

theorem scaledPrefactor_endpoint_eq (q : ℂ) (N : ℕ) :
    extendedPrefactor q 0 N * (1 - q) =
      Upstream.finiteQPoch q q (N + 1) := by
  rw [extendedPrefactor_endpoint_eq]
  have hshift := finiteQPoch_parameter_shift q q N
  rw [show q * q = q ^ 2 by ring] at hshift
  rw [show Upstream.finiteQPoch q q (N + 1) =
      Upstream.finiteQPoch q q N * (1 - q * q ^ N) by
    exact Upstream.finiteQPoch_succ q q N]
  calc
    Upstream.finiteQPoch (q ^ 2) q N * (1 - q) =
        (1 - q) * Upstream.finiteQPoch (q ^ 2) q N := by ring
    _ = (1 - q * q ^ N) * Upstream.finiteQPoch q q N := hshift
    _ = Upstream.finiteQPoch q q N * (1 - q * q ^ N) := by ring

noncomputable def endpointEightTerm (q : ℂ) (N k : ℕ) : ℂ :=
  vwpContinuation q q k *
    ((Upstream.finiteQPoch q (q ^ 2) k *
        (((-1 : ℂ) ^ k * q ^ Nat.choose k 2) ^ 2) *
        Upstream.finiteQPoch (q⁻¹ ^ N) q k) /
      (Upstream.finiteQPoch q q k *
        Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
        Upstream.finiteQPoch (q ^ (N + 2)) q k)) *
    (-q ^ (N + 3)) ^ k

theorem oddPoch_cancellation (q : ℂ) (k : ℕ) :
    (1 - q ^ (2 * k + 1)) * Upstream.finiteQPoch q (q ^ 2) k =
      (1 - q) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) k := by
  have hsucc := Upstream.finiteQPoch_succ q (q ^ 2) k
  have hsplit := oddPoch_succ q k
  rw [hsucc] at hsplit
  have hpower : q * (q ^ 2) ^ k = q ^ (2 * k + 1) := by
    rw [show (q ^ 2) ^ k = q ^ (2 * k) by rw [← pow_mul]]
    calc
      q * q ^ (2 * k) = q ^ 1 * q ^ (2 * k) := by rw [pow_one]
      _ = q ^ (1 + 2 * k) := by rw [pow_add]
      _ = q ^ (2 * k + 1) := by congr 1 <;> omega
  simpa [hpower, mul_comm] using hsplit

theorem extendedEightTerm_endpoint_eq
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N k : ℕ) :
    RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightTerm
      q r q 0 N k = endpointEightTerm q N k := by
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have hnumPair := RNotes.PartII.Chapter04.Entry_4_2_8.Watson.root_pair q r hr k
  obtain ⟨hqr, hqnr⟩ := root_lower_parameters q r hr hr0
  have hdenPair := RNotes.PartII.Chapter01.Entry_1_4_6.finitePoch_mul_neg
    (q * r) q k
  have hdenPair' :
      Upstream.finiteQPoch (q * r) q k *
          Upstream.finiteQPoch (-(q * r)) q k =
        Upstream.finiteQPoch (q ^ 3) (q ^ 2) k := by
    rw [show (q * r) ^ 2 = q ^ 3 by rw [mul_pow, hr]; ring] at hdenPair
    exact hdenPair
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightTerm
    endpointEightTerm
  rw [scaledInverseParameterDeformation_at_zero]
  simp only [mul_zero]
  rw [show Upstream.finiteQPoch (0 : ℂ) q k = 1 by
    simp [Upstream.finiteQPoch]]
  simp only [one_pow, mul_one]
  rw [hqr, hqnr, hnumPair]
  have hdenEq :
      Upstream.finiteQPoch q q k * Upstream.finiteQPoch (q * r) q k *
          Upstream.finiteQPoch (-(q * r)) q k *
          Upstream.finiteQPoch (q * q ^ (N + 1)) q k =
        Upstream.finiteQPoch q q k *
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
          Upstream.finiteQPoch (q ^ (N + 2)) q k := by
    rw [show Upstream.finiteQPoch q q k * Upstream.finiteQPoch (q * r) q k *
        Upstream.finiteQPoch (-(q * r)) q k *
        Upstream.finiteQPoch (q * q ^ (N + 1)) q k =
      Upstream.finiteQPoch q q k *
        (Upstream.finiteQPoch (q * r) q k *
          Upstream.finiteQPoch (-(q * r)) q k) *
        Upstream.finiteQPoch (q * q ^ (N + 1)) q k by ring,
      hdenPair']
    congr 2
    rw [show q * q ^ (N + 1) = q ^ (N + 2) by
      rw [show N + 2 = (N + 1) + 1 by omega, pow_succ]
      ring]
  rw [hdenEq]
  congr 2
  congr 1
  ring

theorem endpointEightTerm_eq_finiteThetaTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointEightTerm q N k = finiteThetaTerm q N k := by
  have h1q := one_sub_ne_zero q hq
  have hPN := finiteEulerPochhammer_ne_zero q hq N
  have hPN1 := finiteEulerPochhammer_ne_zero q hq (N + 1)
  have hPNk := finiteEulerPochhammer_ne_zero q hq (N - k)
  have hPNpk1 := finiteEulerPochhammer_ne_zero q hq (N + k + 1)
  have hPk := finiteEulerPochhammer_ne_zero q hq k
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hodd := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2 k
  have hoddTail := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ 3) (q ^ 2) (by
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)) hq2 k
  have htailNorm : ‖q ^ (N + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have htail := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ (N + 2)) q htailNorm hq k
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero _ hq0
  have hterm := terminatingParameter_cleared q hq0 N k hk
  have hden : q ^ (N * k) * Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    mul_ne_zero hqNk hPNk
  have hsolve : Upstream.finiteQPoch (q⁻¹ ^ N) q k =
      ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
        Upstream.finiteQPoch q q N) /
        (q ^ (N * k) * Upstream.finiteQPoch q q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have htailEq : Upstream.finiteQPoch (q ^ (N + 2)) q k =
      Upstream.finiteQPoch q q (N + k + 1) /
        Upstream.finiteQPoch q q (N + 1) := by
    apply (eq_div_iff hPN1).2
    have hadd := finiteQPoch_add q q (N + 1) k
    convert hadd.symm using 1 <;> (try rfl) <;> ring_nf
  have hvwp := vwpContinuation_eq_standard q q h1q k
  have hcancelOdd := oddPoch_cancellation q k
  have hsign : ((-1 : ℂ) ^ k) ^ 2 = 1 := by
    rw [← pow_mul]
    norm_num [show k * 2 = 2 * k by omega]
  have hargument : (-q ^ (N + 3)) ^ k =
      (-1 : ℂ) ^ k * q ^ (N * k) * q ^ (3 * k) := by
    rw [show -q ^ (N + 3) = (-1 : ℂ) * q ^ (N + 3) by ring,
      mul_pow, ← pow_mul]
    rw [show (N + 3) * k = N * k + 3 * k by ring, pow_add]
    ring
  have hexponent :
      q ^ Nat.choose k 2 * q ^ (2 * Nat.choose k 2) * q ^ (3 * k) =
        thetaInfiniteTerm q k := by
    unfold thetaInfiniteTerm
    rw [← pow_add, ← pow_add]
    congr 1
    rw [RNotesQseries.triangular,
      RNotes.forward_triangular_eq_choose_add]
    omega
  unfold endpointEightTerm finiteThetaTerm
  rw [hvwp, hsolve, htailEq, hargument]
  field_simp [h1q, hPN, hPN1, hPNk, hPNpk1, hPk, hodd, hoddTail,
    htail, hqNk]
  have hlead : q * q ^ (2 * k) = q ^ (2 * k + 1) := by
    calc
      q * q ^ (2 * k) = q ^ 1 * q ^ (2 * k) := by rw [pow_one]
      _ = q ^ (1 + 2 * k) := by rw [pow_add]
      _ = q ^ (2 * k + 1) := by congr 1 <;> omega
  have hsign4 : ((-1 : ℂ) ^ k) ^ 4 = 1 := by
    rw [← pow_mul]
    norm_num
  have hchooseCube : (q ^ Nat.choose k 2) ^ 3 =
      q ^ Nat.choose k 2 * q ^ (2 * Nat.choose k 2) := by
    rw [← pow_mul, ← pow_add]
    congr 1
    omega
  rw [hlead, hsign4, mul_one, hchooseCube, hcancelOdd]
  rw [← hexponent]
  ring

theorem extendedEightSum_endpoint_eq
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    extendedEightSum q r 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k := by
  unfold extendedEightSum
  unfold RNotes.PartII.Chapter04.Entry_4_2_8.Watson.extendedEightSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedEightTerm_endpoint_eq q r hq0 hq hr,
    endpointEightTerm_eq_finiteThetaTerm q hq0 hq N k hkN]

theorem finiteWatsonEndpoint
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) =
      Upstream.finiteQPoch q q (N + 1) *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) := by
  rw [← extendedEightSum_endpoint_eq q r hq0 hq hr]
  have hfinite := extendedFiniteIdentity_endpoint q r hq0 hq hr N
  rw [extendedFourSum_endpoint_eq q r hq0 hq hr, ← mul_assoc,
    scaledPrefactor_endpoint_eq] at hfinite
  exact hfinite

/-! ## Dominated convergence of the finite identity -/

noncomputable def futureCutoffCoeff (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    Upstream.finiteQPoch q q (N + 1) /
      Upstream.finiteQPoch q q (N + k + 1)
  else 0

theorem futureCutoffCoeff_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => futureCutoffCoeff q N k) atTop (nhds 1) := by
  have hP := tendsto_finiteQPoch_atTop q q hq
  have hnum := hP.comp (tendsto_add_atTop_nat 1)
  have hden := hP.comp (tendsto_add_atTop_nat (k + 1))
  have hInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hquot : Tendsto
      (fun N : ℕ => Upstream.finiteQPoch q q (N + 1) /
        Upstream.finiteQPoch q q (N + (k + 1))) atTop (nhds 1) := by
    have h := hnum.div hden hInf
    rw [div_self hInf] at h
    first | (have hsimpa_aux := h; simp only [Function.comp_apply, Pi.div_apply] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp only [Function.comp_apply, Pi.div_apply] at hsimpa_aux ⊢; exact hsimpa_aux) | exact h | (delta Function.comp_apply; simpa only [Function.comp_apply, Pi.div_apply] using h) | (delta Pi.div_apply; simpa only [Function.comp_apply, Pi.div_apply] using h) | simpa only [Function.comp_apply, Pi.div_apply] using h
  apply hquot.congr'
  filter_upwards [eventually_ge_atTop k] with N hkN
  simp [futureCutoffCoeff, hkN, add_assoc]

theorem exists_futureCutoffCoeff_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖futureCutoffCoeff q N k‖ ≤ C := by
  obtain ⟨C₀, hC₀⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
  have hInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C₁, hC₁⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  refine ⟨C₀ * C₁, mul_nonneg hC₀0 hC₁0, ?_⟩
  intro N k
  by_cases hk : k ≤ N
  · rw [futureCutoffCoeff, if_pos hk, div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hC₀ (N + 1)) (hC₁ (N + k + 1))
      (norm_nonneg _) hC₀0
  · simp [futureCutoffCoeff, hk, mul_nonneg hC₀0 hC₁0]

noncomputable def sourceCutoffTerm (q r : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff r N k * sourceInfiniteTerm q k

private theorem sourcePower_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (k ^ 2 + k) = thetaNatTerm (q ^ 2) (q ^ 2) k := by
  unfold thetaNatTerm
  rw [show (q ^ 2) ^ k = q ^ (2 * k) by rw [← pow_mul],
    show (q ^ 2) ^ Nat.choose k 2 = q ^ (2 * Nat.choose k 2) by
      rw [← pow_mul],
    ← pow_add]
  congr 1
  have hsquare := RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  omega

theorem sourceInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) : Summable (sourceInfiniteTerm q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₀, hC₀⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C₁, hC₁⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq hqInf
  have hoddInf : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  obtain ⟨C₂, hC₂⟩ :=
    RNotes.PartII.Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q (q ^ 2) hq2 hoddInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  have hmajor : Summable (fun k : ℕ => (C₀ * C₁ * C₂) *
      ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖) :=
    (summable_thetaNatTerm (q ^ 2) (q ^ 2) hq2).norm.mul_left
      (C₀ * C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourcePower_eq_thetaNatTerm,
    div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul, norm_mul]
  calc
    ‖Upstream.finiteQPoch (-q) q k‖ *
          ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ *
          (‖(Upstream.finiteQPoch q (q ^ 2) (k + 1))⁻¹‖ *
            ‖(Upstream.finiteQPoch q q k)⁻¹‖) =
        (‖Upstream.finiteQPoch (-q) q k‖ *
          ‖(Upstream.finiteQPoch q q k)⁻¹‖ *
          ‖(Upstream.finiteQPoch q (q ^ 2) (k + 1))⁻¹‖) *
            ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ := by ring
    _ ≤ (C₀ * C₁ * C₂) * ‖thetaNatTerm (q ^ 2) (q ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul (hC₀ k) (hC₁ k) (norm_nonneg _) hC₀0)
          (hC₂ (k + 1)) (norm_nonneg _) (mul_nonneg hC₀0 hC₁0))
        (norm_nonneg _)

theorem sourceCutoffTerm_tsum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, sourceCutoffTerm q r N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ := exists_mockCutoffCoeff_norm_bound r hrnorm
  have hbound : Summable (fun k : ℕ => C * ‖sourceInfiniteTerm q k‖) :=
    (sourceInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => by simpa [sourceCutoffTerm] using
      (mockCutoffCoeff_tendsto r hrnorm k).mul_const (sourceInfiniteTerm q k))
  exact Eventually.of_forall fun N k => by
    rw [sourceCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

theorem finiteSourceSum_eq_cutoff_tsum
    (q r : ℂ) (hr : r ^ 2 = q) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) =
      ∑' k : ℕ, sourceCutoffTerm q r N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold finiteSourceTerm sourceCutoffTerm mockCutoffCoeff
    rw [if_pos hkN]
    simp only [hr, div_eq_mul_inv]
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [sourceCutoffTerm, mockCutoffCoeff, hkN]

theorem finiteSourceSum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  have hrnorm := root_norm_lt_one q r hq hr
  simpa only [finiteSourceSum_eq_cutoff_tsum q r hr] using
    sourceCutoffTerm_tsum_tendsto q r hq hrnorm

private theorem thetaInfiniteTerm_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    thetaInfiniteTerm q k = thetaNatTerm (q ^ 3) (q ^ 3) k := by
  unfold thetaInfiniteTerm thetaNatTerm
  rw [show (q ^ 3) ^ k = q ^ (3 * k) by rw [← pow_mul],
    show (q ^ 3) ^ Nat.choose k 2 = q ^ (3 * Nat.choose k 2) by
      rw [← pow_mul],
    ← pow_add]
  congr 1
  rw [RNotesQseries.triangular,
    RNotes.forward_triangular_eq_choose_add]
  omega

theorem thetaInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) : Summable (thetaInfiniteTerm q) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  exact (summable_thetaNatTerm (q ^ 3) (q ^ 3) hq3).congr
    (fun k => (thetaInfiniteTerm_eq_thetaNatTerm q k).symm)

noncomputable def thetaCutoffTerm (q r : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff r N k * futureCutoffCoeff q N k * thetaInfiniteTerm q k

theorem thetaCutoffTerm_tsum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, thetaCutoffTerm q r N k) atTop
      (nhds (∑' k : ℕ, thetaInfiniteTerm q k)) := by
  obtain ⟨C₀, _hC₀0, hC₀⟩ := exists_mockCutoffCoeff_norm_bound r hrnorm
  obtain ⟨C₁, _hC₁0, hC₁⟩ := exists_futureCutoffCoeff_norm_bound q hq
  have hbound : Summable
      (fun k : ℕ => (C₀ * C₁) * ‖thetaInfiniteTerm q k‖) :=
    (thetaInfiniteTerm_summable q hq).norm.mul_left (C₀ * C₁)
  apply tendsto_tsum_of_dominated_convergence hbound
  · intro k
    simpa [thetaCutoffTerm] using
      ((mockCutoffCoeff_tendsto r hrnorm k).mul
        (futureCutoffCoeff_tendsto q hq k)).mul_const (thetaInfiniteTerm q k)
  · exact Eventually.of_forall fun N k => by
      rw [thetaCutoffTerm, norm_mul, norm_mul]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₀ N k) (hC₁ N k) (norm_nonneg _) (by positivity))
        (norm_nonneg _)

theorem finiteThetaSum_eq_cutoff_tsum
    (q r : ℂ) (hr : r ^ 2 = q) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) =
      ∑' k : ℕ, thetaCutoffTerm q r N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold finiteThetaTerm thetaCutoffTerm mockCutoffCoeff futureCutoffCoeff
    rw [if_pos hkN, if_pos hkN]
    simp only [hr, div_eq_mul_inv, mul_inv_rev]
    ring
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [thetaCutoffTerm, mockCutoffCoeff, futureCutoffCoeff, hkN]

theorem finiteThetaSum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) atTop
      (nhds (∑' k : ℕ, thetaInfiniteTerm q k)) := by
  have hrnorm := root_norm_lt_one q r hq hr
  simpa only [finiteThetaSum_eq_cutoff_tsum q r hr] using
    thetaCutoffTerm_tsum_tendsto q r hq hrnorm

theorem watsonLimitIdentity
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) :
    (∑' k : ℕ, thetaInfiniteTerm q k) =
      qPochhammerInfinity q q * (∑' k : ℕ, sourceInfiniteTerm q k) := by
  have hleft := finiteThetaSum_tendsto q r hq hr
  have hprefactor := (tendsto_finiteQPoch_atTop q q hq).comp
    (tendsto_add_atTop_nat 1)
  have hright : Tendsto
      (fun N : ℕ => Upstream.finiteQPoch q q (N + 1) *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k)) atTop
      (nhds (qPochhammerInfinity q q *
        (∑' k : ℕ, sourceInfiniteTerm q k))) :=
    hprefactor.mul (finiteSourceSum_tendsto q r hq hr)
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun N =>
      (finiteWatsonEndpoint q r hq0 hq hr N).symm))

end RNotes.PartII.Chapter04.Entry_4_2_12.Watson


