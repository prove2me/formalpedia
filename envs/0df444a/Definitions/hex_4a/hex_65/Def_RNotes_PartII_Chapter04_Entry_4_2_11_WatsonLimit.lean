-- Prove2me | Definitions.hex_4a.hex_65.Def_RNotes_PartII_Chapter04_Entry_4_2_11_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_11_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:42:00.575065+00:00
-- url     : https://prove2.me/theorems/4a653bd4-3a68-5eec-a723-1a5d9c07c4a2
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_11_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_11_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_11_WatsonLimit of the rnote repository at 968ff9e5.

import Definitions.hex_fa.hex_7a.Def_RNotes_PartII_Chapter04_Entry_4_2_11_Watson
import Definitions.hex_02.hex_cd.Def_RNotes_PartII_Chapter04_Entry_4_2_10_WatsonLimit
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.11: Watson endpoint and terminating limit

The homogeneous endpoint turns Watson's left side into a finite theta kernel
and its transformed side into the source summand with the usual Euler cutoff.
Both cutoffs are then removed by dominated convergence.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_11.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

noncomputable def endpointFourTerm (q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  Upstream.finiteQPoch (Q⁻¹ ^ N) Q k *
      Upstream.finiteQPoch q Q k /
    (Upstream.finiteQPochhammer Q k *
      Upstream.finiteQPoch (-Q) Q k) *
    q ^ ((2 * N + 3) * k)

/-- The unilateral summand printed in Entry 4.2.11. -/
noncomputable def sourceInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  (-1 : ℂ) ^ k * Upstream.finiteQPoch q (q ^ 2) k *
      q ^ (k * (k + 2)) /
    Upstream.finiteQPoch (q ^ 4) (q ^ 4) k

noncomputable def finiteSourceTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N /
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k)) *
    sourceInfiniteTerm q k

/-- Evaluating the two reciprocal deformations gives the finite transformed
coefficient before the terminating parameter is cleared. -/
theorem extendedFourTerm_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N k : ℕ) :
    extendedFourTerm q 0 N k = endpointFourTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hhammer : Upstream.finiteQPochhammer Q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero Q hQ k
  have hnegQ : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hC : q * Q⁻¹ ^ (N + 1) ≠ 0 :=
    mul_ne_zero hq0 (pow_ne_zero _ (inv_ne_zero hQ0))
  have htri : Q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hQ0
  have hpower :
      (-1 : ℂ) ^ k * Q ^ k =
        (-(q * Q⁻¹ ^ (N + 1))) ^ k * q ^ ((2 * N + 3) * k) := by
    have hcancel : (Q⁻¹ ^ (N + 1)) ^ k * Q ^ ((N + 1) * k) = 1 := by
      rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hQ0, one_pow]
    rw [show -(q * Q⁻¹ ^ (N + 1)) =
        (-1 : ℂ) * (q * Q⁻¹ ^ (N + 1)) by ring,
      mul_pow, mul_pow]
    rw [show q ^ ((2 * N + 3) * k) =
        q ^ k * Q ^ ((N + 1) * k) by
      dsimp [Q]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring]
    calc
      (-1 : ℂ) ^ k * Q ^ k =
          (-1 : ℂ) ^ k * Q ^ k *
            ((Q⁻¹ ^ (N + 1)) ^ k * Q ^ ((N + 1) * k)) := by
        rw [hcancel, mul_one]
      _ = (-1 : ℂ) ^ k * (q ^ k * (Q⁻¹ ^ (N + 1)) ^ k) *
          (q ^ k * Q ^ ((N + 1) * k)) := by
        dsimp [Q]
        ring
  have hratio :
      (((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) /
          ((-(q * Q⁻¹ ^ (N + 1))) ^ k * Q ^ Nat.choose k 2)) * Q ^ k =
        q ^ ((2 * N + 3) * k) := by
    have hden : (-(q * Q⁻¹ ^ (N + 1))) ^ k ≠ 0 :=
      pow_ne_zero k (neg_ne_zero.mpr hC)
    calc
      _ = ((-1 : ℂ) ^ k * Q ^ k) /
          (-(q * Q⁻¹ ^ (N + 1))) ^ k := by
        field_simp [htri, hden]
      _ = _ := (div_eq_iff hden).2 (by
        simpa [mul_comm] using hpower)
  unfold extendedFourTerm endpointFourTerm
  dsimp only [Q]
  rw [scaledInverseParameterDeformation_at_zero,
    scaledInverseParameterDeformation_at_zero]
  simp only [mul_zero]
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k = 1 := by
    simp [Upstream.finiteQPoch]
  rw [show Upstream.finiteQPoch (0 : ℂ) (q ^ 2) k = 1 by
    simpa only [Q] using hzero]
  simp only [mul_one]
  dsimp only [Q] at hhammer hnegQ hratio ⊢
  have hT :
      (-(q * (q ^ 2)⁻¹ ^ (N + 1))) ^ k *
          (q ^ 2) ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr (by simpa [Q] using hC)))
      (by simpa [Q] using htri)
  have hclear := hratio
  field_simp [hT] at hclear
  have hclear' := congrArg (fun z : ℂ => z *
    (Upstream.finiteQPoch q (q ^ 2) k *
      Upstream.finiteQPoch ((q ^ 2)⁻¹ ^ N) (q ^ 2) k)) hclear
  field_simp [hhammer, hnegQ, hT]
  convert hclear' using 1 <;> (try rfl) <;> ring

/-- Clearing the terminating parameter leaves the source summand multiplied
by the standard initial Euler cutoff. -/
theorem endpointFourTerm_eq_finiteSourceTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm q N k = finiteSourceTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have hPNk : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hPk : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hnegPk : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have hterm := terminatingParameter_cleared Q hQ0 N k hk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff (mul_ne_zero hQNk hPNk)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hpair := RNotes.PartII.Chapter02.Entry_2_3_1.finiteQPoch_mul_neg Q Q k
  have hpower :
      Q ^ Nat.choose k 2 * q ^ ((2 * N + 3) * k) / Q ^ (N * k) =
        q ^ (k * (k + 2)) := by
    have hsplit : q ^ ((2 * N + 3) * k) =
        q ^ (3 * k) * Q ^ (N * k) := by
      dsimp [Q]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hsplit]
    field_simp [hQNk]
    dsimp [Q]
    rw [← pow_mul, ← pow_add]
    congr 1
    have hchoose :=
      RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    nlinarith
  unfold endpointFourTerm finiteSourceTerm sourceInfiniteTerm
  dsimp only [Q]
  rw [hsolve]
  have hhammer : Upstream.finiteQPochhammer (q ^ 2) k =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) k := by
    simpa only using
      (RNotesQseries.qPoch_q_eq_qPochhammer (q ^ 2) k).symm
  rw [hhammer]
  rw [show Upstream.finiteQPoch (q ^ 4) (q ^ 4) k =
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) k *
        Upstream.finiteQPoch (-(q ^ 2)) (q ^ 2) k by
    simpa only [show q ^ 4 = Q ^ 2 by dsimp [Q]; ring] using hpair.symm]
  dsimp only [Q] at hPNk hPk hnegPk hQNk hpower ⊢
  field_simp [hPNk, hPk, hnegPk, hQNk]
  have hclear := (div_eq_iff hQNk).mp hpower
  have hclear' := congrArg (fun z : ℂ => z *
    (Upstream.finiteQPoch q (q ^ 2) k *
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) N)) hclear
  simpa [mul_assoc, mul_left_comm, mul_comm] using hclear'

theorem extendedFourSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    extendedFourSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k := by
  unfold extendedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedFourTerm_endpoint_eq q hq0 hq,
    endpointFourTerm_eq_finiteSourceTerm q hq0 hq N k hkN]

theorem extendedPrefactor_endpoint_eq (q : ℂ) (N : ℕ) :
    extendedPrefactor q 0 N =
      Upstream.finiteQPoch (q ^ 4) (q ^ 2) N /
        Upstream.finiteQPoch (q ^ 3) (q ^ 2) N := by
  unfold extendedPrefactor
  simp [Upstream.finiteQPoch]
  congr 2 <;> ring

/-!
## Finite theta side

Multiplication by `1+q` is essential: it combines the very-well-poised factor
with `(q;q^2)_k/(q^3;q^2)_k` and produces the two terms paired in
`f(q,q^5)`.
-/

noncomputable def finiteThetaTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + 1) /
    (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + k + 1))) *
    (1 + q ^ (2 * k + 1)) * q ^ (3 * k ^ 2 + 2 * k)

theorem extendedEightTerm_endpoint_eq_finiteThetaTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    (1 + q) * extendedEightTerm q 0 N k = finiteThetaTerm q N k := by
  let Q : ℂ := q ^ 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq0
  have hQ : ‖Q‖ < 1 := norm_sq_lt_one q hq
  have h1Q : 1 - Q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro hQone
    rw [← hQone] at hQ
    norm_num at hQ
  have hPk : Upstream.finiteQPoch Q Q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ k
  have hnegPk : Upstream.finiteQPoch (-Q) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (-Q) Q (by simpa) hQ k
  have hPNk : Upstream.finiteQPoch Q Q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N - k)
  have hPN1 : Upstream.finiteQPoch Q Q (N + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N + 1)
  have hPNk1 : Upstream.finiteQPoch Q Q (N + k + 1) ≠ 0 :=
    finiteEulerPochhammer_ne_zero Q hQ (N + k + 1)
  have hqPoch : Upstream.finiteQPoch q Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one q Q hq hQ k
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3Poch : Upstream.finiteQPoch (q ^ 3) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one (q ^ 3) Q hq3norm hQ k
  have htailNorm : ‖Q ^ (N + 2)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
  have htail : Upstream.finiteQPoch (Q ^ (N + 2)) Q k ≠ 0 :=
    finiteQPoch_ne_zero_of_norm_lt_one _ Q htailNorm hQ k
  have hQNk : Q ^ (N * k) ≠ 0 := pow_ne_zero _ hQ0
  have hterm := terminatingParameter_cleared Q hQ0 N k hk
  have hsolve :
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q k =
        ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2 *
          Upstream.finiteQPoch Q Q N) /
          (Q ^ (N * k) * Upstream.finiteQPoch Q Q (N - k)) := by
    apply (eq_div_iff (mul_ne_zero hQNk hPNk)).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have htailEq :
      Upstream.finiteQPoch (Q ^ (N + 2)) Q k =
        Upstream.finiteQPoch Q Q (N + k + 1) /
          Upstream.finiteQPoch Q Q (N + 1) := by
    apply (eq_div_iff hPN1).2
    have hadd := finiteQPoch_add Q Q (N + 1) k
    rw [show N + 1 + k = N + k + 1 by omega] at hadd
    have hparam : Q * Q ^ (N + 1) = Q ^ (N + 2) := by rw [pow_succ']; ring
    rw [hparam] at hadd
    simpa [mul_comm] using hadd.symm
  have hshift := finiteQPoch_parameter_shift q Q k
  have hqQ : q * Q = q ^ 3 := by dsimp [Q]; ring
  have hqQk : q * Q ^ k = q ^ (2 * k + 1) := by
    dsimp [Q]
    rw [← pow_mul, ← pow_succ']
  rw [hqQ, hqQk] at hshift
  have hfactor : 1 - Q ^ (2 * k + 1) =
      (1 - q ^ (2 * k + 1)) * (1 + q ^ (2 * k + 1)) := by
    have hsquare : Q ^ (2 * k + 1) = (q ^ (2 * k + 1)) ^ 2 := by
      dsimp [Q]
      rw [← pow_mul, ← pow_mul]
      congr 1
      omega
    rw [hsquare]
    ring
  have hshift' :
      (1 + q) * (1 - q ^ (2 * k + 1)) *
          Upstream.finiteQPoch q Q k =
        (1 - q ^ 2) * Upstream.finiteQPoch (q ^ 3) Q k := by
    calc
      _ = (1 + q) *
          ((1 - q ^ (2 * k + 1)) * Upstream.finiteQPoch q Q k) := by ring
      _ = (1 + q) *
          ((1 - q) * Upstream.finiteQPoch (q ^ 3) Q k) := by rw [← hshift]
      _ = _ := by ring
  have hpower :
      Q ^ (3 * Nat.choose k 2) * q ^ ((2 * N + 5) * k) /
          Q ^ (N * k) = q ^ (3 * k ^ 2 + 2 * k) := by
    have hsplit : q ^ ((2 * N + 5) * k) =
        q ^ (5 * k) * Q ^ (N * k) := by
      dsimp [Q]
      rw [← pow_mul, ← pow_add]
      congr 1
      ring
    rw [hsplit]
    field_simp [hQNk]
    dsimp [Q]
    rw [← pow_mul, ← pow_add]
    congr 1
    have hchoose :=
      RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
    nlinarith
  unfold extendedEightTerm finiteThetaTerm
  dsimp only [Q]
  rw [scaledInverseParameterDeformation_at_zero, hsolve, htailEq]
  simp only [mul_zero]
  have hzero : Upstream.finiteQPoch (0 : ℂ) Q k = 1 := by
    simp [Upstream.finiteQPoch]
  rw [show Upstream.finiteQPoch (0 : ℂ) (q ^ 2) k = 1 by
    simpa only [Q] using hzero]
  simp only [mul_one]
  dsimp only [Q] at h1Q hPk hnegPk hPNk hPN1 hPNk1 hqPoch hq3Poch htail hQNk hshift hshift' hfactor hpower ⊢
  field_simp [h1Q, hPk, hnegPk, hPNk, hPN1, hPNk1, hqPoch, hq3Poch,
    htail, hQNk]
  rw [show 1 - q ^ 2 * (q ^ 2) ^ (2 * k) =
      1 - (q ^ 2) ^ (2 * k + 1) by rw [pow_succ']; ring,
    hfactor]
  rw [show
      (1 + q) * ((1 - q ^ (2 * k + 1)) * (1 + q ^ (2 * k + 1))) *
            ((-1 : ℂ) ^ k) ^ 3 * ((q ^ 2) ^ Nat.choose k 2) ^ 3 *
            Upstream.finiteQPoch q (q ^ 2) k *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
            (-q ^ (2 * N + 5)) ^ k =
        ((1 + q) * (1 - q ^ (2 * k + 1)) *
          Upstream.finiteQPoch q (q ^ 2) k) *
        ((1 + q ^ (2 * k + 1)) * ((-1 : ℂ) ^ k) ^ 3 *
          ((q ^ 2) ^ Nat.choose k 2) ^ 3 *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          (-q ^ (2 * N + 5)) ^ k) by ring]
  rw [hshift']
  have hpowerClear := (div_eq_iff hQNk).mp hpower
  have hsign : ((-1 : ℂ) ^ k) ^ 4 = 1 := by
    rw [← pow_mul]
    norm_num
  have hsignArg :
      ((-1 : ℂ) ^ k) ^ 3 * (-q ^ (2 * N + 5)) ^ k =
        q ^ ((2 * N + 5) * k) := by
    have hneg :
        (-q ^ (2 * N + 5)) ^ k =
          (-1 : ℂ) ^ k * q ^ ((2 * N + 5) * k) := by
      rw [neg_pow, pow_mul]
    rw [hneg]
    calc
      ((-1 : ℂ) ^ k) ^ 3 *
            ((-1 : ℂ) ^ k * q ^ ((2 * N + 5) * k)) =
          ((-1 : ℂ) ^ k) ^ 4 * q ^ ((2 * N + 5) * k) := by ring
      _ = q ^ ((2 * N + 5) * k) := by rw [hsign, one_mul]
  have hscaled := congrArg (fun z : ℂ =>
    (1 - q ^ 2) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
      Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
      (1 + q ^ (2 * k + 1)) * z) hpowerClear
  convert hscaled using 1 <;> (try rfl)
  · rw [show
      (1 - q ^ 2) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
          ((1 + q ^ (2 * k + 1)) * ((-1 : ℂ) ^ k) ^ 3 *
            ((q ^ 2) ^ Nat.choose k 2) ^ 3 *
            Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
            (-q ^ (2 * N + 5)) ^ k) =
        (1 - q ^ 2) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) k *
          Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
          (1 + q ^ (2 * k + 1)) *
          ((((q ^ 2) ^ Nat.choose k 2) ^ 3) *
            (((-1 : ℂ) ^ k) ^ 3 * (-q ^ (2 * N + 5)) ^ k)) by ring,
        hsignArg]
    rw [← pow_mul]
    rw [Nat.mul_comm (Nat.choose k 2) 3]
  · ring_nf

theorem extendedEightSum_endpoint_eq
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    (1 + q) * extendedEightSum q 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k := by
  rw [extendedEightSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k hk
  exact extendedEightTerm_endpoint_eq_finiteThetaTerm q hq0 hq N k
    (by have := Finset.mem_range.mp hk; omega)

theorem finiteWatsonEndpoint
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) =
      (1 + q) *
        (Upstream.finiteQPoch (q ^ 4) (q ^ 2) N /
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) N) *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) := by
  rw [← extendedEightSum_endpoint_eq q hq0 hq,
    ← extendedFourSum_endpoint_eq q hq0 hq,
    ← extendedPrefactor_endpoint_eq q]
  rw [extendedFiniteIdentity_endpoint q hq0 hq N]
  ring

/-!
## Passage to the infinite identity
-/

noncomputable def thetaInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  (1 + q ^ (2 * k + 1)) * q ^ (3 * k ^ 2 + 2 * k)

noncomputable def thetaCutoffCoeff (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    Upstream.finiteQPoch (q ^ 2) (q ^ 2) N *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + 1) /
      (Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k) *
        Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + k + 1))
  else 0

noncomputable def thetaCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  thetaCutoffCoeff q N k * thetaInfiniteTerm q k

private theorem thetaFirst_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (3 * k ^ 2 + 2 * k) = thetaNatTerm (q ^ 5) (q ^ 6) k := by
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have hchoose :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  nlinarith

private theorem thetaSecond_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (3 * k ^ 2 + 4 * k + 1) =
      thetaNatTerm q (q ^ 6) (k + 1) := by
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_add]
  congr 1
  have hchoose :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq (k + 1)
  nlinarith

theorem thetaInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) : Summable (thetaInfiniteTerm q) := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfirst : Summable (fun k : ℕ => q ^ (3 * k ^ 2 + 2 * k)) :=
    (summable_thetaNatTerm (q ^ 5) (q ^ 6) hq6).congr
      (fun k => (thetaFirst_eq_thetaNatTerm q k).symm)
  have hsecond : Summable (fun k : ℕ => q ^ (3 * k ^ 2 + 4 * k + 1)) := by
    have hbase := summable_thetaNatTerm q (q ^ 6) hq6
    exact ((summable_nat_add_iff 1).2 hbase).congr
      (fun k => (thetaSecond_eq_thetaNatTerm q k).symm)
  apply (hfirst.add hsecond).congr
  intro k
  unfold thetaInfiniteTerm
  rw [add_mul, one_mul, ← pow_add]
  congr 1
  ring

theorem thetaCutoffCoeff_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => thetaCutoffCoeff q N k) atTop (nhds 1) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  let P : ℕ → ℂ := fun n => Upstream.finiteQPoch (q ^ 2) (q ^ 2) n
  let Pinf := qPochhammerInfinity (q ^ 2) (q ^ 2)
  have hP : Tendsto P atTop (nhds Pinf) :=
    tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 2) hQ
  have hP0 : Pinf ≠ 0 := eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  have hnum : Tendsto (fun N => P N * P (N + 1)) atTop (nhds (Pinf * Pinf)) :=
    hP.mul (hP.comp (tendsto_add_atTop_nat 1))
  have hden : Tendsto (fun N => P (N - k) * P (N + k + 1)) atTop
      (nhds (Pinf * Pinf)) :=
    (hP.comp (Filter.tendsto_sub_atTop_nat k)).mul
      (hP.comp (by simpa [add_assoc] using tendsto_add_atTop_nat (k + 1)))
  have hden0 : Pinf * Pinf ≠ 0 := mul_ne_zero hP0 hP0
  have hquot := hnum.div hden hden0
  have hevent : ∀ᶠ N : ℕ in atTop,
      thetaCutoffCoeff q N k =
        P N * P (N + 1) / (P (N - k) * P (N + k + 1)) := by
    filter_upwards [eventually_ge_atTop k] with N hNk
    simp only [thetaCutoffCoeff, if_pos hNk, P]
  have hlimit : (Pinf * Pinf) / (Pinf * Pinf) = 1 := div_self hden0
  rw [← hlimit]
  exact hquot.congr' (hevent.mono fun _ h => h.symm)

theorem exists_thetaCutoffCoeff_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖thetaCutoffCoeff q N k‖ ≤ C := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hP := tendsto_finiteQPoch_atTop (q ^ 2) (q ^ 2) hQ
  have hP0 : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 2) hQ
  have hPinv := hP.inv₀ hP0
  obtain ⟨C₀, hC₀⟩ :=
    (Metric.isBounded_range_of_tendsto _ hP).exists_norm_le
  obtain ⟨C₁, hC₁⟩ :=
    (Metric.isBounded_range_of_tendsto _ hPinv).exists_norm_le
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)).trans
      (hC₀ _ ⟨0, rfl⟩)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) (q ^ 2) 0)⁻¹).trans
      (hC₁ _ ⟨0, rfl⟩)
  refine ⟨C₀ ^ 2 * C₁ ^ 2,
    mul_nonneg (sq_nonneg C₀) (sq_nonneg C₁), fun N k => ?_⟩
  unfold thetaCutoffCoeff
  split_ifs
  · simp only [div_eq_mul_inv, mul_inv, norm_mul]
    have hnum :
        ‖Upstream.finiteQPoch (q ^ 2) (q ^ 2) N‖ *
          ‖Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + 1)‖ ≤ C₀ ^ 2 := by
      simpa [pow_two] using mul_le_mul (hC₀ _ ⟨N, rfl⟩)
        (hC₀ _ ⟨N + 1, rfl⟩) (norm_nonneg _) hC₀0
    have hden :
        ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N - k))⁻¹‖ *
          ‖(Upstream.finiteQPoch (q ^ 2) (q ^ 2) (N + k + 1))⁻¹‖ ≤ C₁ ^ 2 := by
      simpa [pow_two] using mul_le_mul (hC₁ _ ⟨N - k, rfl⟩)
        (hC₁ _ ⟨N + k + 1, rfl⟩) (norm_nonneg _) hC₁0
    exact mul_le_mul hnum hden
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (sq_nonneg C₀)
  · simp only [norm_zero]
    exact mul_nonneg (sq_nonneg C₀) (sq_nonneg C₁)

theorem thetaCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, thetaCutoffTerm q N k) atTop
      (nhds (∑' k : ℕ, thetaInfiniteTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ := exists_thetaCutoffCoeff_norm_bound q hq
  have hbound : Summable (fun k : ℕ => C * ‖thetaInfiniteTerm q k‖) :=
    (thetaInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => by simpa [thetaCutoffTerm] using
      (thetaCutoffCoeff_tendsto q hq k).mul_const (thetaInfiniteTerm q k))
  exact Eventually.of_forall fun N k => by
    rw [thetaCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

theorem finiteThetaSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) =
      ∑' k : ℕ, thetaCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    simp [finiteThetaTerm, thetaCutoffTerm, thetaCutoffCoeff,
      thetaInfiniteTerm, hkN]
    ring
  · intro k hk
    have hkN : ¬ k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [thetaCutoffTerm, thetaCutoffCoeff, hkN]

theorem finiteThetaSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (N + 1), finiteThetaTerm q N k) atTop
      (nhds (∑' k : ℕ, thetaInfiniteTerm q k)) := by
  simpa only [finiteThetaSum_eq_cutoff_tsum] using
    thetaCutoffTerm_tsum_tendsto q hq

noncomputable def sourceCutoffTerm (q : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff q N k * sourceInfiniteTerm q k

private theorem sourcePower_eq_thetaNatTerm (q : ℂ) (k : ℕ) :
    q ^ (k * (k + 2)) = thetaNatTerm (q ^ 3) (q ^ 2) k := by
  unfold thetaNatTerm
  rw [← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  have hchoose :=
    RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  nlinarith

theorem sourceInfiniteTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) : Summable (sourceInfiniteTerm q) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₀, hC₀⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hQ
  have hdenInf : qPochhammerInfinity (q ^ 4) (q ^ 4) ≠ 0 :=
    eulerPochhammerInfinity_ne_zero (q ^ 4) hq4
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 4) (q ^ 4) hq4 hdenInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC₀ 0)
  have hmajor : Summable (fun k : ℕ =>
      (C₀ * C₁) * ‖thetaNatTerm (q ^ 3) (q ^ 2) k‖) :=
    (summable_thetaNatTerm (q ^ 3) (q ^ 2) hQ).norm.mul_left (C₀ * C₁)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourcePower_eq_thetaNatTerm, div_eq_mul_inv,
    norm_mul, norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  calc
    _ = (‖Upstream.finiteQPoch q (q ^ 2) k‖ *
        ‖(Upstream.finiteQPoch (q ^ 4) (q ^ 4) k)⁻¹‖) *
          ‖thetaNatTerm (q ^ 3) (q ^ 2) k‖ := by ring
    _ ≤ (C₀ * C₁) * ‖thetaNatTerm (q ^ 3) (q ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul (hC₀ k) (hC₁ k) (norm_nonneg _) hC₀0) (norm_nonneg _)

theorem sourceCutoffTerm_tsum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, sourceCutoffTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  obtain ⟨C, _hC0, hC⟩ := exists_mockCutoffCoeff_norm_bound q hq
  have hbound : Summable (fun k : ℕ => C * ‖sourceInfiniteTerm q k‖) :=
    (sourceInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => by simpa [sourceCutoffTerm] using
      (mockCutoffCoeff_tendsto q hq k).mul_const (sourceInfiniteTerm q k))
  exact Eventually.of_forall fun N k => by
    rw [sourceCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k) (norm_nonneg _)

theorem finiteSourceSum_eq_cutoff_tsum (q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) =
      ∑' k : ℕ, sourceCutoffTerm q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by have := Finset.mem_range.mp hk; omega
    simp [finiteSourceTerm, sourceCutoffTerm, mockCutoffCoeff, hkN,
      div_eq_mul_inv]
  · intro k hk
    have hkN : ¬ k ≤ N := by
      intro hle
      exact hk (Finset.mem_range.mpr (by omega))
    simp [sourceCutoffTerm, mockCutoffCoeff, hkN]

theorem finiteSourceSum_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ =>
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  simpa only [finiteSourceSum_eq_cutoff_tsum] using
    sourceCutoffTerm_tsum_tendsto q hq

theorem specializedPrefactor_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) :
    Tendsto (fun N : ℕ => (1 + q) *
      (Upstream.finiteQPoch (q ^ 4) (q ^ 2) N /
        Upstream.finiteQPoch (q ^ 3) (q ^ 2) N)) atTop
      (nhds ((1 + q) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (q ^ 3) (q ^ 2)))) := by
  have hQ : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hq3norm : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hden : qPochhammerInfinity (q ^ 3) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 3) (q ^ 2)
      hq3norm hQ
  exact tendsto_const_nhds.mul
    ((tendsto_finiteQPoch_atTop (q ^ 4) (q ^ 2) hQ).div
      (tendsto_finiteQPoch_atTop (q ^ 3) (q ^ 2) hQ) hden)

/-- The terminating Watson identities converge to the exact theta/source
bridge used by the printed formula. -/
theorem watsonLimitIdentity
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    (∑' k : ℕ, thetaInfiniteTerm q k) =
      ((1 + q) *
        (qPochhammerInfinity (q ^ 4) (q ^ 2) /
          qPochhammerInfinity (q ^ 3) (q ^ 2))) *
        (∑' k : ℕ, sourceInfiniteTerm q k) := by
  have hleft := finiteThetaSum_tendsto q hq
  have hright := (specializedPrefactor_tendsto q hq).mul
    (finiteSourceSum_tendsto q hq)
  exact tendsto_nhds_unique hleft
    (hright.congr' (Eventually.of_forall fun N =>
      (finiteWatsonEndpoint q hq0 hq N).symm))

end RNotes.PartII.Chapter04.Entry_4_2_11.Watson


