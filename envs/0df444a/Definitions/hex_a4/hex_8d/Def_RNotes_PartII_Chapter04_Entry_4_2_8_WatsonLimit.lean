-- Prove2me | Definitions.hex_a4.hex_8d.Def_RNotes_PartII_Chapter04_Entry_4_2_8_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_8_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:44:01.559822+00:00
-- url     : https://prove2.me/theorems/a48d6835-9eda-5068-93fd-ab194772cd6e
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_8_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_8_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 32 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_8_WatsonLimit of the rnote repository at ff7e780a.

import Definitions.hex_0b.hex_32.Def_RNotes_PartII_Chapter04_Entry_4_2_8_Watson
import Definitions.hex_f0.hex_ae.Def_RNotes_PartII_Chapter04_Entry_4_2_7_WatsonLimit
import Definitions.hex_a8.hex_61.Def_RNotes_PartII_Chapter03_Entry_3_4_5

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Entry 4.2.8: endpoint algebra and Watson limit

The terminating identity is rewritten as two Euler cutoff sums.  The left
cutoff converges to the unilateral split of `f(q,q²)`; the right cutoff
converges to the hypergeometric series printed in the entry.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_8.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

noncomputable def endpointFourTerm (q : ℂ) (N k : ℕ) : ℂ :=
  Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      Upstream.finiteQPoch (-1) q k * q ^ (2 * Nat.choose k 2 + k) /
    (Upstream.finiteQPochhammer q k *
      Upstream.finiteQPoch q (q ^ 2) k *
      ((-(q⁻¹ ^ N)) ^ k * q ^ Nat.choose k 2))

noncomputable def sourceInfiniteTerm (q : ℂ) (k : ℕ) : ℂ :=
  Upstream.finiteQPoch (-1) q k * q ^ (k ^ 2) /
    (Upstream.finiteQPoch q q k * Upstream.finiteQPoch q (q ^ 2) k)

noncomputable def finiteSourceTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch q q N /
      Upstream.finiteQPoch q q (N - k)) * sourceInfiniteTerm q k

theorem extendedFourTerm_endpoint_eq
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N k : ℕ) :
    extendedFourTerm q r 1 0 N k = endpointFourTerm q N k := by
  have hr0 : r ≠ 0 := fun h => hq0 (by simpa [h] using hr.symm)
  have hrnorm := root_norm_lt_one q r hq hr
  have hhammer : Upstream.finiteQPochhammer q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      finiteEulerPochhammer_ne_zero q hq k
  have hrden := finiteQPoch_ne_zero_of_norm_lt_one r q hrnorm hq k
  have hnrden := finiteQPoch_ne_zero_of_norm_lt_one (-r) q (by simpa) hq k
  have hodd := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
    (RNotes.PartII.Chapter01.Heine.norm_sq_lt_one q hq) k
  have hqr : q / r = r := by
    field_simp [hr0]
    simpa [pow_two] using hr.symm
  have hqnr : q / -r = -r := by rw [div_neg, hqr]
  have hC : q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hq0)
  have htri : q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hq0
  have hdeform : (-(q⁻¹ ^ N)) ^ k * q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC)) htri
  have hpair := root_pair q r hr k
  unfold extendedFourTerm endpointFourTerm
  rw [scaledInverseParameterDeformation_at_zero]
  rw [show (0 : ℂ) ^ 2 = 0 by norm_num,
    scaledInverseParameterDeformation_at_zero]
  simp only [one_mul]
  rw [hqr, hqnr]
  rw [← hpair]
  field_simp [hhammer, hrden, hnrden, hodd, hdeform]
  rw [show ((-1 : ℂ) ^ k) ^ 2 = 1 by
    rw [← pow_mul]
    norm_num [show k * 2 = 2 * k by omega]]
  rw [show q ^ (2 * Nat.choose k 2 + k) =
      (q ^ Nat.choose k 2) ^ 2 * q ^ k by
    rw [pow_add, ← pow_mul]
    congr 2
    omega]
  ring

theorem endpointFourTerm_eq_finiteSourceTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm q N k = finiteSourceTerm q N k := by
  have hPNk : Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq (N - k)
  have hPN : Upstream.finiteQPoch q q N ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq N
  have hPk : Upstream.finiteQPoch q q k ≠ 0 :=
    finiteEulerPochhammer_ne_zero q hq k
  have hodd := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
    (RNotes.PartII.Chapter01.Heine.norm_sq_lt_one q hq) k
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero _ hq0
  have hden : q ^ (N * k) * Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    mul_ne_zero hqNk hPNk
  have hterm := terminatingParameter_cleared q hq0 N k hk
  have hsolve :
      Upstream.finiteQPoch (q⁻¹ ^ N) q k =
        ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
          Upstream.finiteQPoch q q N) /
          (q ^ (N * k) * Upstream.finiteQPoch q q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hC : q⁻¹ ^ N ≠ 0 := pow_ne_zero N (inv_ne_zero hq0)
  have hraw : (-(q⁻¹ ^ N)) ^ k * q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC))
      (pow_ne_zero _ hq0)
  have hexponent : q ^ (2 * Nat.choose k 2 + k) = q ^ (k ^ 2) := by
    congr 1
    exact RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  have hqInv : (q⁻¹ ^ N) ^ k * q ^ (N * k) = 1 := by
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hq0, one_pow]
  have hcancel : q ^ (N * k) * (-(q⁻¹ ^ N)) ^ k = (-1 : ℂ) ^ k := by
    rw [show (-(q⁻¹ ^ N)) ^ k =
      (-1 : ℂ) ^ k * (q⁻¹ ^ N) ^ k by
        rw [show -(q⁻¹ ^ N) = (-1 : ℂ) * q⁻¹ ^ N by ring, mul_pow]]
    calc
      q ^ (N * k) * ((-1 : ℂ) ^ k * (q⁻¹ ^ N) ^ k) =
          (-1 : ℂ) ^ k * ((q⁻¹ ^ N) ^ k * q ^ (N * k)) := by ring
      _ = (-1 : ℂ) ^ k := by rw [hqInv, mul_one]
  have hcancel' : q ^ (N * k) * (-(1 / q) ^ N) ^ k =
      (-1 : ℂ) ^ k := by
    simpa only [one_div] using hcancel
  unfold endpointFourTerm finiteSourceTerm sourceInfiniteTerm
  rw [hsolve, hexponent]
  have hhammerEq : Upstream.finiteQPochhammer q k =
      Upstream.finiteQPoch q q k := by
    simpa only using (RNotesQseries.qPoch_q_eq_qPochhammer q k).symm
  rw [hhammerEq]
  field_simp [hPNk, hPN, hPk, hodd, hqNk, hraw]
  calc
    (-1 : ℂ) ^ k * Upstream.finiteQPoch (-1) q k =
        (q ^ (N * k) * (-(1 / q) ^ N) ^ k) *
          Upstream.finiteQPoch (-1) q k := by rw [hcancel']
    _ = q ^ (N * k) * Upstream.finiteQPoch (-1) q k *
          (-(1 / q) ^ N) ^ k := by ring

theorem extendedPrefactor_endpoint_eq (q : ℂ) (N : ℕ) :
    extendedPrefactor q 1 0 N = Upstream.finiteQPoch q q N := by
  simp [extendedPrefactor, Upstream.finiteQPoch]

noncomputable def thetaKernel (q : ℂ) (k : ℕ) : ℂ :=
  (1 + q ^ k) * q ^ (3 * Nat.choose k 2 + k)

noncomputable def endpointEightPositiveTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (1 + q ^ k) * Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      q ^ (2 * Nat.choose k 2) * (-q ^ (N + 1)) ^ k /
    Upstream.finiteQPoch (q ^ (N + 1)) q k

noncomputable def finiteThetaTerm (q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch q q N ^ 2 /
      (Upstream.finiteQPoch q q (N - k) *
        Upstream.finiteQPoch q q (N + k))) * thetaKernel q k

@[simp] theorem extendedEightTerm_endpoint_zero
    (q r : ℂ) (N : ℕ) :
    extendedEightTerm q r 1 0 N 0 = 1 := by
  simp [extendedEightTerm, vwpContinuation,
    scaledInverseParameterDeformation, Upstream.finiteQPoch]

theorem extendedEightTerm_endpoint_succ_eq
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) (N k : ℕ) :
    extendedEightTerm q r 1 0 N (k + 1) =
      endpointEightPositiveTerm q N (k + 1) := by
  let m := k + 1
  have hm : 0 < m := by dsimp [m]; omega
  have hrnorm := root_norm_lt_one q r hq hr
  have hqprev := finiteEulerPochhammer_ne_zero q hq k
  have hqm := finiteEulerPochhammer_ne_zero q hq m
  have hrm := finiteQPoch_ne_zero_of_norm_lt_one r q hrnorm hq m
  have hnrm := finiteQPoch_ne_zero_of_norm_lt_one (-r) q (by simpa) hq m
  have htailNorm : ‖q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have htail := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ (N + 1)) q htailNorm hq m
  have hminus : 1 - q ^ m ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    have hlt := pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hm)
    have hnorm := congrArg norm heq
    rw [norm_pow, norm_one] at hnorm
    linarith
  have hplus : 1 + q ^ m ≠ 0 := by
    intro heq
    have hp : q ^ m = -1 := eq_neg_of_add_eq_zero_right heq
    have hlt := pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hm)
    have hnorm := congrArg norm hp
    rw [norm_pow, norm_neg, norm_one] at hnorm
    linarith
  have hsucc : Upstream.finiteQPoch q q m =
      Upstream.finiteQPoch q q k * (1 - q ^ m) := by
    dsimp [m]
    rw [pow_succ]
    ring
  have hfactor : 1 - q ^ (2 * m) =
      (1 - q ^ m) * (1 + q ^ m) := by
    rw [show 2 * m = m * 2 by omega, pow_mul]
    ring
  have hnumPair := root_pair q r hr m
  have hdenPair :
      Upstream.finiteQPoch (q / r) q m *
          Upstream.finiteQPoch (q / (-r)) q m =
        Upstream.finiteQPoch q (q ^ 2) m := by
    by_cases hr0 : r = 0
    · subst r
      have hq0 : q = 0 := by simpa using hr.symm
      simpa [hq0] using hnumPair
    · have hqr : q / r = r := by
        field_simp [hr0]
        simpa [pow_two] using hr.symm
      have hqnr : q / -r = -r := by rw [div_neg, hqr]
      rw [hqr, hqnr]
      exact root_pair q r hr m
  have hodd := finiteQPoch_ne_zero_of_norm_lt_one q (q ^ 2) hq
    (RNotes.PartII.Chapter01.Heine.norm_sq_lt_one q hq) m
  unfold extendedEightTerm endpointEightPositiveTerm
  rw [scaledInverseParameterDeformation_at_zero]
  simp only [one_mul, mul_zero]
  simp only [vwpContinuation]
  simp only [one_mul, one_pow]
  rw [show Upstream.finiteQPoch (0 : ℂ) q (k + 1) = 1 by
    simp [RNotes.PartII.Chapter01.Entry_1_3_2.finiteQPoch_zero_parameter]]
  simp only [one_pow, mul_one]
  rw [show 1 - q ^ (2 * (k + 1)) =
      (1 - q ^ (k + 1)) * (1 + q ^ (k + 1)) by
        simpa only [m] using hfactor]
  rw [show Upstream.finiteQPoch q q (k + 1) =
      Upstream.finiteQPoch q q k * (1 - q ^ (k + 1)) by
        simpa only [m] using hsucc]
  have hnumPair' := hnumPair
  have hdenPair' :
      Upstream.finiteQPoch (q / r) q (k + 1) *
          Upstream.finiteQPoch (-(q / r)) q (k + 1) =
        Upstream.finiteQPoch q (q ^ 2) (k + 1) := by
    simpa only [m, div_neg] using hdenPair
  dsimp only [m] at hnumPair' hdenPair' hrm hnrm htail hodd hminus hplus ⊢
  field_simp [hqprev, hrm, hnrm, htail, hodd, hminus, hplus]
  rw [hnumPair', hdenPair']
  field_simp [hodd]
  rw [show ((-1 : ℂ) ^ (k + 1)) ^ 2 = 1 by
    rw [← pow_mul]
    norm_num [show (k + 1) * 2 = 2 * (k + 1) by omega]]
  rw [show (q ^ Nat.choose (k + 1) 2) ^ 2 =
      q ^ (2 * Nat.choose (k + 1) 2) by
    rw [pow_two, ← pow_add]
    congr 1
    omega]
  ring

theorem endpointEightPositiveTerm_eq_finiteThetaTerm
    (q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (N k : ℕ) (hk : k ≤ N) :
    endpointEightPositiveTerm q N k = finiteThetaTerm q N k := by
  have hPN := finiteEulerPochhammer_ne_zero q hq N
  have hPNk := finiteEulerPochhammer_ne_zero q hq (N - k)
  have hPNpk := finiteEulerPochhammer_ne_zero q hq (N + k)
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero _ hq0
  have htailNorm : ‖q ^ (N + 1)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  have htail := finiteQPoch_ne_zero_of_norm_lt_one
    (q ^ (N + 1)) q htailNorm hq k
  have hterm := terminatingParameter_cleared q hq0 N k hk
  have hden : q ^ (N * k) * Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    mul_ne_zero hqNk hPNk
  have hsolve : Upstream.finiteQPoch (q⁻¹ ^ N) q k =
      ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
        Upstream.finiteQPoch q q N) /
        (q ^ (N * k) * Upstream.finiteQPoch q q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have htailEq : Upstream.finiteQPoch (q ^ (N + 1)) q k =
      Upstream.finiteQPoch q q (N + k) /
        Upstream.finiteQPoch q q N := by
    apply (eq_div_iff hPN).2
    have hadd := finiteQPoch_add q q N k
    simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hadd.symm
  have hsign : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by
    rw [← mul_pow]
    norm_num
  have hsplit : (-q ^ (N + 1)) ^ k =
      (-1 : ℂ) ^ k * q ^ (N * k) * q ^ k := by
    rw [show -q ^ (N + 1) = (-1 : ℂ) * q ^ (N + 1) by ring,
      mul_pow, ← pow_mul]
    rw [show (N + 1) * k = N * k + k by ring, pow_add]
    ring
  have hexponent : q ^ Nat.choose k 2 * q ^ (2 * Nat.choose k 2) *
      q ^ k = q ^ (3 * Nat.choose k 2 + k) := by
    rw [← pow_add, ← pow_add]
    congr 1
    omega
  unfold endpointEightPositiveTerm finiteThetaTerm thetaKernel
  rw [hsolve, htailEq, hsplit]
  field_simp [hPN, hPNk, hPNpk, hqNk, htail]
  rw [pow_two, hsign]
  rw [← hexponent]
  ring

theorem extendedEightSum_endpoint_eq
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    extendedEightSum q r 1 0 N =
      1 + ∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1) := by
  unfold extendedEightSum
  rw [Finset.sum_range_succ']
  simp only [extendedEightTerm_endpoint_zero]
  rw [add_comm _ 1, add_right_inj]
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k + 1 ≤ N :=
    Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hk)
  rw [extendedEightTerm_endpoint_succ_eq q r hq hr,
    endpointEightPositiveTerm_eq_finiteThetaTerm q hq0 hq N (k + 1) hkN]

theorem extendedFourSum_endpoint_eq
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    extendedFourSum q r 1 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k := by
  unfold extendedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedFourTerm_endpoint_eq q r hq0 hq hr,
    endpointFourTerm_eq_finiteSourceTerm q hq0 hq N k hkN]

theorem finiteWatsonEndpoint
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q)
    (N : ℕ) :
    1 + ∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1) =
      Upstream.finiteQPoch q q N *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) := by
  rw [← extendedEightSum_endpoint_eq q r hq0 hq hr,
    ← extendedFourSum_endpoint_eq q r hq0 hq hr,
    ← extendedPrefactor_endpoint_eq q]
  exact extendedFiniteIdentity_endpoint q r hq0 hq hr N

/-! ## Dominated convergence of the two cutoff sums -/

noncomputable def thetaPositiveTerm (q : ℂ) (m : ℕ) : ℂ :=
  thetaKernel q (m + 1)

noncomputable def thetaRootCutoffTerm
    (q r : ℂ) (N m : ℕ) : ℂ :=
  lambertCutoffCoeff r N m * thetaPositiveTerm q m

private theorem thetaKernel_eq_thetaNatTerm_add
    (q : ℂ) (k : ℕ) :
    thetaKernel q k =
      thetaNatTerm q (q ^ 3) k + thetaNatTerm (q ^ 2) (q ^ 3) k := by
  unfold thetaKernel thetaNatTerm
  rw [show (q ^ 3) ^ Nat.choose k 2 =
      q ^ (3 * Nat.choose k 2) by rw [← pow_mul]]
  rw [show (q ^ 2) ^ k = q ^ (2 * k) by rw [← pow_mul]]
  rw [add_mul, one_mul, ← pow_add]
  have hfirst : 3 * Nat.choose k 2 + k = k + 3 * Nat.choose k 2 := by
    omega
  rw [hfirst]
  rw [show k + (k + 3 * Nat.choose k 2) =
      2 * k + 3 * Nat.choose k 2 by omega]
  rw [pow_add, pow_add]

theorem thetaPositiveTerm_summable
    (q : ℂ) (hq : ‖q‖ < 1) :
    Summable (thetaPositiveTerm q) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hsum : Summable (thetaKernel q) :=
    ((summable_thetaNatTerm q (q ^ 3) hq3).add
      (summable_thetaNatTerm (q ^ 2) (q ^ 3) hq3)).congr
        (fun k => (thetaKernel_eq_thetaNatTerm_add q k).symm)
  exact ((summable_nat_add_iff 1).2 hsum).congr fun m => by
    rfl

theorem thetaRootCutoffTerm_tendsto
    (q r : ℂ) (hrnorm : ‖r‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => thetaRootCutoffTerm q r N m) atTop
      (nhds (thetaPositiveTerm q m)) := by
  simpa [thetaRootCutoffTerm] using
    (lambertCutoffCoeff_tendsto r hrnorm m).mul_const
      (thetaPositiveTerm q m)

theorem thetaRootCutoffTerm_tsum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ < 1) :
    Tendsto (fun N : ℕ => ∑' m : ℕ, thetaRootCutoffTerm q r N m) atTop
      (nhds (∑' m : ℕ, thetaPositiveTerm q m)) := by
  obtain ⟨C, hC0, hC⟩ := exists_lambertCutoffCoeff_norm_bound r hrnorm
  have hbound : Summable
      (fun m : ℕ => C * ‖thetaPositiveTerm q m‖) :=
    (thetaPositiveTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun m => thetaRootCutoffTerm_tendsto q r hrnorm m)
  exact Eventually.of_forall fun N m => by
    rw [thetaRootCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N m)
      (norm_nonneg (thetaPositiveTerm q m))

theorem finiteThetaSum_eq_rootCutoff_tsum
    (q r : ℂ) (hr : r ^ 2 = q) (N : ℕ) :
    (∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1)) =
      ∑' m : ℕ, thetaRootCutoffTerm q r N m := by
  rw [tsum_eq_sum (s := Finset.range N)]
  · apply Finset.sum_congr rfl
    intro m hm
    have hmN : m + 1 ≤ N :=
      Nat.lt_iff_add_one_le.mp (Finset.mem_range.mp hm)
    unfold finiteThetaTerm thetaRootCutoffTerm lambertCutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff
      RNotes.PartI.Chapter12.Entry_12_2_2.eulerFinite thetaPositiveTerm
    rw [if_pos hmN]
    simp only [hr, div_eq_mul_inv, mul_inv_rev]
    ring
  · intro m hm
    have hmN : ¬m + 1 ≤ N := by
      intro hle
      apply hm
      exact Finset.mem_range.mpr (by omega)
    simp [thetaRootCutoffTerm, lambertCutoffCoeff,
      RNotes.PartI.Chapter12.Entry_12_2_2.cutoffCoeff, hmN]

theorem finiteThetaSum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range N,
        finiteThetaTerm q N (k + 1)) atTop
      (nhds (∑' m : ℕ, thetaPositiveTerm q m)) := by
  have hrnorm := root_norm_lt_one q r hq hr
  simpa only [finiteThetaSum_eq_rootCutoff_tsum q r hr] using
    thetaRootCutoffTerm_tsum_tendsto q r hq hrnorm

noncomputable def sourceRootCutoffTerm
    (q r : ℂ) (N k : ℕ) : ℂ :=
  mockCutoffCoeff r N k * sourceInfiniteTerm q k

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
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter01.Heine.norm_sq_lt_one q hq
  obtain ⟨C₀, hC₀⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-1) q hq
  have hqInf : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hqInf
  have hoddInf : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q (q ^ 2) hq2 hoddInf
  have hC₀0 : 0 ≤ C₀ :=
    (norm_nonneg (Upstream.finiteQPoch (-1) q 0)).trans (hC₀ 0)
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hC₁ 0)
  have hmajor : Summable
      (fun k : ℕ => (C₀ * C₁ * C₂) *
        ‖thetaNatTerm q (q ^ 2) k‖) :=
    (summable_thetaNatTerm q (q ^ 2) hq2).norm.mul_left (C₀ * C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourceQuadratic_eq_thetaNatTerm,
    div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul, norm_mul]
  calc
    ‖Upstream.finiteQPoch (-1) q k‖ *
          ‖thetaNatTerm q (q ^ 2) k‖ *
          (‖(Upstream.finiteQPoch q (q ^ 2) k)⁻¹‖ *
            ‖(Upstream.finiteQPoch q q k)⁻¹‖) =
        (‖Upstream.finiteQPoch (-1) q k‖ *
          ‖(Upstream.finiteQPoch q q k)⁻¹‖ *
          ‖(Upstream.finiteQPoch q (q ^ 2) k)⁻¹‖) *
            ‖thetaNatTerm q (q ^ 2) k‖ := by ring
    _ ≤ (C₀ * C₁ * C₂) * ‖thetaNatTerm q (q ^ 2) k‖ :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul
          (mul_le_mul (hC₀ k) (hC₁ k) (norm_nonneg _) hC₀0)
          (hC₂ k) (norm_nonneg _) (mul_nonneg hC₀0 hC₁0))
        (norm_nonneg _)

theorem sourceRootCutoffTerm_tendsto
    (q r : ℂ) (hrnorm : ‖r‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => sourceRootCutoffTerm q r N k) atTop
      (nhds (sourceInfiniteTerm q k)) := by
  simpa [sourceRootCutoffTerm] using
    (mockCutoffCoeff_tendsto r hrnorm k).mul_const (sourceInfiniteTerm q k)

theorem sourceRootCutoffTerm_tsum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hrnorm : ‖r‖ < 1) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, sourceRootCutoffTerm q r N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  obtain ⟨C, hC0, hC⟩ := exists_mockCutoffCoeff_norm_bound r hrnorm
  have hbound : Summable
      (fun k : ℕ => C * ‖sourceInfiniteTerm q k‖) :=
    (sourceInfiniteTerm_summable q hq).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => sourceRootCutoffTerm_tendsto q r hrnorm k)
  exact Eventually.of_forall fun N k => by
    rw [sourceRootCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k)
      (norm_nonneg (sourceInfiniteTerm q k))

theorem finiteSourceSum_eq_rootCutoff_tsum
    (q r : ℂ) (hr : r ^ 2 = q) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k) =
      ∑' k : ℕ, sourceRootCutoffTerm q r N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    unfold finiteSourceTerm sourceRootCutoffTerm mockCutoffCoeff
    rw [if_pos hkN]
    simp only [hr, div_eq_mul_inv]
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [sourceRootCutoffTerm, mockCutoffCoeff, hkN]

theorem finiteSourceSum_tendsto
    (q r : ℂ) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) :
    Tendsto
      (fun N : ℕ => ∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k)
      atTop (nhds (∑' k : ℕ, sourceInfiniteTerm q k)) := by
  have hrnorm := root_norm_lt_one q r hq hr
  simpa only [finiteSourceSum_eq_rootCutoff_tsum q r hr] using
    sourceRootCutoffTerm_tsum_tendsto q r hq hrnorm

theorem watsonLimitIdentity
    (q r : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1) (hr : r ^ 2 = q) :
    1 + ∑' m : ℕ, thetaPositiveTerm q m =
      qPochhammerInfinity q q * (∑' k : ℕ, sourceInfiniteTerm q k) := by
  have hleft : Tendsto
      (fun N : ℕ => 1 +
        (∑ k ∈ Finset.range N, finiteThetaTerm q N (k + 1))) atTop
      (nhds (1 + ∑' m : ℕ, thetaPositiveTerm q m)) :=
    tendsto_const_nhds.add (finiteThetaSum_tendsto q r hq hr)
  have hprefactor := tendsto_finiteQPoch_atTop q q hq
  have hright : Tendsto
      (fun N : ℕ => Upstream.finiteQPoch q q N *
        (∑ k ∈ Finset.range (N + 1), finiteSourceTerm q N k)) atTop
      (nhds (qPochhammerInfinity q q *
        (∑' k : ℕ, sourceInfiniteTerm q k))) :=
    hprefactor.mul (finiteSourceSum_tendsto q r hq hr)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N => (finiteWatsonEndpoint q r hq0 hq hr N).symm

/-! ## Identification of the paired theta limit -/

theorem ramanujanTheta_eq_theta_limit
    (q : ℂ) (hq : ‖q‖ < 1) :
    ramanujanTheta q (q ^ 2) =
      1 + ∑' m : ℕ, thetaPositiveTerm q m := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnatural : Summable (thetaNatTerm q (q ^ 3)) :=
    summable_thetaNatTerm q (q ^ 3) hq3
  have hnegative : Summable
      (fun n : ℕ => thetaNatTerm (q ^ 2) (q ^ 3) (n + 1)) :=
    (summable_nat_add_iff 1).2
      (summable_thetaNatTerm (q ^ 2) (q ^ 3) hq3)
  have hpositiveTail : Summable
      (fun n : ℕ => thetaNatTerm q (q ^ 3) (n + 1)) :=
    (summable_nat_add_iff 1).2 hnatural
  have hterms : ramanujanThetaTerm q (q ^ 2) =
      Int.rec (motive := fun _ => ℂ)
        (thetaNatTerm q (q ^ 3))
        (fun n => thetaNatTerm (q ^ 2) (q ^ 3) (n + 1)) := by
    funext z
    cases z with
    | ofNat n =>
        change ramanujanThetaTerm q (q ^ 2) (n : ℤ) =
          thetaNatTerm q (q ^ 3) n
        rw [ramanujanThetaTerm_natCast]
        rw [show q * q ^ 2 = q ^ 3 by ring]
    | negSucc n =>
        change ramanujanThetaTerm q (q ^ 2) (Int.negSucc n) =
          thetaNatTerm (q ^ 2) (q ^ 3) (n + 1)
        rw [show Int.negSucc n = -((n + 1 : ℕ) : ℤ) by omega,
          ramanujanThetaTerm_neg_natCast]
        rw [show q * q ^ 2 = q ^ 3 by ring]
  have htail :
      (∑' m : ℕ, thetaNatTerm q (q ^ 3) (m + 1)) +
          ∑' m : ℕ, thetaNatTerm (q ^ 2) (q ^ 3) (m + 1) =
        ∑' m : ℕ, thetaPositiveTerm q m := by
    rw [← hpositiveTail.tsum_add hnegative]
    apply tsum_congr
    intro m
    exact (thetaKernel_eq_thetaNatTerm_add q (m + 1)).symm
  unfold ramanujanTheta
  rw [hterms, tsum_int_rec hnatural hnegative,
    hnatural.tsum_eq_zero_add]
  rw [show thetaNatTerm q (q ^ 3) 0 = 1 by simp [thetaNatTerm],
    add_assoc, htail]

end RNotes.PartII.Chapter04.Entry_4_2_8.Watson


