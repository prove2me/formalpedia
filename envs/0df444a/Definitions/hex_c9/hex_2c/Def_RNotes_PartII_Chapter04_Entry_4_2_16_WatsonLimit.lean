-- Prove2me | Definitions.hex_c9.hex_2c.Def_RNotes_PartII_Chapter04_Entry_4_2_16_WatsonLimit
-- name    : RNotes_PartII_Chapter04_Entry_4_2_16_WatsonLimit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:49:25.021084+00:00
-- url     : https://prove2.me/theorems/c92cde39-5e42-5e8c-91ca-f2e52b757998
-- title:
--   Lost Notebook formalization support module PartII.Chapter04.Entry_4_2_16_WatsonLimit
-- statement:
--   Support module `RNotes.PartII.Chapter04.Entry_4_2_16_WatsonLimit` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 48 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter04.Entry_4_2_16_WatsonLimit of the rnote repository at 10f18208.

import Definitions.hex_c9.hex_dc.Def_RNotes_PartII_Chapter04_Entry_4_2_16_Watson
import Definitions.hex_ee.hex_9c.Def_RNotes_PartII_Chapter04_Entry_4_2_3

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 4.2.16: endpoint algebra and Watson limit

After the two reciprocal parameters reach their homogeneous endpoint, the
terminating parameter contributes the Euler cutoff ratio.  The `8phi7` side
has a second cutoff ratio from `(a*b*q;q)_(N+k)`; both ratios tend to one
before the finite identity becomes the two source series.
-/

namespace RNotes.PartII.Chapter04.Entry_4_2_16.Watson

open RNotes
open RNotes.Foundation.FiniteWatson
open RNotes.PartII.Chapter03.Entry_3_4_2
open RNotes.PartII.Chapter03.Entry_3_6_6.Watson
open Filter Topology
open scoped BigOperators

/-- The source exponent in the normalization produced by Watson's kernel. -/
def sourceExponent (n : ℕ) : ℕ :=
  3 * Nat.choose n 2 + 2 * n

theorem sourceExponent_eq_entry423 (n : ℕ) :
    sourceExponent n = Entry_4_2_3.sourceExponent n := by
  unfold sourceExponent Entry_4_2_3.sourceExponent
    RNotesQseries.triangular
  rw [RNotes.forward_triangular_eq_choose_add]
  omega

/-- The transformed coefficient at the homogeneous endpoint. -/
noncomputable def endpointFourTerm
    (a b q : ℂ) (N k : ℕ) : ℂ :=
  let A := a * b
  Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      q ^ (2 * Nat.choose k 2 + k) /
    (Upstream.finiteQPoch (-b * q) q k *
      Upstream.finiteQPoch (-a * q) q k *
      ((-(q⁻¹ ^ N / A)) ^ k * q ^ Nat.choose k 2))

/-- The unilateral summand on the left of Entry 4.2.16. -/
noncomputable def sourceInfiniteTerm (a b q : ℂ) (k : ℕ) : ℂ :=
  a ^ k * b ^ k * q ^ (k ^ 2) /
    (Upstream.finiteQPoch (-a * q) q k *
      Upstream.finiteQPoch (-b * q) q k)

/-- The Euler cutoff form of the transformed coefficient. -/
noncomputable def finiteSourceTerm
    (a b q : ℂ) (N k : ℕ) : ℂ :=
  (Upstream.finiteQPoch q q N /
      Upstream.finiteQPoch q q (N - k)) *
    sourceInfiniteTerm a b q k

/-- The `8phi7` coefficient after the reciprocal parameters reach infinity. -/
noncomputable def endpointEightTerm
    (a b q : ℂ) (N k : ℕ) : ℂ :=
  let A := a * b
  vwpContinuation A q k *
    (Upstream.finiteQPoch (-a) q k *
      Upstream.finiteQPoch (-b) q k *
      Upstream.finiteQPoch (q⁻¹ ^ N) q k *
      q ^ (2 * Nat.choose k 2) * (A * q ^ (N + 2)) ^ k) /
    (Upstream.finiteQPoch q q k *
      Upstream.finiteQPoch (-b * q) q k *
      Upstream.finiteQPoch (-a * q) q k *
      Upstream.finiteQPoch (A * q ^ (N + 1)) q k)

/-- The polynomial continuation of the source's right summand. -/
noncomputable def thetaInfiniteTerm (a b q : ℂ) (k : ℕ) : ℂ :=
  vwpContinuation (a * b) q k *
      Upstream.finiteQPoch (-a) q k *
      Upstream.finiteQPoch (-b) q k *
      (-1 : ℂ) ^ k * a ^ k * b ^ k * q ^ sourceExponent k /
    (Upstream.finiteQPoch q q k *
      Upstream.finiteQPoch (-b * q) q k *
      Upstream.finiteQPoch (-a * q) q k)

/-- The two finite product ratios left by the terminating parameter and the
shifted `(a*b*q;q)` denominator. -/
noncomputable def thetaCutoffCoefficient
    (a b q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    Upstream.finiteQPoch q q N *
      Upstream.finiteQPoch (a * b * q) q N /
      (Upstream.finiteQPoch q q (N - k) *
        Upstream.finiteQPoch (a * b * q) q (N + k))
  else
    0

/-- The zero-extended theta cutoff term, used so finite sums can be handled
as dominated infinite sums. -/
noncomputable def finiteThetaTerm
    (a b q : ℂ) (N k : ℕ) : ℂ :=
  thetaCutoffCoefficient a b q N k * thetaInfiniteTerm a b q k

theorem extendedPrefactor_endpoint_eq (a b q : ℂ) (N : ℕ) :
    extendedPrefactor a b q 0 N =
      Upstream.finiteQPoch (a * b * q) q N := by
  simp [extendedPrefactor, Upstream.finiteQPoch]

theorem extendedFourTerm_endpoint_eq
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N k : ℕ) :
    extendedFourTerm a b q 0 N k = endpointFourTerm a b q N k := by
  have hA0 : a * b ≠ 0 := mul_ne_zero hreg.a_ne hreg.b_ne
  have hqk := finiteEulerPochhammer_ne_zero q hq k
  have hhammer : Upstream.finiteQPochhammer q k ≠ 0 := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using hqk
  have hC : q⁻¹ ^ N / (a * b) ≠ 0 :=
    div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hA0
  have htri : q ^ Nat.choose k 2 ≠ 0 := pow_ne_zero _ hq0
  have hdeform :
      (-(q⁻¹ ^ N / (a * b))) ^ k * q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (neg_ne_zero.mpr hC)) htri
  have hhammerEq :
      Upstream.finiteQPochhammer q k = Upstream.finiteQPoch q q k := by
    simpa only using (RNotesQseries.qPoch_q_eq_qPochhammer q k).symm
  unfold extendedFourTerm endpointFourTerm
  dsimp only
  rw [scaledInverseParameterDeformation_at_zero]
  rw [show (0 : ℂ) ^ 2 = 0 by norm_num,
    scaledInverseParameterDeformation_at_zero]
  rw [hhammerEq]
  field_simp [hqk, hreg.negBq k, hreg.negAq k, hdeform]
  rw [show ((-1 : ℂ) ^ k) ^ 2 = 1 by
    rw [← pow_mul]
    norm_num [show k * 2 = 2 * k by omega]]
  rw [show (q ^ Nat.choose k 2) ^ 2 =
      q ^ (2 * Nat.choose k 2) by
    rw [← pow_mul]
    congr 1
    omega]
  ring

theorem endpointFourTerm_eq_finiteSourceTerm
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N k : ℕ) (hk : k ≤ N) :
    endpointFourTerm a b q N k = finiteSourceTerm a b q N k := by
  let A := a * b
  have hA0 : A ≠ 0 := mul_ne_zero hreg.a_ne hreg.b_ne
  have hPNk := finiteEulerPochhammer_ne_zero q hq (N - k)
  have hPN := finiteEulerPochhammer_ne_zero q hq N
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero _ hq0
  have hterm := terminatingParameter_cleared q hq0 N k hk
  have hden : q ^ (N * k) * Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    mul_ne_zero hqNk hPNk
  have hsolve :
      Upstream.finiteQPoch (q⁻¹ ^ N) q k =
        ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
          Upstream.finiteQPoch q q N) /
          (q ^ (N * k) * Upstream.finiteQPoch q q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have hqInv : (q⁻¹ ^ N) ^ k * q ^ (N * k) = 1 := by
    rw [← pow_mul, ← mul_pow, inv_mul_cancel₀ hq0, one_pow]
  have hAInv : A⁻¹ ^ k * A ^ k = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero k hA0)]
  have hcancel :
      q ^ (N * k) * (-(q⁻¹ ^ N / A)) ^ k * A ^ k =
        (-1 : ℂ) ^ k := by
    rw [show -(q⁻¹ ^ N / A) =
      (-1 : ℂ) * (q⁻¹ ^ N) * A⁻¹ by
        field_simp [hA0],
      mul_pow, mul_pow]
    calc
      q ^ (N * k) *
          (((-1 : ℂ) ^ k * (q⁻¹ ^ N) ^ k) * A⁻¹ ^ k) * A ^ k =
          (-1 : ℂ) ^ k * ((q⁻¹ ^ N) ^ k * q ^ (N * k)) *
            (A⁻¹ ^ k * A ^ k) := by ring
      _ = (-1 : ℂ) ^ k := by rw [hqInv, hAInv]; ring
  have hexponent : q ^ (2 * Nat.choose k 2 + k) = q ^ (k ^ 2) := by
    congr 1
    exact RNotes.PartII.Chapter01.Entry_1_7_6.two_choose_add_eq_sq k
  have hraw :
      (-(q⁻¹ ^ N / A)) ^ k * q ^ Nat.choose k 2 ≠ 0 :=
    mul_ne_zero
      (pow_ne_zero k (neg_ne_zero.mpr
        (div_ne_zero (pow_ne_zero N (inv_ne_zero hq0)) hA0)))
      (pow_ne_zero _ hq0)
  unfold endpointFourTerm finiteSourceTerm sourceInfiniteTerm
  dsimp only [A]
  rw [hsolve, hexponent]
  field_simp [hPNk, hPN, hqNk, hraw, hreg.negAq k, hreg.negBq k]
  have hcancel' :
      q ^ (N * k) * (-(q⁻¹ ^ N / (a * b))) ^ k *
          (a ^ k * b ^ k) = (-1 : ℂ) ^ k := by
    rw [← mul_pow]
    simpa only [A] using hcancel
  rw [← hcancel']
  field_simp [hq0, hreg.a_ne, hreg.b_ne,
    hreg.negAq k, hreg.negBq k]

theorem extendedEightTerm_endpoint_eq
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q)
    (N k : ℕ) :
    extendedEightTerm a b q 0 N k = endpointEightTerm a b q N k := by
  have hqk := finiteEulerPochhammer_ne_zero q hq k
  have htailTotal := hreg.abq (N + k)
  have htail :
      Upstream.finiteQPoch (a * b * q ^ (N + 1)) q k ≠ 0 := by
    have hsplit := finiteQPoch_add (a * b * q) q N k
    have hright :
        Upstream.finiteQPoch ((a * b * q) * q ^ N) q k ≠ 0 := by
      rw [hsplit] at htailTotal
      exact right_ne_zero_of_mul htailTotal
    convert hright using 1 <;> (try rfl)
    rw [pow_succ]
    ring
  unfold extendedEightTerm endpointEightTerm
  dsimp only
  rw [scaledInverseParameterDeformation_at_zero]
  simp only [mul_zero]
  rw [show Upstream.finiteQPoch (0 : ℂ) q k = 1 by
    simp [Upstream.finiteQPoch]]
  field_simp [hqk, hreg.negBq k, hreg.negAq k, htail]
  rw [show ((-1 : ℂ) ^ k) ^ 2 = 1 by
    rw [← pow_mul]
    norm_num [show k * 2 = 2 * k by omega]]
  rw [show (q ^ Nat.choose k 2) ^ 2 =
      q ^ (2 * Nat.choose k 2) by
    rw [← pow_mul]
    congr 1
    omega]
  ring

theorem endpointEightTerm_eq_finiteThetaTerm
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N k : ℕ) (hk : k ≤ N) :
    endpointEightTerm a b q N k = finiteThetaTerm a b q N k := by
  let A := a * b
  have hPN := finiteEulerPochhammer_ne_zero q hq N
  have hPNk := finiteEulerPochhammer_ne_zero q hq (N - k)
  have hqk := finiteEulerPochhammer_ne_zero q hq k
  have hPAN := hreg.abq N
  have hPANk := hreg.abq (N + k)
  have hPAN' : Upstream.finiteQPoch (A * q) q N ≠ 0 := by
    simpa only [A] using hPAN
  have hqNk : q ^ (N * k) ≠ 0 := pow_ne_zero _ hq0
  have hterm := terminatingParameter_cleared q hq0 N k hk
  have hden : q ^ (N * k) * Upstream.finiteQPoch q q (N - k) ≠ 0 :=
    mul_ne_zero hqNk hPNk
  have hsolve :
      Upstream.finiteQPoch (q⁻¹ ^ N) q k =
        ((-1 : ℂ) ^ k * q ^ Nat.choose k 2 *
          Upstream.finiteQPoch q q N) /
          (q ^ (N * k) * Upstream.finiteQPoch q q (N - k)) := by
    apply (eq_div_iff hden).2
    simpa [mul_assoc, mul_left_comm, mul_comm] using hterm
  have htailEq :
      Upstream.finiteQPoch (A * q ^ (N + 1)) q k =
        Upstream.finiteQPoch (A * q) q (N + k) /
          Upstream.finiteQPoch (A * q) q N := by
    apply (eq_div_iff hPAN').2
    have hadd := finiteQPoch_add (A * q) q N k
    convert hadd.symm using 1 <;> (try rfl)
    · rw [pow_succ]
      ring
  have harg :
      (A * q ^ (N + 2)) ^ k =
        A ^ k * q ^ (N * k) * q ^ (2 * k) := by
    rw [mul_pow, ← pow_mul]
    rw [show (N + 2) * k = N * k + 2 * k by ring, pow_add]
    ring
  have hexponent :
      q ^ Nat.choose k 2 * q ^ (2 * Nat.choose k 2) * q ^ (2 * k) =
        q ^ sourceExponent k := by
    rw [← pow_add, ← pow_add]
    congr 1
    unfold sourceExponent
    omega
  unfold endpointEightTerm finiteThetaTerm thetaCutoffCoefficient
    thetaInfiniteTerm
  dsimp only [A] at htailEq harg ⊢
  rw [if_pos hk, hsolve, htailEq, harg]
  simp only [Nat.add_comm N k]
  field_simp [hPN, hPNk, hqk, hPAN, hPANk, hqNk,
    hreg.negAq k, hreg.negBq k]
  rw [← hexponent]
  rw [mul_pow]
  ring

theorem extendedFourSum_endpoint_eq
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N : ℕ) :
    extendedFourSum a b q 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteSourceTerm a b q N k := by
  unfold extendedFourSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedFourTerm_endpoint_eq a b q hq0 hq hreg,
    endpointFourTerm_eq_finiteSourceTerm a b q hq0 hq hreg N k hkN]

theorem extendedEightSum_endpoint_eq
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N : ℕ) :
    extendedEightSum a b q 0 N =
      ∑ k ∈ Finset.range (N + 1), finiteThetaTerm a b q N k := by
  unfold extendedEightSum
  apply Finset.sum_congr rfl
  intro k hk
  have hkN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  rw [extendedEightTerm_endpoint_eq a b q hq hreg,
    endpointEightTerm_eq_finiteThetaTerm a b q hq0 hq hreg N k hkN]

/-- The source-shaped finite identity before the termination index tends to
infinity. -/
theorem finiteWatsonEndpoint
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm a b q N k) =
      Upstream.finiteQPoch (a * b * q) q N *
        ∑ k ∈ Finset.range (N + 1), finiteSourceTerm a b q N k := by
  rw [← extendedEightSum_endpoint_eq a b q hq0 hq hreg,
    ← extendedFourSum_endpoint_eq a b q hq0 hq hreg,
    ← extendedPrefactor_endpoint_eq]
  exact extendedFiniteIdentity_endpoint a b q hq0 hq hreg N

/-! ## Dominated convergence of the two cutoff sums -/

theorem sourceWeight_eq_thetaNatTerm (a b q : ℂ) (k : ℕ) :
    a ^ k * b ^ k * q ^ (k ^ 2) =
      thetaNatTerm (a * b * q) (q ^ 2) k := by
  simpa [mul_pow] using
    Entry_4_2_1.quadraticWeight_eq_thetaNatTerm (a * b) q k

theorem sourceInfiniteTerm_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    Summable (sourceInfiniteTerm a b q) := by
  have hq2 : ‖q ^ 2‖ < 1 :=
    RNotes.PartII.Chapter01.Heine.norm_sq_lt_one q hq
  have haInf : qPochhammerInfinity (-a * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-a * q) q hq hreg.negAq
  have hbInf : qPochhammerInfinity (-b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-b * q) q hq hreg.negBq
  obtain ⟨Ca, hCa⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-a * q) q hq haInf
  obtain ⟨Cb, hCb⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-b * q) q hq hbInf
  have hCa0 : 0 ≤ Ca :=
    (norm_nonneg (Upstream.finiteQPoch (-a * q) q 0)⁻¹).trans (hCa 0)
  have hCb0 : 0 ≤ Cb :=
    (norm_nonneg (Upstream.finiteQPoch (-b * q) q 0)⁻¹).trans (hCb 0)
  have hmajor : Summable (fun k : ℕ =>
      (Ca * Cb) * ‖thetaNatTerm (a * b * q) (q ^ 2) k‖) :=
    (summable_thetaNatTerm (a * b * q) (q ^ 2) hq2).norm.mul_left
      (Ca * Cb)
  apply hmajor.of_norm_bounded
  intro k
  rw [sourceInfiniteTerm, sourceWeight_eq_thetaNatTerm,
    div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul]
  calc
    ‖thetaNatTerm (a * b * q) (q ^ 2) k‖ *
          (‖(Upstream.finiteQPoch (-b * q) q k)⁻¹‖ *
            ‖(Upstream.finiteQPoch (-a * q) q k)⁻¹‖) ≤
        ‖thetaNatTerm (a * b * q) (q ^ 2) k‖ * (Cb * Ca) := by
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hCb k) (hCa k) (norm_nonneg _) hCb0)
        (norm_nonneg _)
    _ = (Ca * Cb) * ‖thetaNatTerm (a * b * q) (q ^ 2) k‖ := by ring

theorem homogeneousPoch_ab_right
    (a b q : ℂ) (hb : b ≠ 0) (k : ℕ) :
    Entry_4_2_3.homogeneousPoch (a * b) b q k =
      Upstream.finiteQPoch (-a) q k * b ^ k := by
  rw [← Entry_4_2_3.literalPoch_mul_pow_eq_homogeneousPoch
    (a * b) b q hb k]
  congr 2
  field_simp [hb]

theorem homogeneousPoch_ab_left
    (a b q : ℂ) (ha : a ≠ 0) (k : ℕ) :
    Entry_4_2_3.homogeneousPoch (a * b) a q k =
      Upstream.finiteQPoch (-b) q k * a ^ k := by
  rw [← Entry_4_2_3.literalPoch_mul_pow_eq_homogeneousPoch
    (a * b) a q ha k]
  congr 2
  field_simp [ha]

theorem thetaInfiniteTerm_eq_entry423
    (a b q : ℂ) (hreg : StaticRegular a b q) (k : ℕ) :
    thetaInfiniteTerm a b q k =
      Entry_4_2_3.rightTerm (a * b) b a q k / (1 - a * b) := by
  unfold thetaInfiniteTerm Entry_4_2_3.rightTerm
  rw [vwpContinuation_eq_standard (a * b) q hreg.one_sub_ab_ne k,
    homogeneousPoch_ab_right a b q hreg.b_ne,
    homogeneousPoch_ab_left a b q hreg.a_ne]
  rw [sourceExponent_eq_entry423]
  simp only [div_eq_mul_inv]
  ring

theorem thetaInfiniteTerm_summable
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    Summable (thetaInfiniteTerm a b q) := by
  have hbDen : Entry_4_2_3.DenominatorAdmissible b q := by
    intro n
    simpa [Entry_4_2_3.DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hreg.negBq n
  have haDen : Entry_4_2_3.DenominatorAdmissible a q := by
    intro n
    simpa [Entry_4_2_3.DenominatorAdmissible,
      Chapter01.Entry_1_3_2.DenominatorAdmissible] using hreg.negAq n
  have hsum := Entry_4_2_3.rightTerm_summable
    (a * b) b a q hq hbDen haDen
  exact (hsum.mul_left ((1 - a * b)⁻¹)).congr fun k => by
    rw [thetaInfiniteTerm_eq_entry423 a b q hreg k]
    simp only [div_eq_mul_inv]
    ring

/-- The Euler prefix ratio created by the terminating parameter, extended by
zero outside the finite summation range. -/
noncomputable def eulerCutoffCoeff (q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    Upstream.finiteQPoch q q N /
      Upstream.finiteQPoch q q (N - k)
  else
    0

theorem eulerCutoffCoeff_tendsto
    (q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => eulerCutoffCoeff q N k) atTop (nhds 1) := by
  have hInf := eulerPochhammerInfinity_ne_zero q hq
  have hP := tendsto_finiteQPoch_atTop q q hq
  have hmain := hP.div
    (hP.comp (Filter.tendsto_sub_atTop_nat k)) hInf
  have hevent : ∀ᶠ N : ℕ in atTop,
      eulerCutoffCoeff q N k =
        Upstream.finiteQPoch q q N /
          Upstream.finiteQPoch q q (N - k) := by
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [eulerCutoffCoeff, hN]
  rw [← div_self hInf]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem exists_eulerCutoffCoeff_norm_bound
    (q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖eulerCutoffCoeff q N k‖ ≤ C := by
  have hInf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cnum, hCnum⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound q q hq hInf
  have hCnum0 : 0 ≤ Cnum :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)).trans (hCnum 0)
  have hCinv0 : 0 ≤ Cinv :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv 0)
  refine ⟨Cnum * Cinv, mul_nonneg hCnum0 hCinv0, fun N k => ?_⟩
  unfold eulerCutoffCoeff
  split_ifs
  · rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hCnum N) (hCinv (N - k))
      (norm_nonneg _) hCnum0
  · simpa using mul_nonneg hCnum0 hCinv0

noncomputable def sourceCutoffTerm
    (a b q : ℂ) (N k : ℕ) : ℂ :=
  eulerCutoffCoeff q N k * sourceInfiniteTerm a b q k

/-- The shifted `(a*b*q;q)` prefix ratio left on the theta side, again
zero-extended past the terminating index. -/
noncomputable def tailCutoffCoeff
    (a b q : ℂ) (N k : ℕ) : ℂ :=
  if k ≤ N then
    Upstream.finiteQPoch (a * b * q) q N /
      Upstream.finiteQPoch (a * b * q) q (N + k)
  else
    0

theorem tailCutoffCoeff_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q)
    (k : ℕ) :
    Tendsto (fun N : ℕ => tailCutoffCoeff a b q N k) atTop (nhds 1) := by
  have hInf : qPochhammerInfinity (a * b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * b * q) q hq hreg.abq
  have hP := tendsto_finiteQPoch_atTop (a * b * q) q hq
  have hmain := hP.div (hP.comp (tendsto_add_atTop_nat k)) hInf
  have hevent : ∀ᶠ N : ℕ in atTop,
      tailCutoffCoeff a b q N k =
        Upstream.finiteQPoch (a * b * q) q N /
          Upstream.finiteQPoch (a * b * q) q (N + k) := by
    filter_upwards [eventually_ge_atTop k] with N hN
    simp [tailCutoffCoeff, hN]
  rw [← div_self hInf]
  exact hmain.congr' (hevent.mono fun _ h => h.symm)

theorem exists_tailCutoffCoeff_norm_bound
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N k : ℕ, ‖tailCutoffCoeff a b q N k‖ ≤ C := by
  have hInf : qPochhammerInfinity (a * b * q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (a * b * q) q hq hreg.abq
  obtain ⟨Cnum, hCnum⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound
      (a * b * q) q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (a * b * q) q hq hInf
  have hCnum0 : 0 ≤ Cnum :=
    (norm_nonneg (Upstream.finiteQPoch (a * b * q) q 0)).trans (hCnum 0)
  have hCinv0 : 0 ≤ Cinv :=
    (norm_nonneg (Upstream.finiteQPoch (a * b * q) q 0)⁻¹).trans (hCinv 0)
  refine ⟨Cnum * Cinv, mul_nonneg hCnum0 hCinv0, fun N k => ?_⟩
  unfold tailCutoffCoeff
  split_ifs
  · rw [div_eq_mul_inv, norm_mul]
    exact mul_le_mul (hCnum N) (hCinv (N + k))
      (norm_nonneg _) hCnum0
  · simp only [norm_zero]
    exact mul_nonneg hCnum0 hCinv0

theorem thetaCutoffCoefficient_eq
    (a b q : ℂ) (N k : ℕ) :
    thetaCutoffCoefficient a b q N k =
      eulerCutoffCoeff q N k * tailCutoffCoeff a b q N k := by
  by_cases hk : k ≤ N
  · simp [thetaCutoffCoefficient, eulerCutoffCoeff, tailCutoffCoeff, hk,
      div_eq_mul_inv]
    ring
  · simp [thetaCutoffCoefficient, eulerCutoffCoeff, tailCutoffCoeff, hk]

theorem thetaCutoffCoefficient_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q)
    (k : ℕ) :
    Tendsto (fun N : ℕ => thetaCutoffCoefficient a b q N k) atTop
      (nhds 1) := by
  simpa only [thetaCutoffCoefficient_eq, one_mul] using
    (eulerCutoffCoeff_tendsto q hq k).mul
      (tailCutoffCoeff_tendsto a b q hq hreg k)

theorem exists_thetaCutoffCoefficient_norm_bound
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ N k : ℕ, ‖thetaCutoffCoefficient a b q N k‖ ≤ C := by
  obtain ⟨Cq, hCq0, hCq⟩ := exists_eulerCutoffCoeff_norm_bound q hq
  obtain ⟨Ca, hCa0, hCa⟩ :=
    exists_tailCutoffCoeff_norm_bound a b q hq hreg
  refine ⟨Cq * Ca, mul_nonneg hCq0 hCa0, fun N k => ?_⟩
  rw [thetaCutoffCoefficient_eq, norm_mul]
  exact mul_le_mul (hCq N k) (hCa N k) (norm_nonneg _) hCq0

theorem sourceCutoffTerm_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (k : ℕ) :
    Tendsto (fun N : ℕ => sourceCutoffTerm a b q N k) atTop
      (nhds (sourceInfiniteTerm a b q k)) := by
  simpa [sourceCutoffTerm] using
    (eulerCutoffCoeff_tendsto q hq k).mul_const
      (sourceInfiniteTerm a b q k)

theorem sourceCutoffTerm_tsum_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, sourceCutoffTerm a b q N k) atTop
      (nhds (∑' k : ℕ, sourceInfiniteTerm a b q k)) := by
  obtain ⟨C, _hC0, hC⟩ := exists_eulerCutoffCoeff_norm_bound q hq
  have hbound : Summable
      (fun k : ℕ => C * ‖sourceInfiniteTerm a b q k‖) :=
    (sourceInfiniteTerm_summable a b q hq hreg).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => sourceCutoffTerm_tendsto a b q hq k)
  exact Eventually.of_forall fun N k => by
    rw [sourceCutoffTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k)
      (norm_nonneg (sourceInfiniteTerm a b q k))

theorem thetaCutoffTerm_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q)
    (k : ℕ) :
    Tendsto (fun N : ℕ => finiteThetaTerm a b q N k) atTop
      (nhds (thetaInfiniteTerm a b q k)) := by
  simpa [finiteThetaTerm] using
    (thetaCutoffCoefficient_tendsto a b q hq hreg k).mul_const
      (thetaInfiniteTerm a b q k)

theorem thetaCutoffTerm_tsum_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    Tendsto (fun N : ℕ => ∑' k : ℕ, finiteThetaTerm a b q N k) atTop
      (nhds (∑' k : ℕ, thetaInfiniteTerm a b q k)) := by
  obtain ⟨C, _hC0, hC⟩ :=
    exists_thetaCutoffCoefficient_norm_bound a b q hq hreg
  have hbound : Summable
      (fun k : ℕ => C * ‖thetaInfiniteTerm a b q k‖) :=
    (thetaInfiniteTerm_summable a b q hq hreg).norm.mul_left C
  apply tendsto_tsum_of_dominated_convergence hbound
    (fun k => thetaCutoffTerm_tendsto a b q hq hreg k)
  exact Eventually.of_forall fun N k => by
    rw [finiteThetaTerm, norm_mul]
    exact mul_le_mul_of_nonneg_right (hC N k)
      (norm_nonneg (thetaInfiniteTerm a b q k))

theorem finiteSourceSum_eq_cutoff_tsum
    (a b q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteSourceTerm a b q N k) =
      ∑' k : ℕ, sourceCutoffTerm a b q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  · apply Finset.sum_congr rfl
    intro k hk
    have hkN : k ≤ N := by
      have := Finset.mem_range.mp hk
      omega
    simp [finiteSourceTerm, sourceCutoffTerm, eulerCutoffCoeff, hkN,
      div_eq_mul_inv]
  · intro k hk
    have hkN : ¬k ≤ N := by
      intro hle
      apply hk
      exact Finset.mem_range.mpr (by omega)
    simp [sourceCutoffTerm, eulerCutoffCoeff, hkN]

theorem finiteThetaSum_eq_cutoff_tsum
    (a b q : ℂ) (N : ℕ) :
    (∑ k ∈ Finset.range (N + 1), finiteThetaTerm a b q N k) =
      ∑' k : ℕ, finiteThetaTerm a b q N k := by
  rw [tsum_eq_sum (s := Finset.range (N + 1))]
  intro k hk
  have hkN : ¬k ≤ N := by
    intro hle
    apply hk
    exact Finset.mem_range.mpr (by omega)
  simp [finiteThetaTerm, thetaCutoffCoefficient, hkN]

theorem finiteSourceSum_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    Tendsto
      (fun N : ℕ =>
        ∑ k ∈ Finset.range (N + 1), finiteSourceTerm a b q N k)
      atTop (nhds (∑' k : ℕ, sourceInfiniteTerm a b q k)) := by
  simpa only [finiteSourceSum_eq_cutoff_tsum a b q] using
    sourceCutoffTerm_tsum_tendsto a b q hq hreg

theorem finiteThetaSum_tendsto
    (a b q : ℂ) (hq : ‖q‖ < 1) (hreg : StaticRegular a b q) :
    Tendsto
      (fun N : ℕ =>
        ∑ k ∈ Finset.range (N + 1), finiteThetaTerm a b q N k)
      atTop (nhds (∑' k : ℕ, thetaInfiniteTerm a b q k)) := by
  simpa only [finiteThetaSum_eq_cutoff_tsum a b q] using
    thetaCutoffTerm_tsum_tendsto a b q hq hreg

/-- The two-parameter Watson limit on its explicitly regular locus. -/
theorem watsonLimitIdentity
    (a b q : ℂ) (hq0 : q ≠ 0) (hq : ‖q‖ < 1)
    (hreg : StaticRegular a b q) :
    (∑' k : ℕ, thetaInfiniteTerm a b q k) =
      qPochhammerInfinity (a * b * q) q *
        ∑' k : ℕ, sourceInfiniteTerm a b q k := by
  have hleft := finiteThetaSum_tendsto a b q hq hreg
  have hprefactor := tendsto_finiteQPoch_atTop (a * b * q) q hq
  have hright := hprefactor.mul (finiteSourceSum_tendsto a b q hq hreg)
  apply tendsto_nhds_unique hleft
  apply hright.congr'
  exact Eventually.of_forall fun N =>
    (finiteWatsonEndpoint a b q hq0 hq hreg N).symm

@[simp] theorem sourceInfiniteTerm_q_zero_zero (a b : ℂ) :
    sourceInfiniteTerm a b 0 0 = 1 := by
  simp [sourceInfiniteTerm, Upstream.finiteQPoch]

@[simp] theorem sourceInfiniteTerm_q_zero_succ
    (a b : ℂ) (n : ℕ) :
    sourceInfiniteTerm a b 0 (n + 1) = 0 := by
  have hexponent : (n + 1) ^ 2 ≠ 0 := by positivity
  simp [sourceInfiniteTerm, Upstream.finiteQPoch]

@[simp] theorem thetaInfiniteTerm_q_zero_zero (a b : ℂ) :
    thetaInfiniteTerm a b 0 0 = 1 := by
  simp [thetaInfiniteTerm, sourceExponent, vwpContinuation,
    Upstream.finiteQPoch]

@[simp] theorem thetaInfiniteTerm_q_zero_succ
    (a b : ℂ) (n : ℕ) :
    thetaInfiniteTerm a b 0 (n + 1) = 0 := by
  have hexponent : sourceExponent (n + 1) ≠ 0 := by
    unfold sourceExponent
    omega
  simp [thetaInfiniteTerm, hexponent, Upstream.finiteQPoch]

@[simp] theorem sourceInfiniteSeries_q_zero (a b : ℂ) :
    (∑' n : ℕ, sourceInfiniteTerm a b 0 n) = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

@[simp] theorem thetaInfiniteSeries_q_zero (a b : ℂ) :
    (∑' n : ℕ, thetaInfiniteTerm a b 0 n) = 1 := by
  rw [tsum_eq_single 0]
  · simp
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    simp

end RNotes.PartII.Chapter04.Entry_4_2_16.Watson


