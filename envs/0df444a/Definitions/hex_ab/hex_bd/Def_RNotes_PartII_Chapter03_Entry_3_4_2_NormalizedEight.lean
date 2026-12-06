-- Prove2me | Definitions.hex_ab.hex_bd.Def_RNotes_PartII_Chapter03_Entry_3_4_2_NormalizedEight
-- name    : RNotes_PartII_Chapter03_Entry_3_4_2_NormalizedEight
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T06:39:23.04702+00:00
-- url     : https://prove2.me/theorems/abbd8e9b-e37f-593d-a321-175a2281e2df
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_2_NormalizedEight
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_2_NormalizedEight` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_2_NormalizedEight of the rnote repository at 10f18208.

import Definitions.hex_c8.hex_af.Def_RNotes_PartII_Chapter03_Entry_3_4_2_NormalizedFour
import Definitions.hex_de.hex_67.Def_RNotes_PartII_Chapter03_Entry_3_4_2_GenericTauCapstone

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Entry 3.4.2: exact normalization of the endpoint `8phi7` sum

This file identifies the literal central normalization of the finite
endpoint `8phi7` sum with the positive and strict-negative Cauchy
corrections for the reciprocal Bailey theta family.  Unlike the exploratory
homogeneous deformation in `Entry_3_4_2_GenericTauCapstone.lean`, the
endpoint core here is the monomial `centeredBaileyThetaTerm342` itself.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_2

open RNotes
open RNotes.PartII.Chapter03.Entry_3_4_1
open Chapter02.LimitingSearsThomae
open Filter Topology

/-! ## A cancellation-free endpoint coefficient -/

/-- Numerator of the specialized endpoint `8phi7` coefficient. -/
noncomputable def entryEndpointEightRawNum342
    (a q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * N)
  let b := (a * Q) * Q⁻¹ ^ N
  let c := (a * q) * Q⁻¹ ^ N
  let e := (-a * q) * Q⁻¹ ^ N
  (1 - s * Q ^ (2 * k)) *
    Upstream.finiteQPoch s Q k *
    Upstream.finiteQPoch b Q k *
    Upstream.finiteQPoch c Q k *
    ((-1 : ℂ) ^ k * Q ^ Nat.choose k 2) *
    Upstream.finiteQPoch e Q k *
    Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q k *
    (-a * Q ^ (N + 2)) ^ k

/-- Denominator of the specialized endpoint `8phi7` coefficient. -/
noncomputable def entryEndpointEightRawDen342
    (a q : ℂ) (N k : ℕ) : ℂ :=
  let Q := q ^ 2
  let s := (a ^ 2 * Q) * Q⁻¹ ^ (2 * N)
  let b := (a * Q) * Q⁻¹ ^ N
  let c := (a * q) * Q⁻¹ ^ N
  let e := (-a * q) * Q⁻¹ ^ N
  (1 - s) *
    Upstream.finiteQPoch Q Q k *
    Upstream.finiteQPoch b Q k *
    Upstream.finiteQPoch (c * Q) Q k *
    Upstream.finiteQPoch (e * Q) Q k *
    Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q k

private theorem entryEndpointEightRawQuotient_algebra342
    {K : Type*} [Field K]
    (V W U₁ U₂ U₃ U₄ U₅ U₆ D₁ D₂ D₃ D₄ D₅ Z : K) :
    V / W * ((U₁ * U₂ * U₃ * U₄ * U₅ * U₆) /
        (D₁ * D₂ * D₃ * D₄ * D₅)) * Z =
      (V * U₁ * U₂ * U₃ * U₄ * U₅ * U₆ * Z) /
        (W * D₁ * D₂ * D₃ * D₄ * D₅) := by
  ring

private theorem choose_add_two342 (u v : ℕ) :
    Nat.choose (u + v) 2 =
      Nat.choose u 2 + u * v + Nat.choose v 2 := by
  induction v with
  | zero => simp
  | succ v ih =>
      rw [Nat.add_succ, RNotes.choose_two_succ,
        RNotes.choose_two_succ, ih]
      ring

/-- The displayed endpoint coefficient is its cancellation-free quotient. -/
theorem entryEndpointEightPhiTerm_eq_raw342
    (a q : ℂ) (N k : ℕ) :
    entryEndpointEightPhiTerm a q N k =
      entryEndpointEightRawNum342 a q N k /
        entryEndpointEightRawDen342 a q N k := by
  unfold entryEndpointEightPhiTerm entryEndpointEightRawNum342
    entryEndpointEightRawDen342
  dsimp only
  exact entryEndpointEightRawQuotient_algebra342 _ _ _ _ _ _ _ _
    _ _ _ _ _ _

/-! ## Positive centered split -/

/-- Numerator tail left after moving from the central index `N` to `N+n`. -/
noncomputable def entryEndpointEightPositiveNum342
    (a q : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  (1 - A₂ * Q ^ (2 * n)) *
    Upstream.finiteQPoch (A₂ * Q⁻¹ ^ N) Q n *
    Upstream.finiteQPoch (a * Q) Q n *
    Upstream.finiteQPoch (a * q) Q n *
    ((-1 : ℂ) ^ n * Q ^ (N * n + Nat.choose n 2)) *
    Upstream.finiteQPoch (-a * q) Q n *
    Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
    (-a * Q ^ (N + 2)) ^ n

/-- Denominator tail left after moving from the central index `N` to `N+n`. -/
noncomputable def entryEndpointEightPositiveDen342
    (a q : ℂ) (N n : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
    Upstream.finiteQPoch (a * Q) Q n *
    Upstream.finiteQPoch (a * q * Q) Q n *
    Upstream.finiteQPoch (-a * q * Q) Q n *
    Upstream.finiteQPoch (A₂ * Q ^ (N + 1)) Q n

/-- Positive split of the endpoint numerator, with the central
very-well-poised factor kept explicit. -/
theorem entryEndpointEightRawNum342_pos_split
    (a q : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryEndpointEightRawNum342 a q N (N + n) *
        (1 - a ^ 2 * q ^ 2) =
      entryEndpointEightRawNum342 a q N N *
        entryEndpointEightPositiveNum342 a q N n := by
  let Q : ℂ := q ^ 2
  let A₂ : ℂ := a ^ 2 * Q
  let s : ℂ := A₂ * Q⁻¹ ^ (2 * N)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hcancel : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hcancel₂ : Q⁻¹ ^ (2 * N) * Q ^ (2 * N) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ)]
  have hsN : s * Q ^ N = A₂ * Q⁻¹ ^ N := by
    dsimp [s]
    rw [show 2 * N = N + N by omega, pow_add]
    calc
      (A₂ * (Q⁻¹ ^ N * Q⁻¹ ^ N)) * Q ^ N =
          A₂ * Q⁻¹ ^ N * (Q⁻¹ ^ N * Q ^ N) := by ring
      _ = A₂ * Q⁻¹ ^ N := by rw [hcancel]; ring
  have hbN : ((a * Q) * Q⁻¹ ^ N) * Q ^ N = a * Q := by
    rw [mul_assoc, hcancel, mul_one]
  have hcN : ((a * q) * Q⁻¹ ^ N) * Q ^ N = a * q := by
    rw [mul_assoc, hcancel, mul_one]
  have heN : ((-a * q) * Q⁻¹ ^ N) * Q ^ N = -a * q := by
    rw [mul_assoc, hcancel, mul_one]
  have htN : Q⁻¹ ^ (2 * N) * Q ^ N = Q⁻¹ ^ N := by
    rw [show 2 * N = N + N by omega, pow_add, mul_assoc,
      hcancel, mul_one]
  have hvwpN : s * Q ^ (2 * N) = A₂ := by
    dsimp [s]
    rw [mul_assoc, hcancel₂, mul_one]
  have hchoose := choose_add_two342 N n
  have hvwp : s * Q ^ (2 * (N + n)) = A₂ * Q ^ (2 * n) := by
    rw [show 2 * (N + n) = 2 * N + 2 * n by omega, pow_add]
    calc
      s * (Q ^ (2 * N) * Q ^ (2 * n)) =
          (s * Q ^ (2 * N)) * Q ^ (2 * n) := by ring
      _ = A₂ * Q ^ (2 * n) := by rw [hvwpN]
  unfold entryEndpointEightRawNum342 entryEndpointEightPositiveNum342
  dsimp only
  rw [finiteQPoch_add s Q N n,
    finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q N n,
    hsN, hbN, hcN, heN, htN, hvwp, hvwpN, pow_add, hchoose]
  dsimp [s, A₂, Q]
  ring

/-- Positive split of the endpoint denominator. -/
theorem entryEndpointEightRawDen342_pos_split
    (a q : ℂ) (N n : ℕ) (hq : q ≠ 0) :
    entryEndpointEightRawDen342 a q N (N + n) =
      entryEndpointEightRawDen342 a q N N *
        entryEndpointEightPositiveDen342 a q N n := by
  let Q : ℂ := q ^ 2
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hcancel : Q⁻¹ ^ N * Q ^ N = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero N hQ)]
  have hQshift : Q * Q ^ N = Q ^ (N + 1) := by rw [pow_succ']
  have hb : ((a * Q) * Q⁻¹ ^ N) * Q ^ N = a * Q := by
    rw [mul_assoc, hcancel, mul_one]
  have hc : (((a * q) * Q⁻¹ ^ N) * Q) * Q ^ N = a * q * Q := by
    rw [show ((a * q) * Q⁻¹ ^ N) * Q * Q ^ N =
      (a * q) * (Q⁻¹ ^ N * Q ^ N) * Q by ring, hcancel]
    ring
  have he : (((-a * q) * Q⁻¹ ^ N) * Q) * Q ^ N = -a * q * Q := by
    rw [show ((-a * q) * Q⁻¹ ^ N) * Q * Q ^ N =
      (-a * q) * (Q⁻¹ ^ N * Q ^ N) * Q by ring, hcancel]
    ring
  have hlast : (a ^ 2 * Q ^ 2) * Q ^ N =
      (a ^ 2 * Q) * Q ^ (N + 1) := by
    rw [pow_succ']
    ring
  unfold entryEndpointEightRawDen342 entryEndpointEightPositiveDen342
  dsimp only
  rw [finiteQPoch_add Q Q N n,
    finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q N n,
    finiteQPoch_add (((a * q) * Q⁻¹ ^ N) * Q) Q N n,
    finiteQPoch_add (((-a * q) * Q⁻¹ ^ N) * Q) Q N n,
    finiteQPoch_add (a ^ 2 * Q ^ 2) Q N n,
    hQshift, hb, hc, he, hlast]
  dsimp [Q]
  ring

/-! ## Positive theta-correction bridge -/

/-- The scalar balance in the positive centered split. -/
private theorem entryEndpointEight_positive_scalar342
    (a q : ℂ) (N n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    ((-1 : ℂ) ^ n * (q ^ 2) ^ (N * n + Nat.choose n 2)) *
          (-a * (q ^ 2) ^ (N + 2)) ^ n *
          (q ^ 2) ^ (2 * Nat.choose n 2) =
      a ^ (3 * n) * q ^ (3 * n * (n + 1)) *
        (((q ^ 2) ^ N / (a ^ 2 * (q ^ 2))) ^ n *
          ((q ^ 2) ^ N) ^ n) := by
  let Q : ℂ := q ^ 2
  have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one n)
  have hquad : n * (n + 1) = 2 * n + 2 * Nat.choose n 2 := by
    by_cases hn : n = 0
    · simp [hn]
    · have hpred : n - 1 + 2 = n + 1 := by omega
      calc
        n * (n + 1) = n * ((n - 1) + 2) := by rw [hpred]
        _ = n * (n - 1) + 2 * n := by ring
        _ = 2 * Nat.choose n 2 + 2 * n := by rw [← hchoose]
        _ = 2 * n + 2 * Nat.choose n 2 := by ring
  have htheta : q ^ (3 * n * (n + 1)) =
      Q ^ (3 * n + 3 * Nat.choose n 2) := by
    dsimp [Q]
    rw [← pow_mul]
    congr 1
    calc
      3 * n * (n + 1) = 3 * (n * (n + 1)) := by ring
      _ = 3 * (2 * n + 2 * Nat.choose n 2) := by rw [hquad]
      _ = 2 * (3 * n + 3 * Nat.choose n 2) := by ring
  have hsign : (-1 : ℂ) ^ n * (-a) ^ n = a ^ n := by
    rw [← mul_pow]
    congr 1
    ring
  have hleft :
      ((-1 : ℂ) ^ n * Q ^ (N * n + Nat.choose n 2)) *
          (-a * Q ^ (N + 2)) ^ n *
          Q ^ (2 * Nat.choose n 2) =
        a ^ n * Q ^ (2 * N * n + 2 * n + 3 * Nat.choose n 2) := by
    have hpow₁ : (Q ^ (N + 2)) ^ n = Q ^ ((N + 2) * n) :=
      (pow_mul Q (N + 2) n).symm
    rw [mul_pow, hpow₁]
    rw [show
      ((-1 : ℂ) ^ n * Q ^ (N * n + Nat.choose n 2)) *
            ((-a) ^ n * Q ^ ((N + 2) * n)) *
            Q ^ (2 * Nat.choose n 2) =
          ((-1 : ℂ) ^ n * (-a) ^ n) *
            (Q ^ (N * n + Nat.choose n 2) *
              Q ^ ((N + 2) * n) * Q ^ (2 * Nat.choose n 2)) by ring,
      hsign, ← pow_add, ← pow_add]
    congr 1
    ring
  rw [show q ^ 2 = Q by rfl, hleft, htheta]
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have ha₂ : (a ^ 2) ^ n = a ^ (2 * n) :=
    (pow_mul a 2 n).symm
  have hQN : (Q ^ N) ^ n = Q ^ (N * n) :=
    (pow_mul Q N n).symm
  rw [div_pow, mul_pow, ha₂, hQN]
  have ha_pow : a ^ n * a ^ (2 * n) = a ^ (3 * n) := by
    rw [← pow_add]
    congr 1
    ring
  have hq_pow :
      Q ^ (2 * N * n + 2 * n + 3 * Nat.choose n 2) * Q ^ n =
        Q ^ (3 * n + 3 * Nat.choose n 2) *
          (Q ^ (N * n) * Q ^ (N * n)) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    ring
  have hden : a ^ (2 * n) * Q ^ n ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hQ)
  field_simp [hden]
  calc
    a ^ n * Q ^ (2 * N * n + 2 * n + 3 * Nat.choose n 2) *
          a ^ (2 * n) * Q ^ n =
        (a ^ n * a ^ (2 * n)) *
          (Q ^ (2 * N * n + 2 * n + 3 * Nat.choose n 2) * Q ^ n) := by
            ring
    _ = a ^ (3 * n) *
        (Q ^ (3 * n + 3 * Nat.choose n 2) *
          (Q ^ (N * n) * Q ^ (N * n))) := by rw [ha_pow, hq_pow]
    _ = _ := by ring

/- The positive tail equals the reciprocal-theta monomial times the two
Cauchy deformations, in a denominator-free form. -/
set_option maxHeartbeats 500000 in
theorem entryEndpointEightPositive342_cleared
    (a q : ℂ) (N n : ℕ) (ha : a ≠ 0) (hq : q ≠ 0) :
    entryEndpointEightPositiveNum342 a q N n *
        ((q ^ 2) ^ (2 * Nat.choose n 2) *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
          Upstream.finiteQPoch
            ((a ^ 2 * q ^ 2) * (q ^ 2) ^ (N + 1)) (q ^ 2) n) =
      (1 - a ^ 2 * q ^ 2) *
        (a ^ (3 * n) * q ^ (3 * n * (n + 1)) *
          (inverseParameterDeformation (q ^ 2)
              ((q ^ 2) ^ N / (a ^ 2 * q ^ 2)) n *
            inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) n)) *
        entryEndpointEightPositiveDen342 a q N n := by
  let Q : ℂ := q ^ 2
  let A₂ : ℂ := a ^ 2 * Q
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hA₂ : A₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hQ
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have hQNA₂ : Q ^ N / A₂ ≠ 0 := div_ne_zero hQN hA₂
  have hD₁ := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N / A₂) hQNA₂ n
  have hD₂ := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N) hQN n
  have hinv₁ : 1 / (Q ^ N / A₂) = A₂ * Q⁻¹ ^ N := by
    rw [inv_pow]
    field_simp [hA₂, hQ]
  have hinv₂ : 1 / Q ^ N = Q⁻¹ ^ N := by rw [one_div, inv_pow]
  rw [hinv₁] at hD₁
  rw [hinv₂] at hD₂
  have hvwp := cauchyRightPositive_vwp_cleared (a * q) q n
  have hscalar := entryEndpointEight_positive_scalar342 a q N n ha hq
  unfold entryEndpointEightPositiveNum342 entryEndpointEightPositiveDen342
  dsimp only
  rw [← hD₁, ← hD₂]
  change
    ((1 - A₂ * Q ^ (2 * n)) *
      Upstream.finiteQPoch (A₂ * Q⁻¹ ^ N) Q n *
      Upstream.finiteQPoch (a * Q) Q n *
      Upstream.finiteQPoch (a * q) Q n *
      ((-1 : ℂ) ^ n * Q ^ (N * n + Nat.choose n 2)) *
      Upstream.finiteQPoch (-a * q) Q n *
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
      (-a * Q ^ (N + 2)) ^ n) *
      (Q ^ (2 * Nat.choose n 2) *
        Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
        Upstream.finiteQPoch (A₂ * Q ^ (N + 1)) Q n) = _
  have hvwp' :
      (1 - A₂ * Q ^ (2 * n)) *
          Upstream.finiteQPoch (a * q) Q n *
          Upstream.finiteQPoch (-a * q) Q n =
        (1 - A₂) *
          Upstream.finiteQPoch (a * q * Q) Q n *
          Upstream.finiteQPoch (-a * q * Q) Q n := by
    simpa only [A₂, Q, mul_pow, neg_mul] using hvwp
  rw [show 1 - a ^ 2 * q ^ 2 = 1 - A₂ by rfl]
  calc
    _ = (Upstream.finiteQPoch (A₂ * Q⁻¹ ^ N) Q n *
          Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
          Upstream.finiteQPoch (a * Q) Q n *
          Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
          Upstream.finiteQPoch (A₂ * Q ^ (N + 1)) Q n) *
        ((1 - A₂ * Q ^ (2 * n)) *
          Upstream.finiteQPoch (a * q) Q n *
          Upstream.finiteQPoch (-a * q) Q n) *
        (((-1 : ℂ) ^ n * Q ^ (N * n + Nat.choose n 2)) *
          (-a * Q ^ (N + 2)) ^ n * Q ^ (2 * Nat.choose n 2)) := by
            ring
    _ = (Upstream.finiteQPoch (A₂ * Q⁻¹ ^ N) Q n *
          Upstream.finiteQPoch (Q⁻¹ ^ N) Q n *
          Upstream.finiteQPoch (a * Q) Q n *
          Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
          Upstream.finiteQPoch (A₂ * Q ^ (N + 1)) Q n) *
        ((1 - A₂) *
          Upstream.finiteQPoch (a * q * Q) Q n *
          Upstream.finiteQPoch (-a * q * Q) Q n) *
        (((-1 : ℂ) ^ n * Q ^ (N * n + Nat.choose n 2)) *
          (-a * Q ^ (N + 2)) ^ n * Q ^ (2 * Nat.choose n 2)) := by
            rw [hvwp']
    _ = _ := by
      rw [hscalar]
      dsimp [A₂, Q]
      ring

/-! ## Strict-negative centered split -/

/-- The numerator tail removed when the centered index moves from `0` to
`-d`. -/
noncomputable def entryEndpointEightNegativeTailNum342
    (a q : ℂ) (N d : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  (1 - A₂) *
    Upstream.finiteQPoch (A₂ * Q⁻¹ ^ (N + d)) Q d *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch ((a * q) * Q⁻¹ ^ d) Q d *
    ((-1 : ℂ) ^ d * Q ^ ((N - d) * d + Nat.choose d 2)) *
    Upstream.finiteQPoch ((-a * q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch (Q⁻¹ ^ (N + d)) Q d *
    (-a * Q ^ (N + 2)) ^ d

/-- The denominator tail removed by the same strict-negative shift. -/
noncomputable def entryEndpointEightNegativeTailDen342
    (a q : ℂ) (N d : ℕ) : ℂ :=
  let Q := q ^ 2
  let A₂ := a ^ 2 * Q
  Upstream.finiteQPoch (Q ^ (N - d + 1)) Q d *
    Upstream.finiteQPoch ((a * Q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch ((a * q * Q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch ((-a * q * Q) * Q⁻¹ ^ d) Q d *
    Upstream.finiteQPoch (A₂ * Q ^ (N - d + 1)) Q d

/-- Backward split of the endpoint numerator. -/
theorem entryEndpointEightRawNum342_neg_split
    (a q : ℂ) (N d : ℕ) (hd : d ≤ N) (hq : q ≠ 0) :
    entryEndpointEightRawNum342 a q N N *
        (1 - a ^ 2 * q ^ 2 * (q ^ 2)⁻¹ ^ (2 * d)) =
      entryEndpointEightRawNum342 a q N (N - d) *
        entryEndpointEightNegativeTailNum342 a q N d := by
  let Q : ℂ := q ^ 2
  let A₂ : ℂ := a ^ 2 * Q
  let s : ℂ := A₂ * Q⁻¹ ^ (2 * N)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hNd : N - d + d = N := Nat.sub_add_cancel hd
  have hcancel : Q⁻¹ ^ (N - d) * Q ^ (N - d) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - d) hQ)]
  have hbase : Q⁻¹ ^ N * Q ^ (N - d) = Q⁻¹ ^ d := by
    have hpow : Q ^ N = Q ^ d * Q ^ (N - d) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpow]
    field_simp [hQ]
  have hbase₂ : Q⁻¹ ^ (2 * N) * Q ^ (N - d) =
      Q⁻¹ ^ (N + d) := by
    rw [show 2 * N = (N + d) + (N - d) by omega, pow_add,
      mul_assoc, hcancel, mul_one]
  have hs : s * Q ^ (N - d) = A₂ * Q⁻¹ ^ (N + d) := by
    dsimp [s]
    rw [mul_assoc, hbase₂]
  have hb : ((a * Q) * Q⁻¹ ^ N) * Q ^ (N - d) =
      (a * Q) * Q⁻¹ ^ d := by rw [mul_assoc, hbase]
  have hc : ((a * q) * Q⁻¹ ^ N) * Q ^ (N - d) =
      (a * q) * Q⁻¹ ^ d := by rw [mul_assoc, hbase]
  have he : ((-a * q) * Q⁻¹ ^ N) * Q ^ (N - d) =
      (-a * q) * Q⁻¹ ^ d := by rw [mul_assoc, hbase]
  have ht : Q⁻¹ ^ (2 * N) * Q ^ (N - d) = Q⁻¹ ^ (N + d) := hbase₂
  have hvwpN : s * Q ^ (2 * N) = A₂ := by
    dsimp [s]
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ),
      mul_one]
  have hvwpK : s * Q ^ (2 * (N - d)) = A₂ * Q⁻¹ ^ (2 * d) := by
    have hexp : 2 * N = 2 * d + 2 * (N - d) := by omega
    dsimp [s]
    rw [hexp, pow_add]
    have htail : Q⁻¹ ^ (2 * (N - d)) * Q ^ (2 * (N - d)) = 1 := by
      rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero _ hQ)]
    calc
      A₂ * (Q⁻¹ ^ (2 * d) * Q⁻¹ ^ (2 * (N - d))) *
            Q ^ (2 * (N - d)) =
          A₂ * Q⁻¹ ^ (2 * d) *
            (Q⁻¹ ^ (2 * (N - d)) * Q ^ (2 * (N - d))) := by ring
      _ = A₂ * Q⁻¹ ^ (2 * d) := by rw [htail]; ring
  have hchoose : Nat.choose N 2 =
      Nat.choose (N - d) 2 + (N - d) * d + Nat.choose d 2 := by
    simpa only [hNd] using choose_add_two342 (N - d) d
  have hsign : (-1 : ℂ) ^ N =
      (-1 : ℂ) ^ (N - d) * (-1 : ℂ) ^ d := by
    rw [← pow_add, hNd]
  have htri : Q ^ Nat.choose N 2 =
      Q ^ Nat.choose (N - d) 2 *
        Q ^ ((N - d) * d + Nat.choose d 2) := by
    rw [hchoose, pow_add, pow_add]
    ring
  have hz : (-a * Q ^ (N + 2)) ^ N =
      (-a * Q ^ (N + 2)) ^ (N - d) *
        (-a * Q ^ (N + 2)) ^ d := by
    rw [← pow_add, hNd]
  have hps := finiteQPoch_add s Q (N - d) d
  have hpb := finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q (N - d) d
  have hpc := finiteQPoch_add ((a * q) * Q⁻¹ ^ N) Q (N - d) d
  have hpe := finiteQPoch_add ((-a * q) * Q⁻¹ ^ N) Q (N - d) d
  have hpt := finiteQPoch_add (Q⁻¹ ^ (2 * N)) Q (N - d) d
  rw [hNd] at hps hpb hpc hpe hpt
  unfold entryEndpointEightRawNum342 entryEndpointEightNegativeTailNum342
  dsimp only
  rw [hps, hpb, hpc, hpe, hpt,
    hs, hb, hc, he, ht, hvwpN, hvwpK, hsign, htri, hz]
  dsimp only [s, A₂, Q]
  ring

/-- Backward split of the endpoint denominator. -/
theorem entryEndpointEightRawDen342_neg_split
    (a q : ℂ) (N d : ℕ) (hd : d ≤ N) (hq : q ≠ 0) :
    entryEndpointEightRawDen342 a q N N =
      entryEndpointEightRawDen342 a q N (N - d) *
        entryEndpointEightNegativeTailDen342 a q N d := by
  let Q : ℂ := q ^ 2
  let A₂ : ℂ := a ^ 2 * Q
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hNd : N - d + d = N := Nat.sub_add_cancel hd
  have hcancel : Q⁻¹ ^ (N - d) * Q ^ (N - d) = 1 := by
    rw [inv_pow, inv_mul_cancel₀ (pow_ne_zero (N - d) hQ)]
  have hbase : Q⁻¹ ^ N * Q ^ (N - d) = Q⁻¹ ^ d := by
    have hpow : Q ^ N = Q ^ d * Q ^ (N - d) := by
      rw [← pow_add]
      congr 1
      omega
    rw [inv_pow, inv_pow, hpow]
    field_simp [hQ]
  have hQtail : Q * Q ^ (N - d) = Q ^ (N - d + 1) := by
    rw [pow_succ']
  have hb : ((a * Q) * Q⁻¹ ^ N) * Q ^ (N - d) =
      (a * Q) * Q⁻¹ ^ d := by rw [mul_assoc, hbase]
  have hc : (((a * q) * Q⁻¹ ^ N) * Q) * Q ^ (N - d) =
      (a * q * Q) * Q⁻¹ ^ d := by
    rw [show ((a * q) * Q⁻¹ ^ N) * Q * Q ^ (N - d) =
      (a * q) * (Q⁻¹ ^ N * Q ^ (N - d)) * Q by ring, hbase]
    ring
  have he : (((-a * q) * Q⁻¹ ^ N) * Q) * Q ^ (N - d) =
      (-a * q * Q) * Q⁻¹ ^ d := by
    rw [show ((-a * q) * Q⁻¹ ^ N) * Q * Q ^ (N - d) =
      (-a * q) * (Q⁻¹ ^ N * Q ^ (N - d)) * Q by ring, hbase]
    ring
  have hlast : (a ^ 2 * Q ^ 2) * Q ^ (N - d) =
      A₂ * Q ^ (N - d + 1) := by
    rw [pow_succ']
    dsimp [A₂]
    ring
  have hpQ := finiteQPoch_add Q Q (N - d) d
  have hpb := finiteQPoch_add ((a * Q) * Q⁻¹ ^ N) Q (N - d) d
  have hpc := finiteQPoch_add (((a * q) * Q⁻¹ ^ N) * Q) Q (N - d) d
  have hpe := finiteQPoch_add (((-a * q) * Q⁻¹ ^ N) * Q) Q (N - d) d
  have hpA := finiteQPoch_add (a ^ 2 * Q ^ 2) Q (N - d) d
  rw [hNd] at hpQ hpb hpc hpe hpA
  unfold entryEndpointEightRawDen342 entryEndpointEightNegativeTailDen342
  dsimp only
  rw [hpQ, hpb, hpc, hpe, hpA,
    hQtail, hb, hc, he, hlast]
  dsimp [A₂, Q]
  ring

/-! ## Strict-negative theta-correction bridge -/

/- Reversing the five removed products on each side gives the negative
reciprocal-theta monomial and the common-radius correction. -/
set_option maxHeartbeats 800000 in
theorem entryEndpointEightNegative342_cleared
    (a q : ℂ) (N d : ℕ) (hd : d ≤ N)
    (ha : a ≠ 0) (hq : q ≠ 0) :
    (1 - a ^ 2 * q ^ 2 * (q ^ 2)⁻¹ ^ (2 * d)) *
        entryEndpointEightNegativeTailDen342 a q N d *
        ((q ^ 2) ^ (2 * Nat.choose d 2) *
          Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) d *
          Upstream.finiteQPoch
            ((q ^ 2) ^ (N + 1) / (a ^ 2 * q ^ 2)) (q ^ 2) d) =
      (a⁻¹ ^ (3 * d) * q ^ (3 * (d - 1) * d) *
        (inverseParameterDeformation (q ^ 2) ((q ^ 2) ^ N) d *
          inverseParameterDeformation (q ^ 2)
            ((a ^ 2 * q ^ 2) * (q ^ 2) ^ N) d)) *
        entryEndpointEightNegativeTailNum342 a q N d := by
  let Q : ℂ := q ^ 2
  let A₂ : ℂ := a ^ 2 * Q
  let Z : ℂ := -a * Q ^ (N + 2)
  have hQ : Q ≠ 0 := pow_ne_zero 2 hq
  have hA₂ : A₂ ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hQ
  have haq : a * q ≠ 0 := mul_ne_zero ha hq
  have hQN : Q ^ N ≠ 0 := pow_ne_zero N hQ
  have hA₂QN : A₂ * Q ^ N ≠ 0 := mul_ne_zero hA₂ hQN
  have hDQN := finitePoch_inv_mul_pow_eq_deformation Q (Q ^ N) hQN d
  have hDA₂QN := finitePoch_inv_mul_pow_eq_deformation
    Q (A₂ * Q ^ N) hA₂QN d
  have hinvQN : 1 / Q ^ N = Q⁻¹ ^ N := by rw [one_div, inv_pow]
  have hinvA₂QN : 1 / (A₂ * Q ^ N) = Q⁻¹ ^ N / A₂ := by
    rw [inv_pow]
    field_simp [hA₂, hQ]
  rw [hinvQN] at hDQN
  rw [hinvA₂QN] at hDA₂QN
  have hn₀ : A₂ * Q⁻¹ ^ (N + d) =
      (A₂ * Q⁻¹ ^ N) * Q⁻¹ ^ d := by rw [pow_add]; ring
  have hn₄ : Q⁻¹ ^ (N + d) = Q⁻¹ ^ N * Q⁻¹ ^ d := by rw [pow_add]
  have hd₀ : Q ^ (N - d + 1) = Q ^ (N + 1) * Q⁻¹ ^ d := by
    have hsub : Q ^ (N - d) = Q ^ N * Q⁻¹ ^ d := by
      rw [inv_pow]
      field_simp [hQ]
      rw [← pow_add]
      congr 1
      omega
    rw [show N - d + 1 = (N - d) + 1 by omega, pow_add, hsub,
      pow_one, pow_succ]
    ring
  have hd₄ : A₂ * Q ^ (N - d + 1) =
      (A₂ * Q ^ (N + 1)) * Q⁻¹ ^ d := by rw [hd₀]; ring
  have hxn₀ : A₂ * Q⁻¹ ^ N ≠ 0 :=
    mul_ne_zero hA₂ (pow_ne_zero _ (inv_ne_zero hQ))
  have hxn₁ : a * Q ≠ 0 := mul_ne_zero ha hQ
  have hxn₂ : a * q ≠ 0 := haq
  have hxn₃ : -a * q ≠ 0 := mul_ne_zero (neg_ne_zero.mpr ha) hq
  have hxn₄ : Q⁻¹ ^ N ≠ 0 := pow_ne_zero _ (inv_ne_zero hQ)
  have hyd₀ : Q ^ (N + 1) ≠ 0 := pow_ne_zero _ hQ
  have hyd₁ : a * Q ≠ 0 := hxn₁
  have hyd₂ : a * q * Q ≠ 0 := mul_ne_zero haq hQ
  have hyd₃ : -a * q * Q ≠ 0 :=
    mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha) hq) hQ
  have hyd₄ : A₂ * Q ^ (N + 1) ≠ 0 := mul_ne_zero hA₂ hyd₀
  have hrn₀ : Q / (A₂ * Q⁻¹ ^ N) = Q ^ (N + 1) / A₂ := by
    rw [inv_pow]
    field_simp [hA₂, hQ]
    rw [pow_succ']
  have hrn₁ : Q / (a * Q) = 1 / a := by field_simp [ha, hQ]
  have hrn₂ : Q / (a * q) = q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  have hrn₃ : Q / (-a * q) = -q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  have hrn₄ : Q / Q⁻¹ ^ N = Q ^ (N + 1) := by
    rw [inv_pow]
    field_simp [hQ]
    rw [pow_succ']
  have hrd₀ : Q / Q ^ (N + 1) = Q⁻¹ ^ N := by
    rw [inv_pow]
    field_simp [hQ]
    rw [pow_succ']
  have hrd₁ : Q / (a * Q) = 1 / a := hrn₁
  have hrd₂ : Q / (a * q * Q) = 1 / (a * q) := by
    field_simp [ha, hq, hQ]
  have hrd₃ : Q / (-a * q * Q) = -1 / (a * q) := by
    field_simp [ha, hq, hQ]
  have hrd₄ : Q / (A₂ * Q ^ (N + 1)) = Q⁻¹ ^ N / A₂ := by
    rw [inv_pow]
    field_simp [hA₂, hQ]
    rw [pow_succ']
  have hvwp := cauchyRightNegative_vwp_cleared (a * q) q d haq hq
  have hAeq : (a * q) ^ 2 = A₂ := by dsimp [A₂, Q]; ring
  have hposparam : Q / (a * q) = q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  have hnegparam : -Q / (a * q) = -q / a := by
    dsimp [Q]
    field_simp [ha, hq]
  rw [hAeq, hposparam, hnegparam] at hvwp
  let Bd : ℂ :=
    (-Q ^ (N + 1)) * (-(a * Q)) * (-(a * q * Q)) *
      (-(-a * q * Q)) * (-(A₂ * Q ^ (N + 1)))
  let Bn : ℂ :=
    (-(A₂ * Q⁻¹ ^ N)) * (-(a * Q)) * (-(a * q)) *
      (-(-a * q)) * (-Q⁻¹ ^ N)
  let Lscalar : ℂ := Bd ^ d * Q ^ (2 * Nat.choose d 2)
  let Br : ℂ :=
    a⁻¹ ^ 3 * Q ^ N * (A₂ * Q ^ N) *
      Bn * (-1) * Q ^ (N - d) * Z
  let Rscalar : ℂ := Br ^ d * Q ^ (4 * Nat.choose d 2)
  have hchoose : 2 * Nat.choose d 2 = d * (d - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one d)
  have hBd : Bd = a ^ 5 * Q ^ (2 * N + 7) := by
    have hpair : Q ^ (N + 1) * Q ^ (N + 1) = Q ^ (2 * N + 2) := by
      rw [← pow_add]
      congr 1
      omega
    have hfive : Q ^ 5 * Q ^ (2 * N + 2) = Q ^ (2 * N + 7) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      Bd = a ^ 5 * q ^ 2 * Q ^ 4 *
          (Q ^ (N + 1) * Q ^ (N + 1)) := by
        dsimp [Bd, A₂]
        ring
      _ = a ^ 5 * Q ^ 5 * Q ^ (2 * N + 2) := by
        rw [show q ^ 2 = Q by rfl, hpair]
        ring
      _ = a ^ 5 * Q ^ (2 * N + 7) := by
        calc
          a ^ 5 * Q ^ 5 * Q ^ (2 * N + 2) =
              a ^ 5 * (Q ^ 5 * Q ^ (2 * N + 2)) := by ring
          _ = a ^ 5 * Q ^ (2 * N + 7) := by rw [hfive]
  have hBn : Bn = a ^ 5 * Q ^ 3 * Q⁻¹ ^ (2 * N) := by
    have hpair : Q⁻¹ ^ N * Q⁻¹ ^ N = Q⁻¹ ^ (2 * N) := by
      rw [← pow_add]
      congr 1
      omega
    calc
      Bn = a ^ 5 * q ^ 2 * Q ^ 2 *
          (Q⁻¹ ^ N * Q⁻¹ ^ N) := by
        dsimp [Bn, A₂]
        ring
      _ = a ^ 5 * Q ^ 3 * Q⁻¹ ^ (2 * N) := by
        rw [show q ^ 2 = Q by rfl, hpair]
        ring
  have hBr : Br = a ^ 5 * Q ^ (2 * N + 6 - d) := by
    dsimp [Br, Z]
    rw [hBn]
    have hcancelN : Q ^ N * Q ^ N * Q⁻¹ ^ (2 * N) = 1 := by
      rw [← pow_add, show N + N = 2 * N by omega, inv_pow,
        mul_inv_cancel₀ (pow_ne_zero (2 * N) hQ)]
    have hQrest : Q * Q ^ 3 * Q ^ (N - d) * Q ^ (N + 2) =
        Q ^ (2 * N + 6 - d) := by
      calc
        Q * Q ^ 3 * Q ^ (N - d) * Q ^ (N + 2) =
            Q ^ 1 * Q ^ 3 * Q ^ (N - d) * Q ^ (N + 2) := by rw [pow_one]
        _ = Q ^ (1 + 3 + (N - d) + (N + 2)) := by
          rw [← pow_add, ← pow_add, ← pow_add]
        _ = Q ^ (2 * N + 6 - d) := by
          congr 1
          omega
    calc
      a⁻¹ ^ 3 * Q ^ N * (A₂ * Q ^ N) *
            (a ^ 5 * Q ^ 3 * Q⁻¹ ^ (2 * N)) * -1 *
            Q ^ (N - d) * (-a * Q ^ (N + 2)) =
          (a⁻¹ ^ 3 * a ^ 2 * a ^ 5 * a) *
            (Q ^ N * Q ^ N * Q⁻¹ ^ (2 * N)) *
            (Q * Q ^ 3 * Q ^ (N - d) * Q ^ (N + 2)) := by
        dsimp [A₂]
        ring
      _ = a ^ 5 * Q ^ (2 * N + 6 - d) := by
        rw [hcancelN, hQrest, mul_one]
        field_simp [ha]
  have hscalar : Q⁻¹ ^ (2 * d) * Lscalar = Rscalar := by
    rw [show Lscalar = (a ^ 5 * Q ^ (2 * N + 7)) ^ d *
        Q ^ (2 * Nat.choose d 2) by dsimp [Lscalar]; rw [hBd],
      show Rscalar = (a ^ 5 * Q ^ (2 * N + 6 - d)) ^ d *
        Q ^ (4 * Nat.choose d 2) by dsimp [Rscalar]; rw [hBr]]
    rw [mul_pow, mul_pow]
    have hpowL : (Q ^ (2 * N + 7)) ^ d = Q ^ ((2 * N + 7) * d) :=
      (pow_mul Q (2 * N + 7) d).symm
    have hpowR : (Q ^ (2 * N + 6 - d)) ^ d =
        Q ^ ((2 * N + 6 - d) * d) :=
      (pow_mul Q (2 * N + 6 - d) d).symm
    rw [hpowL, hpowR]
    have hcancel : Q⁻¹ ^ (2 * d) * Q ^ ((2 * N + 7) * d) =
        Q ^ ((2 * N + 5) * d) := by
      have hsplit : (2 * N + 7) * d = 2 * d + (2 * N + 5) * d := by ring
      rw [hsplit, pow_add, inv_pow,
        inv_mul_cancel_left₀ (pow_ne_zero (2 * d) hQ)]
    rw [show
      Q⁻¹ ^ (2 * d) *
          ((a ^ 5) ^ d * Q ^ ((2 * N + 7) * d) *
            Q ^ (2 * Nat.choose d 2)) =
        (a ^ 5) ^ d *
          (Q⁻¹ ^ (2 * d) * Q ^ ((2 * N + 7) * d)) *
          Q ^ (2 * Nat.choose d 2) by ring,
      hcancel]
    have hexp : (2 * N + 5) * d + 2 * Nat.choose d 2 =
        (2 * N + 6 - d) * d + 4 * Nat.choose d 2 := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hdpos : 1 ≤ d := by omega
        have hdlarge : d ≤ 2 * N + 6 := by omega
        have hlinear : (2 * N + 6 - d) + (d - 1) = 2 * N + 5 := by
          omega
        calc
          (2 * N + 5) * d + 2 * Nat.choose d 2 =
              ((2 * N + 6 - d) + (d - 1)) * d + d * (d - 1) := by
                rw [hlinear, hchoose]
          _ = (2 * N + 6 - d) * d + 2 * (d * (d - 1)) := by ring
          _ = (2 * N + 6 - d) * d + 4 * Nat.choose d 2 := by
            rw [← hchoose]
            ring
    calc
      (a ^ 5) ^ d * Q ^ ((2 * N + 5) * d) *
            Q ^ (2 * Nat.choose d 2) =
          (a ^ 5) ^ d * Q ^
            ((2 * N + 5) * d + 2 * Nat.choose d 2) := by
              rw [pow_add]
              ring
      _ = (a ^ 5) ^ d * Q ^
            ((2 * N + 6 - d) * d + 4 * Nat.choose d 2) := by rw [hexp]
      _ = (a ^ 5) ^ d * Q ^ ((2 * N + 6 - d) * d) *
            Q ^ (4 * Nat.choose d 2) := by
              rw [pow_add]
              ring
  unfold entryEndpointEightNegativeTailNum342
    entryEndpointEightNegativeTailDen342
  dsimp only
  rw [← hDQN, ← hDA₂QN, hn₀, hn₄, hd₄, hd₀]
  rw [finiteQPoch_reverse (A₂ * Q⁻¹ ^ N) Q hxn₀ hQ d,
    finiteQPoch_reverse (a * Q) Q hxn₁ hQ d,
    finiteQPoch_reverse (a * q) Q hxn₂ hQ d,
    finiteQPoch_reverse (-a * q) Q hxn₃ hQ d,
    finiteQPoch_reverse (Q⁻¹ ^ N) Q hxn₄ hQ d,
    finiteQPoch_reverse (Q ^ (N + 1)) Q hyd₀ hQ d,
    finiteQPoch_reverse (a * q * Q) Q hyd₂ hQ d,
    finiteQPoch_reverse (-a * q * Q) Q hyd₃ hQ d,
    finiteQPoch_reverse (A₂ * Q ^ (N + 1)) Q hyd₄ hQ d]
  rw [hrn₀, hrn₁, hrn₂, hrn₃, hrn₄,
    hrd₀, hrd₂, hrd₃, hrd₄]
  have hthetaNeg : q ^ (3 * (d - 1) * d) =
      Q ^ (3 * Nat.choose d 2) := by
    dsimp [Q]
    rw [← pow_mul]
    congr 1
    rw [show 3 * (d - 1) * d = 3 * (d * (d - 1)) by ring,
      ← hchoose]
    ring
  let T : ℂ := Q⁻¹ ^ (d * (d + 1) / 2)
  let C : ℂ :=
    Upstream.finiteQPoch (1 / a) Q d *
      Upstream.finiteQPoch (Q⁻¹ ^ N) Q d *
      Upstream.finiteQPoch (Q⁻¹ ^ N / A₂) Q d *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q d *
      Upstream.finiteQPoch (Q ^ (N + 1) / A₂) Q d * T ^ 5
  calc
    _ = C *
        ((1 - A₂ * Q⁻¹ ^ (2 * d)) *
          Upstream.finiteQPoch (1 / (a * q)) Q d *
          Upstream.finiteQPoch (-1 / (a * q)) Q d) * Lscalar := by
      dsimp [C, T, Lscalar, Bd, A₂, Q]
      simp only [mul_pow]
      ring
    _ = C *
        ((1 - A₂) * Q⁻¹ ^ (2 * d) *
          Upstream.finiteQPoch (q / a) Q d *
          Upstream.finiteQPoch (-q / a) Q d) * Lscalar := by rw [hvwp]
    _ = C * ((1 - A₂) *
          Upstream.finiteQPoch (q / a) Q d *
          Upstream.finiteQPoch (-q / a) Q d) *
        (Q⁻¹ ^ (2 * d) * Lscalar) := by ring
    _ = C * ((1 - A₂) *
          Upstream.finiteQPoch (q / a) Q d *
          Upstream.finiteQPoch (-q / a) Q d) * Rscalar := by rw [hscalar]
    _ = _ := by
      dsimp [C, T, Rscalar, Br, Bn, Z, A₂, Q]
      simp only [mul_pow]
      rw [hthetaNeg]
      ring

/-! ## Product regularity for exact quotient reconstruction -/

/- The two-sided Watson product package makes every raw endpoint
denominator nonzero. -/
set_option maxHeartbeats 600000 in
theorem entryEndpointEightRawDen342_ne_zero_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N k : ℕ) :
    entryEndpointEightRawDen342 a q N k ≠ 0 := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hS : S ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hQ0
  have hSback : qPochhammerInfinity (Q / S) Q ≠ 0 := by
    convert hprod.S_backward using 1 <;> (try rfl) <;> dsimp [S, Q]
    field_simp [ha, hq]
  have hv0 := finiteQPoch_centered_ne_zero S Q hQ0 hQ
    hprod.S_forward hSback (2 * N) 1
  have hv : 1 - S * Q⁻¹ ^ (2 * N) ≠ 0 := by
    simpa [Upstream.finiteQPoch] using hv0
  have hQk := finiteEulerPochhammer_ne_zero Q hQ k
  have haQback : qPochhammerInfinity (Q / (a * Q)) Q ≠ 0 := by
    convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
    field_simp [ha, hq]
  have haQ := finiteQPoch_centered_ne_zero (a * Q) Q hQ0 hQ
    hprod.aQ_forward haQback N k
  have haqQback : qPochhammerInfinity (Q / (a * q * Q)) Q ≠ 0 := by
    convert hprod.aqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
    field_simp [ha, hq]
  have haqQ := finiteQPoch_centered_ne_zero (a * q * Q) Q hQ0 hQ
    hprod.aqQ_forward haqQback N k
  have haqQ' :
      Upstream.finiteQPoch (((a * q) * Q⁻¹ ^ N) * Q) Q k ≠ 0 := by
    convert haqQ using 2 <;> (try rfl) <;> ring
  have hnegAqQback : qPochhammerInfinity (Q / (-a * q * Q)) Q ≠ 0 := by
    convert hprod.negAqQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
    field_simp [ha, hq]
  have hnegAqQ := finiteQPoch_centered_ne_zero (-a * q * Q) Q hQ0 hQ
    hprod.negAqQ_forward hnegAqQback N k
  have hnegAqQ' :
      Upstream.finiteQPoch (((-a * q) * Q⁻¹ ^ N) * Q) Q k ≠ 0 := by
    convert hnegAqQ using 2 <;> (try rfl) <;> ring
  have hSQ : Upstream.finiteQPoch (a ^ 2 * Q ^ 2) Q k ≠ 0 := by
    convert finiteQPoch_ne_zero_of_infinity_ne_zero
      (a ^ 2 * (q ^ 2) ^ 2) Q hQ hprod.SQ_forward k using 1 <;> (try rfl)
  unfold entryEndpointEightRawDen342
  dsimp only
  exact mul_ne_zero
    (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hv hQk) haQ) haqQ')
      hnegAqQ') hSQ

/- The central raw endpoint numerator is nonzero on the same product locus. -/
set_option maxHeartbeats 600000 in
theorem entryEndpointEightRawNum342_central_ne_zero_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    entryEndpointEightRawNum342 a q N N ≠ 0 := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hS : S ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hQ0
  have hSback : qPochhammerInfinity (Q / S) Q ≠ 0 := by
    convert hprod.S_backward using 1 <;> (try rfl) <;> dsimp [S, Q]
    field_simp [ha, hq]
  have hvPrefix := finiteQPoch_ne_zero_of_infinity_ne_zero
    S Q hQ hprod.S_forward 1
  have hv : 1 - S ≠ 0 := by
    simpa [Upstream.finiteQPoch] using hvPrefix
  have hScenter := finiteQPoch_centered_ne_zero S Q hQ0 hQ
    hprod.S_forward hSback (2 * N) N
  have haQback : qPochhammerInfinity (Q / (a * Q)) Q ≠ 0 := by
    convert hprod.aQ_backward using 1 <;> (try rfl) <;> dsimp [Q]
    field_simp [ha, hq]
  have haQ := finiteQPoch_centered_ne_zero (a * Q) Q hQ0 hQ
    hprod.aQ_forward haQback N N
  have haqback : qPochhammerInfinity (Q / (a * q)) Q ≠ 0 := by
    convert hprod.aq_backward using 1 <;> (try rfl) <;> dsimp [Q]
    field_simp [ha, hq]
  have haq := finiteQPoch_centered_ne_zero (a * q) Q hQ0 hQ
    hprod.aq_forward haqback N N
  have hnegAqback : qPochhammerInfinity (Q / (-a * q)) Q ≠ 0 := by
    convert hprod.negAq_backward using 1 <;> (try rfl) <;> dsimp [Q]
    field_simp [ha, hq]
  have hnegAq := finiteQPoch_centered_ne_zero (-a * q) Q hQ0 hQ
    hprod.negAq_forward hnegAqback N N
  have hreciprocal : Upstream.finiteQPoch (Q⁻¹ ^ (2 * N)) Q N ≠ 0 := by
    have hreflect := finiteQPoch_reverse_double_radius
      (1 : ℂ) Q N one_ne_zero hQ0
    have htail : Upstream.finiteQPoch (Q ^ (N + 1)) Q N ≠ 0 := by
      apply finiteQPoch_ne_zero_of_norm_lt_one _ _ _ hQ
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg Q) hQ (by omega)
    rw [one_mul] at hreflect
    rw [hreflect]
    exact mul_ne_zero
      (mul_ne_zero
        (pow_ne_zero N (neg_ne_zero.mpr
          (mul_ne_zero one_ne_zero (pow_ne_zero N (inv_ne_zero hQ0)))))
        (pow_ne_zero _ (inv_ne_zero hQ0)))
      (by simpa using htail)
  have hscalar : ((-1 : ℂ) ^ N * Q ^ Nat.choose N 2) ≠ 0 :=
    mul_ne_zero (pow_ne_zero N (by norm_num)) (pow_ne_zero _ hQ0)
  have hz : (-a * Q ^ (N + 2)) ^ N ≠ 0 :=
    pow_ne_zero N (mul_ne_zero (neg_ne_zero.mpr ha) (pow_ne_zero _ hQ0))
  unfold entryEndpointEightRawNum342
  dsimp only
  have hv' : 1 - S * Q⁻¹ ^ (2 * N) * Q ^ (2 * N) ≠ 0 := by
    rw [mul_assoc, inv_pow, inv_mul_cancel₀ (pow_ne_zero (2 * N) hQ0),
      mul_one]
    exact hv
  exact mul_ne_zero
    (mul_ne_zero
      (mul_ne_zero
        (mul_ne_zero
          (mul_ne_zero
            (mul_ne_zero (mul_ne_zero hv' hScenter) haQ) haq) hscalar)
          hnegAq)
        hreciprocal)
      hz

private theorem finiteQPoch_mul_pow_ne_zero342
    (x Q : ℂ) (hQ : ‖Q‖ < 1)
    (hinfinity : qPochhammerInfinity x Q ≠ 0) (R K : ℕ) :
    Upstream.finiteQPoch (x * Q ^ R) Q K ≠ 0 := by
  have hadm : Chapter01.QGauss.DenominatorAdmissible x Q :=
    fun n => finiteQPoch_ne_zero_of_infinity_ne_zero x Q hQ hinfinity n
  exact Chapter01.QGauss.denominatorAdmissible_shift_pow x Q hadm R K

/-- The positive Cauchy correction has a nonzero denominator on the global
product locus. -/
theorem cauchyRightPositiveCorrection342_den_ne_zero_of_products
    {a q : ℂ} (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N n : ℕ) :
    (q ^ 2) ^ (2 * Nat.choose n 2) *
        Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) n *
        Upstream.finiteQPoch
          ((a ^ 2 * q ^ 2) * (q ^ 2) ^ (N + 1)) (q ^ 2) n ≠ 0 := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hfirst : Upstream.finiteQPoch (Q ^ (N + 1)) Q n ≠ 0 := by
    convert finiteQPoch_mul_pow_ne_zero342 Q Q hQ
      (eulerPochhammerInfinity_ne_zero Q hQ) N n using 1 <;> (try rfl) <;>
        rw [pow_succ']
  have hsecond : Upstream.finiteQPoch (S * Q ^ (N + 1)) Q n ≠ 0 :=
    finiteQPoch_mul_pow_ne_zero342 S Q hQ hprod.S_forward (N + 1) n
  change Q ^ (2 * Nat.choose n 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q n *
      Upstream.finiteQPoch (S * Q ^ (N + 1)) Q n ≠ 0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ0) hfirst) hsecond

/-- The strict-negative Cauchy correction denominator is nonzero on the
same product locus. -/
theorem cauchyRightNegativeCorrection342_den_ne_zero_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N d : ℕ) :
    (q ^ 2) ^ (2 * Nat.choose d 2) *
        Upstream.finiteQPoch ((q ^ 2) ^ (N + 1)) (q ^ 2) d *
        Upstream.finiteQPoch
          ((q ^ 2) ^ (N + 1) / (a ^ 2 * q ^ 2)) (q ^ 2) d ≠ 0 := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hS : S ≠ 0 := mul_ne_zero (pow_ne_zero 2 ha) hQ0
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hfirst : Upstream.finiteQPoch (Q ^ (N + 1)) Q d ≠ 0 := by
    convert finiteQPoch_mul_pow_ne_zero342 Q Q hQ
      (eulerPochhammerInfinity_ne_zero Q hQ) N d using 1 <;> (try rfl) <;>
        rw [pow_succ']
  have hSback : qPochhammerInfinity (Q / S) Q ≠ 0 := by
    convert hprod.S_backward using 1 <;> (try rfl) <;> dsimp [S, Q]
    field_simp [ha, hq]
  have hsecond0 := finiteQPoch_mul_pow_ne_zero342
    (Q / S) Q hQ hSback N d
  have hparameter : (Q / S) * Q ^ N = Q ^ (N + 1) / S := by
    rw [pow_succ']
    field_simp [hS]
  have hsecond : Upstream.finiteQPoch (Q ^ (N + 1) / S) Q d ≠ 0 := by
    rwa [hparameter] at hsecond0
  change Q ^ (2 * Nat.choose d 2) *
      Upstream.finiteQPoch (Q ^ (N + 1)) Q d *
      Upstream.finiteQPoch (Q ^ (N + 1) / S) Q d ≠ 0
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hQ0) hfirst) hsecond

/-- Every reflected very-well-poised factor needed by the negative split is
nonzero on the two-sided `S` product locus. -/
theorem entryEndpointEightNegativeVwpFactor_ne_zero_of_products
    {a q : ℂ} (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (d : ℕ) :
    1 - a ^ 2 * q ^ 2 * (q ^ 2)⁻¹ ^ (2 * d) ≠ 0 := by
  let Q : ℂ := q ^ 2
  let S : ℂ := a ^ 2 * Q
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hq
  have hQ : ‖Q‖ < 1 := by
    dsimp [Q]
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hqn (by norm_num)
  have hSback : qPochhammerInfinity (Q / S) Q ≠ 0 := by
    convert hprod.S_backward using 1 <;> (try rfl) <;> dsimp [S, Q]
    field_simp [hq]
  have hcenter := finiteQPoch_centered_ne_zero S Q hQ0 hQ
    hprod.S_forward hSback (2 * d) 1
  simpa [Upstream.finiteQPoch, S, Q] using hcenter

/-- The literal central endpoint coefficient, hence also its centered
homogeneous presentation, is nonzero on the global product locus. -/
theorem entryEndpointEightPhiTerm_central_ne_zero_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    entryEndpointEightPhiTerm a q N N ≠ 0 := by
  rw [entryEndpointEightPhiTerm_eq_raw342]
  exact div_ne_zero
    (entryEndpointEightRawNum342_central_ne_zero_of_products
      ha hq hqn hprod N)
    (entryEndpointEightRawDen342_ne_zero_of_products
      ha hq hqn hprod N N)

private theorem positiveCoefficientQuotient342
    {K : Type*} [Field K]
    (nK dK n0 d0 pNum pDen cNum cDen v theta : K)
    (hn0 : n0 ≠ 0) (hdK : dK ≠ 0)
    (hcDen : cDen ≠ 0) (hv : v ≠ 0)
    (hNumSplit : nK * v = n0 * pNum)
    (hDenSplit : dK = d0 * pDen)
    (hCleared : pNum * cDen = v * theta * cNum * pDen) :
    (nK / dK) / (n0 / d0) = theta * (cNum / cDen) := by
  have hcancel : nK * cDen = n0 * theta * cNum * pDen := by
    apply mul_left_cancel₀ hv
    calc
      v * (nK * cDen) = (nK * v) * cDen := by ring
      _ = (n0 * pNum) * cDen := by rw [hNumSplit]
      _ = n0 * (pNum * cDen) := by ring
      _ = n0 * (v * theta * cNum * pDen) := by rw [hCleared]
      _ = v * (n0 * theta * cNum * pDen) := by ring
  field_simp [hn0, hdK, hcDen]
  calc
    nK * d0 * cDen = d0 * (nK * cDen) := by ring
    _ = d0 * (n0 * theta * cNum * pDen) := by rw [hcancel]
    _ = theta * cNum * (n0 * (d0 * pDen)) := by ring
    _ = theta * cNum * (n0 * dK) := by rw [← hDenSplit]
    _ = _ := by ring

private theorem negativeCoefficientQuotient342
    {K : Type*} [Field K]
    (nK dK n0 d0 pNum pDen cNum cDen v theta : K)
    (hn0 : n0 ≠ 0) (hdK : dK ≠ 0)
    (hcDen : cDen ≠ 0) (hv : v ≠ 0)
    (hNumSplit : n0 * v = nK * pNum)
    (hDenSplit : d0 = dK * pDen)
    (hCleared : v * pDen * cDen = theta * cNum * pNum) :
    (nK / dK) / (n0 / d0) = theta * (cNum / cDen) := by
  have hcancel : nK * pDen * cDen = theta * cNum * n0 := by
    apply mul_left_cancel₀ hv
    calc
      v * (nK * pDen * cDen) = nK * (v * pDen * cDen) := by ring
      _ = nK * (theta * cNum * pNum) := by rw [hCleared]
      _ = theta * cNum * (nK * pNum) := by ring
      _ = theta * cNum * (n0 * v) := by rw [hNumSplit]
      _ = v * (theta * cNum * n0) := by ring
  field_simp [hn0, hdK, hcDen]
  calc
    nK * d0 * cDen = dK * (nK * pDen * cDen) := by
      rw [hDenSplit]
      ring
    _ = dK * (theta * cNum * n0) := by rw [hcancel]
    _ = theta * cNum * (n0 * dK) := by ring
    _ = _ := by ring

/-- Exact positive coefficient ratio: the reciprocal-theta monomial times
the positive Cauchy correction. -/
theorem entryEndpointEightPhiTerm_pos_ratio_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N n : ℕ) :
    entryEndpointEightPhiTerm a q N (N + n) /
        entryEndpointEightPhiTerm a q N N =
      (a ^ (3 * n) * q ^ (3 * n * (n + 1))) *
        cauchyRightPositiveCorrection342 a q N n := by
  rw [entryEndpointEightPhiTerm_eq_raw342,
    entryEndpointEightPhiTerm_eq_raw342]
  unfold cauchyRightPositiveCorrection342
  dsimp only
  apply positiveCoefficientQuotient342
  · exact entryEndpointEightRawNum342_central_ne_zero_of_products
      ha hq hqn hprod N
  · exact entryEndpointEightRawDen342_ne_zero_of_products
      ha hq hqn hprod N (N + n)
  · exact cauchyRightPositiveCorrection342_den_ne_zero_of_products
      hq hqn hprod N n
  · simpa using entryEndpointEightNegativeVwpFactor_ne_zero_of_products
      hq hqn hprod 0
  · exact entryEndpointEightRawNum342_pos_split a q N n hq
  · exact entryEndpointEightRawDen342_pos_split a q N n hq
  · simpa only [mul_assoc] using
      entryEndpointEightPositive342_cleared a q N n ha hq

/-- Exact strict-negative coefficient ratio with the same finite radius in
both Cauchy corrections. -/
theorem entryEndpointEightPhiTerm_neg_ratio_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N d : ℕ) (hd : d ≤ N) :
    entryEndpointEightPhiTerm a q N (N - d) /
        entryEndpointEightPhiTerm a q N N =
      (a⁻¹ ^ (3 * d) * q ^ (3 * (d - 1) * d)) *
        cauchyRightNegativeCorrection342 a q N d := by
  rw [entryEndpointEightPhiTerm_eq_raw342,
    entryEndpointEightPhiTerm_eq_raw342]
  unfold cauchyRightNegativeCorrection342
  dsimp only
  apply negativeCoefficientQuotient342
  · exact entryEndpointEightRawNum342_central_ne_zero_of_products
      ha hq hqn hprod N
  · exact entryEndpointEightRawDen342_ne_zero_of_products
      ha hq hqn hprod N (N - d)
  · exact cauchyRightNegativeCorrection342_den_ne_zero_of_products
      ha hq hqn hprod N d
  · exact entryEndpointEightNegativeVwpFactor_ne_zero_of_products
      hq hqn hprod d
  · exact entryEndpointEightRawNum342_neg_split a q N d hd hq
  · exact entryEndpointEightRawDen342_neg_split a q N d hd hq
  · simpa only [mul_assoc] using
      entryEndpointEightNegative342_cleared a q N d hd ha hq

/-- A nonnegative centered index is the central coefficient times the
corresponding reciprocal-theta term and positive correction. -/
theorem centeredHomogeneousEightPhiTerm_zero_natCast_split_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N n : ℕ) :
    centeredHomogeneousEightPhiTerm a q 0 N (n : ℤ) =
      centeredHomogeneousEightPhiTerm a q 0 N 0 *
        (centeredBaileyThetaTerm342 a q (n : ℤ) *
          cauchyRightPositiveCorrection342 a q N n) := by
  rw [centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
      a q N (n : ℤ) ha hq,
    centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq]
  have hindex : Int.toNat ((N : ℤ) + (n : ℤ)) = N + n := by omega
  have hzero : Int.toNat ((N : ℤ) + 0) = N := by omega
  rw [hindex, hzero, centeredBaileyThetaTerm342_natCast a q ha n]
  have hcentral := entryEndpointEightPhiTerm_central_ne_zero_of_products
    ha hq hqn hprod N
  have hratio := entryEndpointEightPhiTerm_pos_ratio_of_products
    ha hq hqn hprod N n
  field_simp [hcentral] at hratio
  calc
    entryEndpointEightPhiTerm a q N (N + n) =
        entryEndpointEightPhiTerm a q N N *
          a ^ (3 * n) * q ^ (3 * n * (n + 1)) *
          cauchyRightPositiveCorrection342 a q N n := hratio
    _ = _ := by ring

/-- A strict-negative centered index has the same finite radius and the
negative Cauchy correction of magnitude `m+1`. -/
theorem centeredHomogeneousEightPhiTerm_zero_negSucc_split_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N m : ℕ) (hm : m < N) :
    centeredHomogeneousEightPhiTerm a q 0 N (Int.negSucc m) =
      centeredHomogeneousEightPhiTerm a q 0 N 0 *
        (centeredBaileyThetaTerm342 a q (Int.negSucc m) *
          cauchyRightNegativeCorrection342 a q N (m + 1)) := by
  rw [centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
      a q N (Int.negSucc m) ha hq,
    centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq]
  have hindex : Int.toNat ((N : ℤ) + Int.negSucc m) = N - (m + 1) := by
    omega
  have hzero : Int.toNat ((N : ℤ) + 0) = N := by omega
  rw [hindex, hzero, centeredBaileyThetaTerm342_negSucc a q ha m]
  have hcentral := entryEndpointEightPhiTerm_central_ne_zero_of_products
    ha hq hqn hprod N
  have hratio := entryEndpointEightPhiTerm_neg_ratio_of_products
    ha hq hqn hprod N (m + 1) (by omega)
  field_simp [hcentral] at hratio
  rw [show m + 1 - 1 = m by omega] at hratio
  exact hratio.trans (by ring)

/-- The normalized finite endpoint `8phi7` sum is exactly the two centered
Cauchy blocks at one common radius. -/
theorem normalizedEndpointEightSum342_eq_corrections_of_products
    {a q : ℂ} (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (hprod : WatsonCauchyProductRegular a q) (N : ℕ) :
    normalizedEndpointEightSum342 a q N =
      (∑ n ∈ Finset.range (N + 1),
        centeredBaileyThetaTerm342 a q (n : ℤ) *
          cauchyRightPositiveCorrection342 a q N n) +
      ∑ m ∈ Finset.range N,
        centeredBaileyThetaTerm342 a q (Int.negSucc m) *
          cauchyRightNegativeCorrection342 a q N (m + 1) := by
  have hcentralEndpoint := entryEndpointEightPhiTerm_central_ne_zero_of_products
    ha hq hqn hprod N
  have hcentral : centeredHomogeneousEightPhiTerm a q 0 N 0 ≠ 0 := by
    rw [centeredHomogeneousEightPhiTerm_zero_eq_entryEndpoint
      a q N 0 ha hq]
    simpa using hcentralEndpoint
  have hpos :
      (∑ n ∈ Finset.range (N + 1),
          centeredHomogeneousEightPhiTerm a q 0 N (n : ℤ)) =
        ∑ n ∈ Finset.range (N + 1),
          centeredHomogeneousEightPhiTerm a q 0 N 0 *
            (centeredBaileyThetaTerm342 a q (n : ℤ) *
              cauchyRightPositiveCorrection342 a q N n) := by
    apply Finset.sum_congr rfl
    intro n _hn
    exact centeredHomogeneousEightPhiTerm_zero_natCast_split_of_products
      ha hq hqn hprod N n
  have hnegative :
      (∑ m ∈ Finset.range N,
          centeredHomogeneousEightPhiTerm a q 0 N (Int.negSucc m)) =
        ∑ m ∈ Finset.range N,
          centeredHomogeneousEightPhiTerm a q 0 N 0 *
            (centeredBaileyThetaTerm342 a q (Int.negSucc m) *
              cauchyRightNegativeCorrection342 a q N (m + 1)) := by
    apply Finset.sum_congr rfl
    intro m hm
    exact centeredHomogeneousEightPhiTerm_zero_negSucc_split_of_products
      ha hq hqn hprod N m (Finset.mem_range.mp hm)
  unfold normalizedEndpointEightSum342 finiteHomogeneousEightPhiSum
  rw [hpos, hnegative]
  have hfactor :
      (∑ n ∈ Finset.range (N + 1),
          centeredHomogeneousEightPhiTerm a q 0 N 0 *
            (centeredBaileyThetaTerm342 a q (n : ℤ) *
              cauchyRightPositiveCorrection342 a q N n)) +
        (∑ m ∈ Finset.range N,
          centeredHomogeneousEightPhiTerm a q 0 N 0 *
            (centeredBaileyThetaTerm342 a q (Int.negSucc m) *
              cauchyRightNegativeCorrection342 a q N (m + 1))) =
        centeredHomogeneousEightPhiTerm a q 0 N 0 *
          ((∑ n ∈ Finset.range (N + 1),
              centeredBaileyThetaTerm342 a q (n : ℤ) *
                cauchyRightPositiveCorrection342 a q N n) +
            ∑ m ∈ Finset.range N,
              centeredBaileyThetaTerm342 a q (Int.negSucc m) *
                cauchyRightNegativeCorrection342 a q N (m + 1)) := by
    rw [mul_add, Finset.mul_sum, Finset.mul_sum]
  rw [hfactor]
  exact mul_div_cancel_left₀ _ hcentral

/-! ## Tannery convergence to the centered theta series -/

/-- The positive centered endpoint block, extended by zero outside the
finite Cauchy triangle. -/
noncomputable def endpointEightPositiveRadiusTerm342
    (a q : ℂ) (N n : ℕ) : ℂ :=
  if n ≤ N then
    centeredBaileyThetaTerm342 a q (n : ℤ) *
      cauchyRightPositiveCorrection342 a q N n
  else 0

/-- The strict-negative centered endpoint block, extended by zero outside
the finite Cauchy triangle. -/
noncomputable def endpointEightNegativeRadiusTerm342
    (a q : ℂ) (N m : ℕ) : ℂ :=
  if m < N then
    centeredBaileyThetaTerm342 a q (Int.negSucc m) *
      cauchyRightNegativeCorrection342 a q N (m + 1)
  else 0

theorem tendsto_endpointEightPositiveRadiusTerm342
    (a q : ℂ) (ha : a ≠ 0) (hq : q ≠ 0) (hqn : ‖q‖ < 1)
    (n : ℕ) :
    Tendsto (fun N : ℕ => endpointEightPositiveRadiusTerm342 a q N n)
      atTop (nhds (centeredBaileyThetaTerm342 a q (n : ℤ))) := by
  have ht : Tendsto
      (fun N : ℕ => centeredBaileyThetaTerm342 a q (n : ℤ) *
        cauchyRightPositiveCorrection342 a q N n)
      atTop (nhds (centeredBaileyThetaTerm342 a q (n : ℤ) * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyRightPositiveCorrection342_one a q ha hq hqn n)
  have ht' : Tendsto
      (fun N : ℕ => centeredBaileyThetaTerm342 a q (n : ℤ) *
        cauchyRightPositiveCorrection342 a q N n)
      atTop (nhds (centeredBaileyThetaTerm342 a q (n : ℤ))) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_ge_atTop n] with N hN
  simp [endpointEightPositiveRadiusTerm342, hN]

theorem tendsto_endpointEightNegativeRadiusTerm342
    (a q : ℂ) (hq : q ≠ 0) (hqn : ‖q‖ < 1) (m : ℕ) :
    Tendsto (fun N : ℕ => endpointEightNegativeRadiusTerm342 a q N m)
      atTop (nhds (centeredBaileyThetaTerm342 a q (Int.negSucc m))) := by
  have ht : Tendsto
      (fun N : ℕ => centeredBaileyThetaTerm342 a q (Int.negSucc m) *
        cauchyRightNegativeCorrection342 a q N (m + 1))
      atTop (nhds (centeredBaileyThetaTerm342 a q (Int.negSucc m) * 1)) :=
    tendsto_const_nhds.mul
      (tendsto_cauchyRightNegativeCorrection342_one
        a q hq hqn (m + 1))
  have ht' : Tendsto
      (fun N : ℕ => centeredBaileyThetaTerm342 a q (Int.negSucc m) *
        cauchyRightNegativeCorrection342 a q N (m + 1))
      atTop (nhds (centeredBaileyThetaTerm342 a q (Int.negSucc m))) := by
    simpa using ht
  apply ht'.congr'
  filter_upwards [eventually_gt_atTop m] with N hN
  simp [endpointEightNegativeRadiusTerm342, hN]

/-- Tannery's theorem for the nonnegative centered half. -/
theorem tendsto_endpointEightPositiveRadiusSum342
    {a q : ℂ} (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hprod : WatsonCauchyProductRegular a q) :
    Tendsto
      (fun N : ℕ => ∑ n ∈ Finset.range (N + 1),
        centeredBaileyThetaTerm342 a q (n : ℤ) *
          cauchyRightPositiveCorrection342 a q N n)
      atTop (nhds (∑' n : ℕ, centeredBaileyThetaTerm342 a q (n : ℤ))) := by
  have hSQ :
      qPochhammerInfinity (a ^ 2 * q ^ 2 * q ^ 2) (q ^ 2) ≠ 0 := by
    convert hprod.SQ_forward using 1 <;> (try rfl) <;> ring
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyRightPositiveCorrection342_norm_bound
      a q hq hsource.1 hSQ
  have htheta := centeredBaileyThetaTerm342_summable hsource
  have hsum := (summable_int_iff_summable_nat_and_neg.mp htheta).1
  have hbound : Summable
      (fun n : ℕ => C * ‖centeredBaileyThetaTerm342 a q (n : ℤ)‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖endpointEightPositiveRadiusTerm342 a q N n‖ ≤
        C * ‖centeredBaileyThetaTerm342 a q (n : ℤ)‖ :=
    Eventually.of_forall fun N n => by
      by_cases hn : n ≤ N
      · rw [endpointEightPositiveRadiusTerm342, if_pos hn, norm_mul]
        calc
          ‖centeredBaileyThetaTerm342 a q (n : ℤ)‖ *
                ‖cauchyRightPositiveCorrection342 a q N n‖ ≤
              ‖centeredBaileyThetaTerm342 a q (n : ℤ)‖ * C :=
            mul_le_mul_of_nonneg_left (hC N n hn) (norm_nonneg _)
          _ = C * ‖centeredBaileyThetaTerm342 a q (n : ℤ)‖ :=
            mul_comm _ _
      · rw [endpointEightPositiveRadiusTerm342, if_neg hn, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_endpointEightPositiveRadiusTerm342
      a q hsource.2 hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' n : ℕ, endpointEightPositiveRadiusTerm342 a q N n) =
        ∑ n ∈ Finset.range (N + 1),
          centeredBaileyThetaTerm342 a q (n : ℤ) *
            cauchyRightPositiveCorrection342 a q N n := by
    rw [tsum_eq_sum (s := Finset.range (N + 1))]
    · apply Finset.sum_congr rfl
      intro n hn
      rw [endpointEightPositiveRadiusTerm342, if_pos]
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
    · intro n hn
      rw [endpointEightPositiveRadiusTerm342, if_neg]
      simpa [Finset.mem_range, Nat.lt_succ_iff] using hn
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-- Tannery's theorem for the strict-negative centered half. -/
theorem tendsto_endpointEightNegativeRadiusSum342
    {a q : ℂ} (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hprod : WatsonCauchyProductRegular a q) :
    Tendsto
      (fun N : ℕ => ∑ m ∈ Finset.range N,
        centeredBaileyThetaTerm342 a q (Int.negSucc m) *
          cauchyRightNegativeCorrection342 a q N (m + 1))
      atTop (nhds (∑' m : ℕ,
        centeredBaileyThetaTerm342 a q (Int.negSucc m))) := by
  obtain ⟨C, hC0, hC⟩ :=
    exists_cauchyRightNegativeCorrection342_norm_bound
      a q hq hsource.1 hprod.S_backward
  have htheta := centeredBaileyThetaTerm342_summable hsource
  have hneg := (summable_int_iff_summable_nat_and_neg.mp htheta).2
  have hsum : Summable
      (fun m : ℕ => centeredBaileyThetaTerm342 a q (Int.negSucc m)) := by
    first | exact (summable_nat_add_iff 1).2 hneg | (have hsimpa_aux := (summable_nat_add_iff 1).2 hneg; simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (summable_nat_add_iff 1).2 hneg; simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hneg) | simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hneg
  have hbound : Summable
      (fun m : ℕ => C *
        ‖centeredBaileyThetaTerm342 a q (Int.negSucc m)‖) :=
    hsum.norm.mul_left C
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      ‖endpointEightNegativeRadiusTerm342 a q N m‖ ≤
        C * ‖centeredBaileyThetaTerm342 a q (Int.negSucc m)‖ :=
    Eventually.of_forall fun N m => by
      by_cases hm : m < N
      · have hmag : m + 1 ≤ N := by omega
        rw [endpointEightNegativeRadiusTerm342, if_pos hm, norm_mul]
        calc
          ‖centeredBaileyThetaTerm342 a q (Int.negSucc m)‖ *
                ‖cauchyRightNegativeCorrection342 a q N (m + 1)‖ ≤
              ‖centeredBaileyThetaTerm342 a q (Int.negSucc m)‖ * C :=
            mul_le_mul_of_nonneg_left (hC N (m + 1) hmag) (norm_nonneg _)
          _ = C * ‖centeredBaileyThetaTerm342 a q (Int.negSucc m)‖ :=
            mul_comm _ _
      · rw [endpointEightNegativeRadiusTerm342, if_neg hm, norm_zero]
        exact mul_nonneg hC0 (norm_nonneg _)
  have ht := tendsto_tsum_of_dominated_convergence
    hbound
    (tendsto_endpointEightNegativeRadiusTerm342 a q hq hsource.1)
    hdominated
  have hfinite (N : ℕ) :
      (∑' m : ℕ, endpointEightNegativeRadiusTerm342 a q N m) =
        ∑ m ∈ Finset.range N,
          centeredBaileyThetaTerm342 a q (Int.negSucc m) *
            cauchyRightNegativeCorrection342 a q N (m + 1) := by
    rw [tsum_eq_sum (s := Finset.range N)]
    · apply Finset.sum_congr rfl
      intro m hm
      rw [endpointEightNegativeRadiusTerm342,
        if_pos (Finset.mem_range.mp hm)]
    · intro m hm
      rw [endpointEightNegativeRadiusTerm342, if_neg]
      simpa [Finset.mem_range] using hm
  exact ht.congr' (Eventually.of_forall fun N => hfinite N)

/-- The two natural halves are exactly the centered bilateral theta series. -/
theorem centeredBaileyThetaNatTsums342_eq_series
    {a q : ℂ} (hsource : sourceDomain a q) :
    (∑' n : ℕ, centeredBaileyThetaTerm342 a q (n : ℤ)) +
        (∑' m : ℕ, centeredBaileyThetaTerm342 a q (Int.negSucc m)) =
      centeredBaileyThetaSeries342 a q := by
  have htheta := centeredBaileyThetaTerm342_summable hsource
  have hpositive := (summable_int_iff_summable_nat_and_neg.mp htheta).1
  have hnegative : Summable
      (fun m : ℕ => centeredBaileyThetaTerm342 a q (Int.negSucc m)) := by
    have hneg := (summable_int_iff_summable_nat_and_neg.mp htheta).2
    first | exact (summable_nat_add_iff 1).2 hneg | (have hsimpa_aux := (summable_nat_add_iff 1).2 hneg; simp only [Int.negSucc_eq] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := (summable_nat_add_iff 1).2 hneg; simp only [Int.negSucc_eq] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Int.negSucc_eq; simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hneg) | simpa only [Int.negSucc_eq] using (summable_nat_add_iff 1).2 hneg
  unfold centeredBaileyThetaSeries342
  exact (tsum_of_nat_of_neg_add_one hpositive
    (by simpa only [Int.negSucc_eq] using hnegative)).symm

/-- The exact central normalization of the endpoint `8phi7` sum converges to
the reciprocal-orientation Bailey theta series. -/
theorem tendsto_normalizedEndpointEightSum342
    {a q : ℂ} (hq : q ≠ 0) (hsource : sourceDomain a q)
    (hprod : WatsonCauchyProductRegular a q) :
    Tendsto (normalizedEndpointEightSum342 a q) atTop
      (nhds (centeredBaileyThetaSeries342 a q)) := by
  rw [← centeredBaileyThetaNatTsums342_eq_series hsource]
  have ht := (tendsto_endpointEightPositiveRadiusSum342 hq hsource hprod).add
    (tendsto_endpointEightNegativeRadiusSum342 hq hsource hprod)
  apply ht.congr'
  exact Eventually.of_forall fun N =>
    (normalizedEndpointEightSum342_eq_corrections_of_products
      hsource.2 hq hsource.1 hprod N).symm

end RNotes.PartII.Chapter03.Entry_3_4_2


