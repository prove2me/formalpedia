-- Prove2me | Definitions.hex_78.hex_7b.Def_RNotes_PartI_Chapter09_Entry_9_2_2
-- name    : RNotes_PartI_Chapter09_Entry_9_2_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T07:48:41.634458+00:00
-- url     : https://prove2.me/theorems/787b567b-e1d5-53e8-9c69-075de88272a2
-- title:
--   Lost Notebook formalization support module PartI.Chapter09.Entry_9_2_2
-- statement:
--   Support module `RNotes.PartI.Chapter09.Entry_9_2_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 14 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter09.Entry_9_2_2 of the rnote repository at 70aab5fc.

import Definitions.hex_4b.hex_bd.Def_RNotes_PartI_Chapter09_Entry_9_2_1

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 9.2.2

Andrews--Berndt, *Ramanujan's Lost Notebook, Part I*, printed p. 225,
one-based PDF p. 231 (lost notebook p. 41).

With `φ(a) = ∑_{n ≥ 0} a^n q^{n(n+1)/2}/(bq;q)_n` as in (9.2.1),
Entry 9.2.2 (9.2.4) reads

    φ(a) = ∑_{n ≥ 0} (-aq/b;q)_n a^n b^n q^{n(3n+1)/2} (1 + a q^{2n+1})
                       / (bq;q)_n.

Hypotheses: `|q| < 1`, every printed denominator `(bq;q)_n` nonzero, and
`b ≠ 0` (the printed quotient `-aq/b` requires it).

Numerical check (mpmath, three generic complex points `(a,b,q)`):
residuals `< 1e-40`.  Verdict: TRUE.

Proof: the book sets `α = -aq/τ`, `β = -bq` in Rogers--Fine (9.1.1) and lets
`τ → 0`.  (The sign of `β` printed in the book's proof is a misprint: the
left side of (9.1.1) only becomes `φ(a)` with `β = bq`, and that is what is
used here.)  The limit `τ → 0` is the shared reciprocal-endpoint theorem
`Entry_9_5_1.endpointIdentity_unrestricted` with `c = -aq`, `β = bq`, `Q = q`.
We also record the denominator-free version `homogeneousIdentity`, in which
`b^n (-aq/b;q)_n` is replaced by `∏_{k<n} (b + a q^{k+1})`, valid at `b = 0`.
-/

namespace RNotes.PartI.Chapter09.Entry_9_2_2

open RNotes
open RNotes.PartII.Chapter01
open RNotes.PartI.Chapter09.Entry_9_2_1
open Filter
open scoped Topology

noncomputable section

/-- The printed summand of the right side of (9.2.4). -/
noncomputable def literalRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q / b) q n * a ^ n * b ^ n *
      q ^ (n * (3 * n + 1) / 2) * (1 + a * q ^ (2 * n + 1)) /
    Upstream.finiteQPoch (b * q) q n

noncomputable def literalRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q n

/-- Entry 9.2.2, equation (9.2.4), verbatim. -/
def literalStatement (a b q : ℂ) : Prop :=
  phi b q a = literalRightSeries a b q

/-- The homogeneous summand: `b^n (-aq/b;q)_n` replaced by
`∏_{k<n}(b + a q^{k+1})`. -/
noncomputable def homogeneousRightTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer b (-a * q) q n * a ^ n *
      q ^ (n * (3 * n + 1) / 2) * (1 + a * q ^ (2 * n + 1)) /
    Upstream.finiteQPoch (b * q) q n

noncomputable def homogeneousRightSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, homogeneousRightTerm a b q n

/-! ## Exponent bookkeeping -/

theorem pentagonal_exponent (n : ℕ) :
    n * (n + 1) / 2 + n + n * (n - 1) = n * (3 * n + 1) / 2 := by
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num : 0 < 2)
  cases n with
  | zero => simp
  | succ m =>
      have ht : 2 * ((m + 1) * (m + 1 + 1) / 2) = (m + 1) * (m + 1 + 1) :=
        Nat.mul_div_cancel' (Nat.even_mul_succ_self _).two_dvd
      simp only [Nat.add_sub_cancel]
      generalize (m + 1) * (m + 1 + 1) / 2 = T at ht ⊢
      nlinarith [ht]

/-! ## Specializing the endpoint products -/

theorem affine_left_specialization (a q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer 0 (-a * q) q n =
      a ^ n * q ^ (n * (n + 1) / 2) := by
  rw [Entry_1_6_1.affinePochhammer_zero]
  have hback := Entry_1_6_1.backwardTriangular_add n
  have htri : RNotesQseries.triangular n = n * (n + 1) / 2 := rfl
  rw [← htri, ← hback, pow_add, mul_pow, neg_pow]
  have h1 : ((-1 : ℂ) ^ n) * (-1 : ℂ) ^ n = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination (a ^ n * q ^ n * q ^ Entry_1_6_1.backwardTriangular n) * h1

theorem affine_right_shift (a b q : ℂ) (n : ℕ) :
    Entry_1_6_1.affinePochhammer (b * q) (-a * q * q) q n =
      q ^ n * Entry_1_6_1.affinePochhammer b (-a * q) q n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ,
        Entry_1_6_1.affinePochhammer_succ, ih, pow_succ]
      ring

theorem affine_eq_literal (a b q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    Entry_1_6_1.affinePochhammer b (-a * q) q n =
      Upstream.finiteQPoch (-a * q / b) q n * b ^ n := by
  induction n with
  | zero => simp [Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [Entry_1_6_1.affinePochhammer_succ, ih,
        Upstream.finiteQPoch_succ, pow_succ]
      field_simp

theorem homogeneous_eq_literal (a b q : ℂ) (hb : b ≠ 0) (n : ℕ) :
    homogeneousRightTerm a b q n = literalRightTerm a b q n := by
  rw [homogeneousRightTerm, literalRightTerm, affine_eq_literal a b q hb]
  ring

theorem leftTerm_eq_phiTerm (a b q : ℂ) (n : ℕ) :
    RogersFineReciprocalEndpoint.leftTerm (-a * q) (b * q) q 0 n =
      phiTerm b q a n := by
  rw [RogersFineReciprocalEndpoint.leftTerm, affine_left_specialization,
    phiTerm, div_eq_mul_inv]

theorem rightTerm_eq_homogeneous (a b q : ℂ) (n : ℕ) :
    RogersFineReciprocalEndpoint.rightTerm (-a * q) (b * q) q 0 n =
      homogeneousRightTerm a b q n := by
  rw [RogersFineReciprocalEndpoint.rightTerm, affine_left_specialization,
    affine_right_shift, homogeneousRightTerm]
  simp only [zero_mul, Entry_1_3_2.finiteQPoch_zero_parameter, inv_one,
    mul_one]
  rw [← pentagonal_exponent n, pow_add, pow_add]
  have h2 : q ^ (2 * n + 1) = q * q ^ (2 * n) := by ring
  rw [h2, div_eq_mul_inv]
  ring

/-! ## Entry 9.2.2 -/

theorem homogeneousIdentity (a b q : ℂ) (hq : printedDomain q)
    (hden : DenominatorAdmissible b q) :
    phi b q a = homogeneousRightSeries a b q := by
  by_cases hq0 : q = 0
  · subst hq0
    rw [phi, homogeneousRightSeries, tsum_eq_single 0, tsum_eq_single 0]
    · simp [phiTerm, homogeneousRightTerm, Entry_1_6_1.affinePochhammer]
    · intro n hn
      have hpos : n * (3 * n + 1) / 2 ≠ 0 := by
        have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        exact (Nat.div_pos (by nlinarith) (by norm_num)).ne'
      simp [homogeneousRightTerm, zero_pow hpos]
    · intro n hn
      have hpos : n * (n + 1) / 2 ≠ 0 := by
        have h1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
        exact (Nat.div_pos (by nlinarith) (by norm_num)).ne'
      simp [phiTerm, zero_pow hpos]
  · have h := Entry_9_5_1.endpointIdentity_unrestricted
      (-a * q) (b * q) q hq hq0 hden
    rw [RogersFineReciprocalEndpoint.leftSeries,
      RogersFineReciprocalEndpoint.rightSeries] at h
    rw [phi, homogeneousRightSeries]
    calc ∑' n, phiTerm b q a n
        = ∑' n, RogersFineReciprocalEndpoint.leftTerm (-a * q) (b * q) q 0 n :=
          tsum_congr fun n => (leftTerm_eq_phiTerm a b q n).symm
      _ = ∑' n, RogersFineReciprocalEndpoint.rightTerm (-a * q) (b * q) q 0 n := h
      _ = ∑' n, homogeneousRightTerm a b q n :=
          tsum_congr fun n => rightTerm_eq_homogeneous a b q n

theorem identity (a b q : ℂ) (hq : printedDomain q)
    (hden : DenominatorAdmissible b q) (hb : b ≠ 0) :
    literalStatement a b q := by
  rw [literalStatement, homogeneousIdentity a b q hq hden,
    homogeneousRightSeries, literalRightSeries]
  exact tsum_congr fun n => homogeneous_eq_literal a b q hb n

end

end RNotes.PartI.Chapter09.Entry_9_2_2


