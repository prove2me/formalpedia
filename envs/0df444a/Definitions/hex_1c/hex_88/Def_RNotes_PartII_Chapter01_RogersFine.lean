-- Prove2me | Definitions.hex_1c.hex_88.Def_RNotes_PartII_Chapter01_RogersFine
-- name    : RNotes_PartII_Chapter01_RogersFine
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:15:19.597403+00:00
-- url     : https://prove2.me/theorems/1c88649d-b193-5aa4-89df-fe5f5135474a
-- title:
--   Lost Notebook formalization support module PartII.Chapter01.RogersFine
-- statement:
--   Support module `RNotes.PartII.Chapter01.RogersFine` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 58 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter01.RogersFine of the rnote repository at 163a232e.

import Definitions.hex_a6.hex_03.Def_RNotes_PartII_Chapter01_Entry_1_6_1
import Definitions.hex_da.hex_18.Def_RNotes_PartII_Chapter01_EntirePochSeries

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The Rogers--Fine identity in homogeneous form

For `|q|<1` and `|t|<1`, the classical Rogers--Fine identity is

    (1-t) * sum n>=0 (a;q)_n t^n/(b;q)_n
      = sum n>=0 (a;q)_n (a*t*q/b;q)_n
          (b*t)^n q^(n^2-n) (1-a*t*q^(2*n)) /
          ((b;q)_n (t*q;q)_n).

The quotient `a*t*q/b` makes the printed right summand meaningless at
`b=0`, although the product with `b^n` has the polynomial continuation

    b^n (a*t*q/b;q)_n = product k<n, (b-a*t*q^(k+1)).

We use `Entry_1_6_1.affinePochhammer` for this homogeneous product.  The
proof follows the elementary recurrence discovered by H. H. Chan,
S. H. Chan, and Z.-G. Liu (2025): split
`1-a*t*q^(2*n)` as
`(1-t*q^n) + t*q^n*(1-a*q^n)`, reindex one summand, and obtain the same
first-order q-difference equation on both sides.  Iteration is justified by
uniform summable majorants, so the homogeneous error tends to zero.
-/

namespace RNotes.PartII.Chapter01.RogersFine

open RNotes
open Filter
open scoped Topology

/-- The two open-unit-disk hypotheses of the Rogers--Fine identity. -/
def sourceDomain (q t : ℂ) : Prop :=
  ‖q‖ < 1 ∧ ‖t‖ < 1

/-- Every finite denominator `(b;q)_n` is nonzero. -/
def DenominatorAdmissible (b q : ℂ) : Prop :=
  ∀ n : ℕ, RNotes.Upstream.finiteQPoch b q n ≠ 0

/-- The summand on the elementary left side. -/
noncomputable def leftTerm (a b q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a q n /
      RNotes.Upstream.finiteQPoch b q n * t ^ n

noncomputable def leftSeries (a b q t : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm a b q t n

/-- The homogeneous continuation of
`b^n (a*t*q/b;q)_n`. -/
noncomputable def homogeneousPochhammer
    (a b q t : ℂ) (n : ℕ) : ℂ :=
  Entry_1_6_1.affinePochhammer b (a * t * q) q n

/-- The numerator common to the three Rogers--Fine summands. -/
noncomputable def coreNumerator (a b q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a q n *
    homogeneousPochhammer a b q t n *
    t ^ n * q ^ (n * (n - 1))

/-- The common finite denominator. -/
noncomputable def coreDenominator (b q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch b q n *
    RNotes.Upstream.finiteQPoch (t * q) q n

/-- The common q-hypergeometric factor before the final Rogers--Fine
linear factor is split. -/
noncomputable def coreTerm (a b q t : ℂ) (n : ℕ) : ℂ :=
  coreNumerator a b q t n / coreDenominator b q t n

/-- The Rogers--Fine transformed summand with the removable `b=0`
singularity already removed. -/
noncomputable def rightTerm (a b q t : ℂ) (n : ℕ) : ℂ :=
  coreTerm a b q t n * (1 - a * t * q ^ (2 * n))

noncomputable def rightSeries (a b q t : ℂ) : ℂ :=
  ∑' n : ℕ, rightTerm a b q t n

/-- The classical quotient summand, retained only to state the exact
relation with the homogeneous continuation. -/
noncomputable def literalRightTerm (a b q t : ℂ) (n : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a q n *
      RNotes.Upstream.finiteQPoch (a * t * q / b) q n *
      (b * t) ^ n * q ^ (n * (n - 1)) *
      (1 - a * t * q ^ (2 * n)) /
    (RNotes.Upstream.finiteQPoch b q n *
      RNotes.Upstream.finiteQPoch (t * q) q n)

noncomputable def literalRightSeries (a b q t : ℂ) : ℂ :=
  ∑' n : ℕ, literalRightTerm a b q t n

noncomputable def literalStatement (a b q t : ℂ) : Prop :=
  (1 - t) * leftSeries a b q t = literalRightSeries a b q t

/-- The denominator-free Rogers--Fine statement. -/
noncomputable def statement (a b q t : ℂ) : Prop :=
  (1 - t) * leftSeries a b q t = rightSeries a b q t

@[simp] theorem homogeneousPochhammer_zero (a b q t : ℂ) :
    homogeneousPochhammer a b q t 0 = 1 := by
  simp [homogeneousPochhammer, Entry_1_6_1.affinePochhammer]

theorem homogeneousPochhammer_succ (a b q t : ℂ) (n : ℕ) :
    homogeneousPochhammer a b q t (n + 1) =
      homogeneousPochhammer a b q t n *
        (b - a * t * q * q ^ n) := by
  exact Entry_1_6_1.affinePochhammer_succ b (a * t * q) q n

/-- Away from `b=0`, the homogeneous product is the literal product printed
in Rogers--Fine. -/
theorem finitePoch_mul_pow_eq_homogeneousPochhammer
    (a b q t : ℂ) (hb : b ≠ 0) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (a * t * q / b) q n * b ^ n =
      homogeneousPochhammer a b q t n := by
  induction n with
  | zero => simp [homogeneousPochhammer, Entry_1_6_1.affinePochhammer]
  | succ n ih =>
      rw [RNotes.Upstream.finiteQPoch_succ, pow_succ,
        homogeneousPochhammer_succ, ← ih]
      field_simp [hb]

theorem rightTerm_eq_literalRightTerm (a b q t : ℂ)
    (hb0 : b ≠ 0) (n : ℕ) :
    rightTerm a b q t n = literalRightTerm a b q t n := by
  rw [rightTerm, literalRightTerm, coreTerm, coreNumerator,
    coreDenominator,
    ← finitePoch_mul_pow_eq_homogeneousPochhammer a b q t hb0 n]
  rw [mul_pow]
  ring

/-! ## Convergence estimates -/

theorem denominatorAdmissible_shift (b q : ℂ)
    (hb : DenominatorAdmissible b q) :
    DenominatorAdmissible (b * q) q :=
  finiteQPoch_shift_ne_zero b q hb

theorem denominatorAdmissible_shift_pow (b q : ℂ)
    (hb : DenominatorAdmissible b q) (N : ℕ) :
    DenominatorAdmissible (b * q ^ N) q := by
  induction N with
  | zero => simpa using hb
  | succ N ih =>
      have h := denominatorAdmissible_shift (b * q ^ N) q ih
      simpa [pow_succ, mul_assoc] using h

theorem tq_denominatorAdmissible (q t : ℂ)
    (hsource : sourceDomain q t) :
    DenominatorAdmissible (t * q) q := by
  intro n
  apply finiteQPoch_ne_zero_of_factors
  intro k
  rw [qPochhammerFactor]
  apply sub_ne_zero.mpr
  intro hzero
  have hnorm : ‖t * q‖ * ‖q‖ ^ k = 1 := by
    rw [← norm_pow, ← norm_mul, ← hzero]
    simp
  have hparameter : ‖t * q‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg t) hsource.2 hsource.1.le
  have hlt : ‖t * q‖ * ‖q‖ ^ k < 1 := by
    have hpow := pow_le_one₀ (norm_nonneg q) hsource.1.le (n := k)
    calc
      ‖t * q‖ * ‖q‖ ^ k ≤ ‖t * q‖ * 1 := by gcongr
      _ = ‖t * q‖ := by ring
      _ < 1 := hparameter
  exact (ne_of_lt hlt) hnorm

/-- Quadratic q-decay dominates an arbitrary nonnegative exponential
factor, in the backward exponent `n*(n-1)`. -/
theorem summable_pow_mul_backwardQuadratic
    (K : ℝ) (q : ℂ) (hK : 0 ≤ K) (hq : ‖q‖ < 1) :
    Summable (fun n : ℕ => K ^ n * ‖q ^ (n * (n - 1))‖) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hbase := EntirePochSeries.summable_pow_mul_triangular K (q ^ 2) hK hq2
  have htail : Summable (fun n : ℕ =>
      K ^ (n + 1) * ‖q ^ ((n + 1) * ((n + 1) - 1))‖) := by
    apply (hbase.mul_left K).congr
    intro n
    have hn : (n + 1) * n = n ^ 2 + n := by ring
    have htri : 2 * RNotesQseries.triangular n = n ^ 2 + n := by
      rw [RNotesQseries.two_mul_triangular]
      ring
    rw [show (n + 1) - 1 = n by omega, hn, ← htri, ← pow_mul,
      pow_succ]
    ring
  exact (summable_nat_add_iff (f := fun n : ℕ =>
    K ^ n * ‖q ^ (n * (n - 1))‖) 1).mp (by simpa using htail)

/-- The elementary left series is absolutely summable. -/
theorem leftTerm_summable (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Summable (leftTerm a b q t) := by
  obtain ⟨Ca, hCa⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound a q hsource.1
  have hbinf := qPochhammerInfinity_ne_zero_of_finiteQPoch
    b q hsource.1 hb
  obtain ⟨Cb, hCb⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound b q hsource.1 hbinf
  have hgeom :=
    (summable_geometric_of_lt_one (norm_nonneg t) hsource.2).mul_left
      (Ca * Cb)
  apply hgeom.of_norm_bounded
  intro n
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hcoeff :
      ‖RNotes.Upstream.finiteQPoch a q n‖ *
        ‖(RNotes.Upstream.finiteQPoch b q n)⁻¹‖ ≤ Ca * Cb :=
    mul_le_mul (hCa n) (hCb n) (norm_nonneg _) hCa0
  rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  exact mul_le_mul_of_nonneg_right hcoeff (pow_nonneg (norm_nonneg t) n)

/-- The homogeneous finite product has the elementary exponential bound
needed for Rogers--Fine convergence. -/
theorem norm_homogeneousPochhammer_le (a b q t : ℂ)
    (hq : ‖q‖ < 1) (n : ℕ) :
    ‖homogeneousPochhammer a b q t n‖ ≤
      (‖b‖ + ‖a * t * q‖) ^ n := by
  first | exact (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n)
        | (have hsimpa_aux := (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n); simp [homogeneousPochhammer, Entry_1_6_1.affinePochhammer, Entry_1_3_2.scaledFinitePoch, norm_neg] at hsimpa_aux; exact hsimpa_aux)
        | (have hsimpa_aux := (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n); simp [homogeneousPochhammer, Entry_1_6_1.affinePochhammer, Entry_1_3_2.scaledFinitePoch, norm_neg] at hsimpa_aux ⊢; exact hsimpa_aux)
        | (delta homogeneousPochhammer; simpa [homogeneousPochhammer, Entry_1_6_1.affinePochhammer, Entry_1_3_2.scaledFinitePoch, norm_neg] using (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n))
        | (delta Entry_1_6_1.affinePochhammer; simpa [homogeneousPochhammer, Entry_1_6_1.affinePochhammer, Entry_1_3_2.scaledFinitePoch, norm_neg] using (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n))
        | (delta Entry_1_3_2.scaledFinitePoch; simpa [homogeneousPochhammer, Entry_1_6_1.affinePochhammer, Entry_1_3_2.scaledFinitePoch, norm_neg] using (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n))
        | (delta norm_neg; simpa [homogeneousPochhammer, Entry_1_6_1.affinePochhammer, Entry_1_3_2.scaledFinitePoch, norm_neg] using (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n))
        | simpa [homogeneousPochhammer, Entry_1_6_1.affinePochhammer, Entry_1_3_2.scaledFinitePoch, norm_neg] using (Entry_1_3_2.norm_scaledFinitePoch_le_general b (-(a * t * q)) q hq n)

/-- The common core series is absolutely summable. -/
theorem coreTerm_summable (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Summable (coreTerm a b q t) := by
  obtain ⟨Ca, hCa⟩ :=
    Entry_1_4_3.exists_finiteQPoch_norm_bound a q hsource.1
  have hbinf := qPochhammerInfinity_ne_zero_of_finiteQPoch
    b q hsource.1 hb
  obtain ⟨Cb, hCb⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound b q hsource.1 hbinf
  have htq : ‖t * q‖ < 1 := by
    rw [norm_mul]
    exact mul_lt_one_of_nonneg_of_lt_one_left
      (norm_nonneg t) hsource.2 hsource.1.le
  have htqinf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (t * q) q htq hsource.1
  obtain ⟨Ct, hCt⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (t * q) q hsource.1 htqinf
  have hCt0 : 0 ≤ Ct :=
    (norm_nonneg
      ((RNotes.Upstream.finiteQPoch (t * q) q 0)⁻¹)).trans (hCt 0)
  let K : ℝ := (‖b‖ + ‖a * t * q‖) * ‖t‖
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hquad := summable_pow_mul_backwardQuadratic K q hK hsource.1
  have hmajor := hquad.mul_left (Ca * Cb * Ct)
  apply hmajor.of_norm_bounded
  intro n
  have hCa0 : 0 ≤ Ca := (norm_nonneg _).trans (hCa 0)
  have hCb0 : 0 ≤ Cb := (norm_nonneg _).trans (hCb 0)
  have hCt0 : 0 ≤ Ct := (norm_nonneg _).trans (hCt 0)
  simp only [coreTerm, coreNumerator, coreDenominator, div_eq_mul_inv,
    mul_inv, norm_mul, norm_pow]
  have htarget :
    ‖RNotes.Upstream.finiteQPoch a q n‖ *
          ‖homogeneousPochhammer a b q t n‖ *
          ‖(RNotes.Upstream.finiteQPoch b q n)⁻¹‖ *
          ‖(RNotes.Upstream.finiteQPoch (t * q) q n)⁻¹‖ *
          ‖t‖ ^ n * ‖q‖ ^ (n * (n - 1)) ≤
        (Ca * Cb * Ct) *
          (K ^ n * ‖q‖ ^ (n * (n - 1))) := by
      have hh := norm_homogeneousPochhammer_le a b q t hsource.1 n
      dsimp [K]
      rw [mul_pow]
      have hprod :
          ‖RNotes.Upstream.finiteQPoch a q n‖ *
              ‖homogeneousPochhammer a b q t n‖ *
              ‖(RNotes.Upstream.finiteQPoch b q n)⁻¹‖ *
              ‖(RNotes.Upstream.finiteQPoch (t * q) q n)⁻¹‖ ≤
            Ca * (‖b‖ + ‖a * t * q‖) ^ n * Cb * Ct := by
        gcongr
        · exact hCa n
        · exact hCb n
        · exact hCt n
      calc
        _ ≤
            (Ca * (‖b‖ + ‖a * t * q‖) ^ n * Cb * Ct) *
              ‖t‖ ^ n * ‖q‖ ^ (n * (n - 1)) := by
          gcongr
        _ = _ := by ring
  convert htarget using 1 <;> (try rfl) <;> ring

/-- The transformed Rogers--Fine series is absolutely summable. -/
theorem rightTerm_summable (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Summable (rightTerm a b q t) := by
  have hcore := coreTerm_summable a b q t hsource hb
  have hmajor := hcore.norm.mul_left (1 + ‖a * t‖)
  apply hmajor.of_norm_bounded
  intro n
  rw [rightTerm, norm_mul]
  have hpow : ‖q‖ ^ (2 * n) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  calc
    ‖coreTerm a b q t n‖ * ‖1 - a * t * q ^ (2 * n)‖ ≤
        ‖coreTerm a b q t n‖ *
          (1 + ‖a * t‖ * ‖q‖ ^ (2 * n)) := by
      gcongr
      simpa [norm_mul, norm_pow] using norm_sub_le 1 (a * t * q ^ (2 * n))
    _ ≤ ‖coreTerm a b q t n‖ * (1 + ‖a * t‖) := by
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg (a * t)) hpow
    _ = (1 + ‖a * t‖) * ‖coreTerm a b q t n‖ := by ring

/-! ## The elementary q-difference equation -/

/-- The first piece produced by
`1-a*t*q^(2*n) = (1-t*q^n)+t*q^n*(1-a*q^n)`. -/
noncomputable def firstPiece (a b q t : ℂ) (n : ℕ) : ℂ :=
  coreTerm a b q t n * (1 - t * q ^ n)

/-- The complementary piece in the elementary split. -/
noncomputable def secondPiece (a b q t : ℂ) (n : ℕ) : ℂ :=
  coreTerm a b q t n * (t * q ^ n * (1 - a * q ^ n))

theorem rightTerm_eq_firstPiece_add_secondPiece
    (a b q t : ℂ) (n : ℕ) :
    rightTerm a b q t n =
      firstPiece a b q t n + secondPiece a b q t n := by
  unfold rightTerm firstPiece secondPiece
  ring

@[simp] theorem firstPiece_zero (a b q t : ℂ) :
    firstPiece a b q t 0 = 1 - t := by
  simp [firstPiece, coreTerm, coreNumerator, coreDenominator]

/-- Simultaneously shifting both homogeneous parameters extracts `q^n`. -/
theorem homogeneousPochhammer_shift (a b q t : ℂ) (n : ℕ) :
    homogeneousPochhammer (a * q) (b * q) q t n =
      q ^ n * homogeneousPochhammer a b q t n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [homogeneousPochhammer_succ, homogeneousPochhammer_succ,
        ih, pow_succ]
      ring

/-- The backward quadratic exponent gains exactly `2*n` at the next
index. -/
theorem backwardQuadratic_succ (q : ℂ) (n : ℕ) :
    q ^ ((n + 1) * ((n + 1) - 1)) =
      q ^ (n * (n - 1)) * q ^ (2 * n) := by
  cases n with
  | zero => simp
  | succ n =>
      rw [Nat.succ_sub_one, Nat.succ_sub_one, ← pow_add]
      congr 1
      ring

/-- The finite quotient occurring in the recurrence shifts without
introducing a division by `1-a`. -/
theorem finiteRatio_shift (a b q : ℂ)
    (hb : DenominatorAdmissible b q) (n : ℕ) :
    (1 - a) / (1 - b) *
        (RNotes.Upstream.finiteQPoch (a * q) q n /
          RNotes.Upstream.finiteQPoch (b * q) q n) =
      (RNotes.Upstream.finiteQPoch a q n /
          RNotes.Upstream.finiteQPoch b q n) *
        ((1 - a * q ^ n) / (1 - b * q ^ n)) := by
  have hb0 : 1 - b ≠ 0 := by
    simpa [RNotes.Upstream.finiteQPoch] using hb 1
  have hbn := hb n
  have hbshift := denominatorAdmissible_shift b q hb n
  have hfactor : 1 - b * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch b q hb n
  have haRel := finiteQPoch_parameter_shift a q n
  have hbRel := finiteQPoch_parameter_shift b q n
  field_simp [hb0, hbn, hbshift, hfactor]
  calc
    (1 - a) * RNotes.Upstream.finiteQPoch (a * q) q n *
          RNotes.Upstream.finiteQPoch b q n * (1 - b * q ^ n) =
        (1 - a * q ^ n) * RNotes.Upstream.finiteQPoch a q n *
          RNotes.Upstream.finiteQPoch b q n * (1 - b * q ^ n) := by
      rw [haRel]
    _ = (1 - a * q ^ n) * RNotes.Upstream.finiteQPoch a q n *
          ((1 - b) * RNotes.Upstream.finiteQPoch (b * q) q n) := by
      rw [hbRel]
      ring
    _ = _ := by ring

/-- The shifted transformed core, after multiplication by its recurrence
coefficient, is expressed through the unshifted core. -/
theorem scaled_coreTerm_shift (a b q t : ℂ)
    (hb : DenominatorAdmissible b q) (n : ℕ) :
    t * (1 - a) / (1 - b) *
        coreTerm (a * q) (b * q) q t n =
      coreTerm a b q t n *
        (t * q ^ n * (1 - a * q ^ n) / (1 - b * q ^ n)) := by
  unfold coreTerm coreNumerator coreDenominator
  rw [homogeneousPochhammer_shift]
  calc
    t * (1 - a) / (1 - b) *
          ((RNotes.Upstream.finiteQPoch (a * q) q n *
                (q ^ n * homogeneousPochhammer a b q t n) *
                t ^ n * q ^ (n * (n - 1))) /
              (RNotes.Upstream.finiteQPoch (b * q) q n *
                RNotes.Upstream.finiteQPoch (t * q) q n)) =
        ((1 - a) / (1 - b) *
            (RNotes.Upstream.finiteQPoch (a * q) q n /
              RNotes.Upstream.finiteQPoch (b * q) q n)) *
          homogeneousPochhammer a b q t n /
          RNotes.Upstream.finiteQPoch (t * q) q n *
          t ^ n * q ^ (n * (n - 1)) * (t * q ^ n) := by ring
    _ =
        ((RNotes.Upstream.finiteQPoch a q n /
              RNotes.Upstream.finiteQPoch b q n) *
            ((1 - a * q ^ n) / (1 - b * q ^ n))) *
          homogeneousPochhammer a b q t n /
          RNotes.Upstream.finiteQPoch (t * q) q n *
          t ^ n * q ^ (n * (n - 1)) * (t * q ^ n) := by
      rw [finiteRatio_shift a b q hb n]
    _ = coreTerm a b q t n *
        (t * q ^ n * (1 - a * q ^ n) / (1 - b * q ^ n)) := by
      unfold coreTerm coreNumerator coreDenominator
      ring

/-- The numerator of the transformed core has a denominator-free
first-order recurrence. -/
theorem coreNumerator_succ (a b q t : ℂ) (n : ℕ) :
    coreNumerator a b q t (n + 1) =
      coreNumerator a b q t n *
        ((1 - a * q ^ n) * (b - a * t * q * q ^ n) *
          t * q ^ (2 * n)) := by
  unfold coreNumerator
  rw [RNotes.Upstream.finiteQPoch_succ,
    homogeneousPochhammer_succ, backwardQuadratic_succ, pow_succ]
  ring

/-- The denominator of the transformed core has the matching
first-order recurrence. -/
theorem coreDenominator_succ (b q t : ℂ) (n : ℕ) :
    coreDenominator b q t (n + 1) =
      coreDenominator b q t n *
        ((1 - b * q ^ n) * (1 - t * q * q ^ n)) := by
  unfold coreDenominator
  rw [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ]
  ring

/-- The first-order ratio of consecutive core terms, written without any
new quotient. -/
theorem coreTerm_succ_recurrence (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) (n : ℕ) :
    (1 - b * q ^ n) * (1 - t * q * q ^ n) *
        coreTerm a b q t (n + 1) =
      (1 - a * q ^ n) * (b - a * t * q * q ^ n) *
        t * q ^ (2 * n) * coreTerm a b q t n := by
  have hbn := hb n
  have hfactorB : 1 - b * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch b q hb n
  have htden := tq_denominatorAdmissible q t hsource
  have htn := htden n
  have hfactorT : 1 - t * q * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch (t * q) q htden n
  have hden : coreDenominator b q t n ≠ 0 := by
    exact mul_ne_zero hbn htn
  have hfac :
      (1 - b * q ^ n) * (1 - t * q * q ^ n) ≠ 0 :=
    mul_ne_zero hfactorB hfactorT
  have hfactorT' : 1 - q ^ n * t * q ≠ 0 := by
    convert hfactorT using 1 <;> (try rfl) <;> ring
  unfold coreTerm
  rw [coreNumerator_succ, coreDenominator_succ]
  field_simp [hden, hfac, hfactorT']

/-- Cancelling the last `(t*q;q)_{n+1}` factor gives the reindexed first
piece in terms of the preceding core. -/
theorem firstPiece_succ_eq_coreTerm (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) (n : ℕ) :
    firstPiece a b q t (n + 1) =
      coreTerm a b q t n *
        (t * q ^ (2 * n) * (1 - a * q ^ n) *
          (b - a * t * q * q ^ n) / (1 - b * q ^ n)) := by
  have hfactorB : 1 - b * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch b q hb n
  have hrec := coreTerm_succ_recurrence a b q t hsource hb n
  unfold firstPiece
  rw [show t * q ^ (n + 1) = t * q * q ^ n by rw [pow_succ']; ring]
  calc
    coreTerm a b q t (n + 1) * (1 - t * q * q ^ n) =
        ((1 - a * q ^ n) * (b - a * t * q * q ^ n) *
          t * q ^ (2 * n) * coreTerm a b q t n) /
            (1 - b * q ^ n) := by
      apply (eq_div_iff hfactorB).2
      linear_combination hrec
    _ = coreTerm a b q t n *
        (t * q ^ (2 * n) * (1 - a * q ^ n) *
          (b - a * t * q * q ^ n) / (1 - b * q ^ n)) := by
      ring

/-- After reindexing the first pieces, adjacent pieces combine into a
shifted Rogers--Fine summand. -/
theorem firstPiece_succ_add_secondPiece (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) (n : ℕ) :
    firstPiece a b q t (n + 1) + secondPiece a b q t n =
      t * (1 - a) / (1 - b) * rightTerm (a * q) (b * q) q t n := by
  have hfactorB : 1 - b * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch b q hb n
  have hfactorB' : 1 - q ^ n * b ≠ 0 := by
    simpa [mul_comm] using hfactorB
  rw [firstPiece_succ_eq_coreTerm a b q t hsource hb n, secondPiece]
  calc
    _ = coreTerm a b q t n *
        (t * q ^ n * (1 - a * q ^ n) / (1 - b * q ^ n) *
          (1 - a * t * q ^ (2 * n + 1))) := by
      field_simp [hfactorB, hfactorB']
      rw [show q ^ (2 * n + 1) = q * q ^ (2 * n) by
        rw [pow_add, pow_one]; ring]
      ring
    _ = (t * (1 - a) / (1 - b) *
          coreTerm (a * q) (b * q) q t n) *
        (1 - a * q * t * q ^ (2 * n)) := by
      rw [scaled_coreTerm_shift a b q t hb n]
      rw [show a * q * t * q ^ (2 * n) =
          a * t * q ^ (2 * n + 1) by
        rw [pow_add, pow_one]; ring]
      ring
    _ = t * (1 - a) / (1 - b) *
        rightTerm (a * q) (b * q) q t n := by
      rw [rightTerm]
      ring

theorem firstPiece_summable (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Summable (firstPiece a b q t) := by
  have hcore := coreTerm_summable a b q t hsource hb
  have hmajor := hcore.norm.mul_left (1 + ‖t‖)
  apply hmajor.of_norm_bounded
  intro n
  rw [firstPiece, norm_mul]
  have hpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  calc
    ‖coreTerm a b q t n‖ * ‖1 - t * q ^ n‖ ≤
        ‖coreTerm a b q t n‖ * (1 + ‖t‖ * ‖q‖ ^ n) := by
      gcongr
      simpa [norm_mul, norm_pow] using norm_sub_le 1 (t * q ^ n)
    _ ≤ ‖coreTerm a b q t n‖ * (1 + ‖t‖) := by
      gcongr
      exact mul_le_of_le_one_right (norm_nonneg t) hpow
    _ = (1 + ‖t‖) * ‖coreTerm a b q t n‖ := by ring

theorem secondPiece_summable (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Summable (secondPiece a b q t) := by
  have hcore := coreTerm_summable a b q t hsource hb
  have hmajor := hcore.norm.mul_left (‖t‖ * (1 + ‖a‖))
  apply hmajor.of_norm_bounded
  intro n
  rw [secondPiece, norm_mul, norm_mul, norm_mul, norm_pow]
  have hpow : ‖q‖ ^ n ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hsource.1.le
  have htq : ‖t‖ * ‖q‖ ^ n ≤ ‖t‖ := by
    simpa using mul_le_mul_of_nonneg_left hpow (norm_nonneg t)
  have haq : ‖a‖ * ‖q‖ ^ n ≤ ‖a‖ := by
    simpa using mul_le_mul_of_nonneg_left hpow (norm_nonneg a)
  have hsub : ‖1 - a * q ^ n‖ ≤ 1 + ‖a‖ * ‖q‖ ^ n := by
    simpa [norm_mul, norm_pow] using norm_sub_le 1 (a * q ^ n)
  calc
    ‖coreTerm a b q t n‖ *
          (‖t‖ * ‖q‖ ^ n * ‖1 - a * q ^ n‖) ≤
        ‖coreTerm a b q t n‖ *
          (‖t‖ * 1 * (1 + ‖a‖ * ‖q‖ ^ n)) := by
      have hinner :
          ‖t‖ * ‖q‖ ^ n * ‖1 - a * q ^ n‖ ≤
            ‖t‖ * 1 * (1 + ‖a‖ * ‖q‖ ^ n) := by
        exact mul_le_mul (by simpa using htq) hsub
          (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
    _ ≤ ‖coreTerm a b q t n‖ * (‖t‖ * (1 + ‖a‖)) := by
      have hinner :
          ‖t‖ * 1 * (1 + ‖a‖ * ‖q‖ ^ n) ≤
            ‖t‖ * (1 + ‖a‖) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left
          (by linarith [haq]) (norm_nonneg t)
      exact mul_le_mul_of_nonneg_left hinner (norm_nonneg _)
    _ = (‖t‖ * (1 + ‖a‖)) * ‖coreTerm a b q t n‖ := by ring

/-- The homogeneous transformed series obeys the elementary Rogers--Fine
recurrence. -/
theorem rightSeries_functional (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    rightSeries a b q t =
      1 - t + t * (1 - a) / (1 - b) *
        rightSeries (a * q) (b * q) q t := by
  have hfirst := firstPiece_summable a b q t hsource hb
  have hsecond := secondPiece_summable a b q t hsource hb
  have hfirstShift :
      Summable (fun n : ℕ => firstPiece a b q t (n + 1)) := by
    simpa [Function.comp_def] using
      hfirst.comp_injective Nat.succ_injective
  calc
    rightSeries a b q t =
        ∑' n : ℕ, (firstPiece a b q t n + secondPiece a b q t n) := by
      rw [rightSeries]
      exact tsum_congr (rightTerm_eq_firstPiece_add_secondPiece a b q t)
    _ = (∑' n : ℕ, firstPiece a b q t n) +
        ∑' n : ℕ, secondPiece a b q t n :=
      hfirst.tsum_add hsecond
    _ = 1 - t +
        ((∑' n : ℕ, firstPiece a b q t (n + 1)) +
          ∑' n : ℕ, secondPiece a b q t n) := by
      rw [hfirst.tsum_eq_zero_add, firstPiece_zero]
      ring
    _ = 1 - t + ∑' n : ℕ,
        (firstPiece a b q t (n + 1) + secondPiece a b q t n) := by
      rw [hfirstShift.tsum_add hsecond]
    _ = 1 - t + ∑' n : ℕ,
        (t * (1 - a) / (1 - b) *
          rightTerm (a * q) (b * q) q t n) := by
      congr 1
      exact tsum_congr
        (firstPiece_succ_add_secondPiece a b q t hsource hb)
    _ = 1 - t + t * (1 - a) / (1 - b) *
        rightSeries (a * q) (b * q) q t := by
      rw [tsum_mul_left, rightSeries]

/-- Removing the initial term from the elementary left series produces
the same shifted coefficient as on the transformed side. -/
theorem leftTerm_succ_shift (a b q t : ℂ)
    (hb : DenominatorAdmissible b q) (n : ℕ) :
    leftTerm a b q t (n + 1) =
      t * (1 - a) / (1 - b) *
        leftTerm (a * q) (b * q) q t n := by
  have hbn := hb n
  have hfactorB : 1 - b * q ^ n ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch b q hb n
  calc
    leftTerm a b q t (n + 1) =
        (RNotes.Upstream.finiteQPoch a q n /
            RNotes.Upstream.finiteQPoch b q n) *
          ((1 - a * q ^ n) / (1 - b * q ^ n)) * t ^ (n + 1) := by
      unfold leftTerm
      rw [RNotes.Upstream.finiteQPoch_succ,
        RNotes.Upstream.finiteQPoch_succ]
      field_simp [hbn, hfactorB]
    _ = ((1 - a) / (1 - b) *
          (RNotes.Upstream.finiteQPoch (a * q) q n /
            RNotes.Upstream.finiteQPoch (b * q) q n)) * t ^ (n + 1) := by
      rw [finiteRatio_shift a b q hb n]
    _ = t * (1 - a) / (1 - b) *
        leftTerm (a * q) (b * q) q t n := by
      unfold leftTerm
      rw [pow_succ]
      ring

/-- The elementary left series obeys the same inhomogeneous recurrence
after multiplication by `1-t`. -/
theorem leftSeries_functional (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    (1 - t) * leftSeries a b q t =
      1 - t + t * (1 - a) / (1 - b) *
        ((1 - t) * leftSeries (a * q) (b * q) q t) := by
  have hleft := leftTerm_summable a b q t hsource hb
  have htail :
      Summable (fun n : ℕ => leftTerm a b q t (n + 1)) := by
    simpa [Function.comp_def] using
      hleft.comp_injective Nat.succ_injective
  have hseries :
      leftSeries a b q t =
        1 + t * (1 - a) / (1 - b) *
          leftSeries (a * q) (b * q) q t := by
    calc
      leftSeries a b q t =
          leftTerm a b q t 0 +
            ∑' n : ℕ, leftTerm a b q t (n + 1) := by
        rw [leftSeries, hleft.tsum_eq_zero_add]
      _ = 1 + ∑' n : ℕ,
          (t * (1 - a) / (1 - b) *
            leftTerm (a * q) (b * q) q t n) := by
        simp only [leftTerm_succ_shift a b q t hb]
        simp [leftTerm]
      _ = 1 + t * (1 - a) / (1 - b) *
          leftSeries (a * q) (b * q) q t := by
        rw [tsum_mul_left, leftSeries]
  rw [hseries]
  ring

noncomputable def difference (a b q t : ℂ) : ℂ :=
  rightSeries a b q t - (1 - t) * leftSeries a b q t

theorem difference_functional (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    difference a b q t =
      t * (1 - a) / (1 - b) *
        difference (a * q) (b * q) q t := by
  rw [difference, difference,
    rightSeries_functional a b q t hsource hb,
    leftSeries_functional a b q t hsource hb]
  ring

/-! The iteration and uniform-decay argument are completed below. -/

noncomputable def multiplier (a b q t : ℂ) (N : ℕ) : ℂ :=
  RNotes.Upstream.finiteQPoch a q N /
    RNotes.Upstream.finiteQPoch b q N * t ^ N

/-- One more q-difference step appends the next quotient factor to the
finite multiplier. -/
theorem multiplier_succ (a b q t : ℂ)
    (hb : DenominatorAdmissible b q) (N : ℕ) :
    multiplier a b q t (N + 1) =
      multiplier a b q t N *
        (t * (1 - a * q ^ N) / (1 - b * q ^ N)) := by
  have hbN := hb N
  have hfactorB : 1 - b * q ^ N ≠ 0 := by
    simpa [qPochhammerFactor] using
      qPochhammerFactor_ne_zero_of_finiteQPoch b q hb N
  unfold multiplier
  rw [RNotes.Upstream.finiteQPoch_succ,
    RNotes.Upstream.finiteQPoch_succ, pow_succ]
  field_simp [hbN, hfactorB]

theorem difference_iterate (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) (N : ℕ) :
    difference a b q t =
      multiplier a b q t N *
        difference (a * q ^ N) (b * q ^ N) q t := by
  induction N with
  | zero => simp [multiplier]
  | succ N ih =>
      have hbN := denominatorAdmissible_shift_pow b q hb N
      calc
        difference a b q t =
            multiplier a b q t N *
              difference (a * q ^ N) (b * q ^ N) q t := ih
        _ = multiplier a b q t N *
              (t * (1 - a * q ^ N) / (1 - b * q ^ N) *
                difference ((a * q ^ N) * q)
                  ((b * q ^ N) * q) q t) := by
            rw [difference_functional
              (a * q ^ N) (b * q ^ N) q t hsource hbN]
        _ = multiplier a b q t (N + 1) *
              difference (a * q ^ (N + 1))
                (b * q ^ (N + 1)) q t := by
            rw [multiplier_succ a b q t hb N]
            simp only [pow_succ]
            ring

/-- All shifted finite denominators `(b*q^N;q)_n` share one norm bound
for their inverses. -/
theorem exists_shiftedDenominator_inv_norm_bound (b q : ℂ)
    (hq : ‖q‖ < 1) (hb : DenominatorAdmissible b q) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ N n : ℕ,
      ‖(RNotes.Upstream.finiteQPoch (b * q ^ N) q n)⁻¹‖ ≤ D := by
  have hb' : QGauss.DenominatorAdmissible b q := by
    simpa [DenominatorAdmissible, QGauss.DenominatorAdmissible] using hb
  simpa only using
    QGauss.exists_shiftedDenominator_inv_norm_bound b q hq hb'

/-- Along the simultaneous q-shift orbit, the elementary series converges
termwise to the geometric series.  The domination is eventually geometric:
once `a*q^N` is small, the elementary finite-product bound has ratio below
one. -/
theorem leftSeries_shift_tendsto (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Tendsto (fun N : ℕ => leftSeries (a * q ^ N) (b * q ^ N) q t)
      atTop (nhds (∑' n : ℕ, t ^ n)) := by
  obtain ⟨D, hD0, hD⟩ :=
    exists_shiftedDenominator_inv_norm_bound b q hsource.1 hb
  let δ : ℝ := (1 - ‖t‖) / 2
  let r : ℝ := (1 + δ) * ‖t‖
  have hδ0 : 0 ≤ δ := by
    dsimp [δ]
    linarith [hsource.2]
  have hδpos : 0 < δ := by
    dsimp [δ]
    linarith [hsource.2]
  have hr0 : 0 ≤ r := by
    dsimp [r]
    positivity
  have hr1 : r < 1 := by
    dsimp [r, δ]
    nlinarith [norm_nonneg t, hsource.2]
  have hbound : Summable (fun n : ℕ => D * r ^ n) :=
    (summable_geometric_of_lt_one hr0 hr1).mul_left D
  have hparameter :
      Tendsto (fun N : ℕ => a * q ^ N) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsource.1).const_mul a
  have hsmall : ∀ᶠ N : ℕ in atTop, ‖a * q ^ N‖ < δ :=
    (tendsto_norm.comp hparameter).eventually
      (eventually_lt_nhds (by simpa using hδpos))
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ => leftTerm (a * q ^ N) (b * q ^ N) q t n)
        atTop (nhds (t ^ n)) := by
    have hnum := tendsto_finiteQPoch_parameter_qpow a q hsource.1 n
    have hden := tendsto_finiteQPoch_parameter_qpow b q hsource.1 n
    simpa [leftTerm] using (hnum.div hden one_ne_zero).mul_const (t ^ n)
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖leftTerm (a * q ^ N) (b * q ^ N) q t n‖ ≤
          D * r ^ n := by
    filter_upwards [hsmall] with N hN n
    have hnum :
        ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ ≤
          (1 + δ) ^ n := by
      simpa [mul_comm] using
        (EntirePochSeries.norm_finiteQPoch_parameter_le
          1 q (a * q ^ N) δ hsource.1 hδ0 hN.le n)
    have hden := hD N n
    rw [leftTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
    calc
      ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ *
            ‖(RNotes.Upstream.finiteQPoch (b * q ^ N) q n)⁻¹‖ *
          ‖t‖ ^ n ≤
          (1 + δ) ^ n * D * ‖t‖ ^ n := by
        gcongr
      _ = D * r ^ n := by
        dsimp [r]
        rw [mul_pow]
        ring
  have ht := tendsto_tsum_of_dominated_convergence
    hbound hpointwise hdominated
  simpa [leftSeries] using ht

/-- Shifting both homogeneous parameters by `q^N` extracts
`(q^N)^n` from the finite product. -/
theorem homogeneousPochhammer_shift_pow (a b q t : ℂ) (N n : ℕ) :
    homogeneousPochhammer (a * q ^ N) (b * q ^ N) q t n =
      (q ^ N) ^ n * homogeneousPochhammer a b q t n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [homogeneousPochhammer_succ, homogeneousPochhammer_succ,
        ih, pow_succ]
      ring

/-- Along the same orbit, the transformed Rogers--Fine series tends to
its constant term.  Its homogeneous finite product contributes the decisive
factor `(q^N)^n`; the fixed backward-quadratic factor supplies a summable
majorant for arbitrary `a` and `b`. -/
theorem rightSeries_shift_tendsto (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Tendsto (fun N : ℕ => rightSeries (a * q ^ N) (b * q ^ N) q t)
      atTop (nhds 1) := by
  obtain ⟨D, hD0, hD⟩ :=
    exists_shiftedDenominator_inv_norm_bound b q hsource.1 hb
  have htqinf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (t * q) q (by
      rw [norm_mul]
      exact mul_lt_one_of_nonneg_of_lt_one_left
        (norm_nonneg t) hsource.2 hsource.1.le) hsource.1
  obtain ⟨Ct, hCt⟩ :=
    Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (t * q) q hsource.1 htqinf
  have hCt_nonneg : 0 ≤ Ct :=
    (norm_nonneg
      ((RNotes.Upstream.finiteQPoch (t * q) q 0)⁻¹)).trans (hCt 0)
  let K : ℝ :=
    (1 + ‖a‖) * (‖b‖ + ‖a * t * q‖) * ‖t‖
  let C : ℝ := D * Ct * (1 + ‖a * t‖)
  have hK0 : 0 ≤ K := by
    dsimp [K]
    positivity
  have hbound : Summable (fun n : ℕ =>
      C * (K ^ n * ‖q ^ (n * (n - 1))‖)) :=
    (summable_pow_mul_backwardQuadratic K q hK0 hsource.1).mul_left C
  let limitTerm : ℕ → ℂ := fun n => if n = 0 then 1 else 0
  have hparameter :
      Tendsto (fun N : ℕ => a * q ^ N) atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsource.1).const_mul a
  have hpointwise (n : ℕ) :
      Tendsto
        (fun N : ℕ => rightTerm (a * q ^ N) (b * q ^ N) q t n)
        atTop (nhds (limitTerm n)) := by
    cases n with
    | zero =>
        have hone : Tendsto (fun _ : ℕ => (1 : ℂ)) atTop (nhds 1) :=
          tendsto_const_nhds
        have ht := hone.sub (hparameter.mul_const t)
        simpa [rightTerm, coreTerm, coreNumerator, coreDenominator,
          limitTerm] using ht
    | succ n =>
        have hqpow : ‖q ^ (n + 1)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hsource.1 (Nat.succ_ne_zero n)
        have hvanish :
            Tendsto
              (fun N : ℕ => homogeneousPochhammer
                (a * q ^ N) (b * q ^ N) q t (n + 1))
              atTop (nhds 0) := by
          have hp :=
            (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hqpow).mul_const
              (homogeneousPochhammer a b q t (n + 1))
          have hp0 : Tendsto
              (fun N : ℕ => (q ^ (n + 1)) ^ N *
                homogeneousPochhammer a b q t (n + 1))
              atTop (nhds 0) := by
            simpa using hp
          apply hp0.congr'
          exact Eventually.of_forall fun N => by
            change (q ^ (n + 1)) ^ N *
                homogeneousPochhammer a b q t (n + 1) =
              homogeneousPochhammer
                (a * q ^ N) (b * q ^ N) q t (n + 1)
            rw [homogeneousPochhammer_shift_pow]
            rw [← pow_mul, ← pow_mul, Nat.mul_comm]
        have hnum :=
          tendsto_finiteQPoch_parameter_qpow a q hsource.1 (n + 1)
        have hden :=
          tendsto_finiteQPoch_parameter_qpow b q hsource.1 (n + 1)
        have htqconst : Tendsto
            (fun _ : ℕ => RNotes.Upstream.finiteQPoch
              (t * q) q (n + 1)) atTop
            (nhds (RNotes.Upstream.finiteQPoch (t * q) q (n + 1))) :=
          tendsto_const_nhds
        have htqne := tq_denominatorAdmissible q t hsource (n + 1)
        have hnumerator : Tendsto
            (fun N : ℕ => coreNumerator
              (a * q ^ N) (b * q ^ N) q t (n + 1))
            atTop (nhds 0) := by
          simpa [coreNumerator] using
            (((hnum.mul hvanish).mul_const (t ^ (n + 1))).mul_const
              (q ^ ((n + 1) * ((n + 1) - 1))))
        have hdenominator : Tendsto
            (fun N : ℕ => coreDenominator (b * q ^ N) q t (n + 1))
            atTop
              (nhds (RNotes.Upstream.finiteQPoch (t * q) q (n + 1))) := by
          simpa [coreDenominator] using hden.mul htqconst
        have hcore : Tendsto
            (fun N : ℕ => coreTerm
              (a * q ^ N) (b * q ^ N) q t (n + 1))
            atTop (nhds 0) := by
          first | exact hnumerator.div hdenominator htqne | (have hsimpa_aux := hnumerator.div hdenominator htqne; simp [coreTerm] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hnumerator.div hdenominator htqne; simp [coreTerm] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta coreTerm; simpa [coreTerm] using hnumerator.div hdenominator htqne) | simpa [coreTerm] using hnumerator.div hdenominator htqne
        have hlinear : Tendsto
            (fun N : ℕ =>
              1 - (a * q ^ N) * t * q ^ (2 * (n + 1)))
            atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub
            ((hparameter.mul_const t).mul_const (q ^ (2 * (n + 1))))
        simpa [rightTerm, limitTerm] using hcore.mul hlinear
  have hdominated :
      ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
        ‖rightTerm (a * q ^ N) (b * q ^ N) q t n‖ ≤
          C * (K ^ n * ‖q ^ (n * (n - 1))‖) := by
    exact Eventually.of_forall fun N n => by
      have hqN : ‖q ^ N‖ ≤ 1 := by
        rw [norm_pow]
        exact pow_le_one₀ (norm_nonneg q) hsource.1.le
      have hq2n : ‖q‖ ^ (2 * n) ≤ 1 :=
        pow_le_one₀ (norm_nonneg q) hsource.1.le
      have hnum :
          ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ ≤
            (1 + ‖a‖) ^ n := by
        have hz : ‖q ^ N‖ ≤ (1 : ℝ) := hqN
        simpa [mul_comm] using
          (EntirePochSeries.norm_finiteQPoch_parameter_le
            a q (q ^ N) 1 hsource.1 (by norm_num) hz n)
      have hhom :
          ‖homogeneousPochhammer
              (a * q ^ N) (b * q ^ N) q t n‖ ≤
            (‖b‖ + ‖a * t * q‖) ^ n := by
        rw [homogeneousPochhammer_shift_pow, norm_mul, norm_pow]
        calc
          ‖q ^ N‖ ^ n * ‖homogeneousPochhammer a b q t n‖ ≤
              1 ^ n * (‖b‖ + ‖a * t * q‖) ^ n := by
            gcongr
            exact norm_homogeneousPochhammer_le a b q t hsource.1 n
          _ = _ := by simp
      have hlinear :
          ‖1 - (a * q ^ N) * t * q ^ (2 * n)‖ ≤
            1 + ‖a * t‖ := by
        calc
          ‖1 - (a * q ^ N) * t * q ^ (2 * n)‖ ≤
              1 + ‖a * t‖ * ‖q ^ N‖ * ‖q‖ ^ (2 * n) := by
            simpa [norm_mul, norm_pow, mul_assoc, mul_left_comm,
              mul_comm] using
              norm_sub_le 1 ((a * q ^ N) * t * q ^ (2 * n))
          _ ≤ 1 + ‖a * t‖ * 1 * 1 := by
            gcongr
          _ = 1 + ‖a * t‖ := by ring
      have hden := hD N n
      have hCt' := hCt n
      simp only [rightTerm, coreTerm, coreNumerator, coreDenominator,
        div_eq_mul_inv, mul_inv, norm_mul, norm_pow]
      have htarget :
          ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ *
                ‖homogeneousPochhammer
                  (a * q ^ N) (b * q ^ N) q t n‖ *
                ‖(RNotes.Upstream.finiteQPoch (b * q ^ N) q n)⁻¹‖ *
                ‖(RNotes.Upstream.finiteQPoch (t * q) q n)⁻¹‖ *
                ‖1 - (a * q ^ N) * t * q ^ (2 * n)‖ *
                ‖t‖ ^ n * ‖q‖ ^ (n * (n - 1)) ≤
              C * (K ^ n * ‖q‖ ^ (n * (n - 1))) := by
        dsimp [C, K]
        rw [show ((1 + ‖a‖) * (‖b‖ + ‖a * t * q‖) * ‖t‖) ^ n =
            (1 + ‖a‖) ^ n * (‖b‖ + ‖a * t * q‖) ^ n *
              ‖t‖ ^ n by rw [mul_pow, mul_pow]]
        have hcoeff :
            ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ *
                  ‖homogeneousPochhammer
                    (a * q ^ N) (b * q ^ N) q t n‖ *
                  ‖(RNotes.Upstream.finiteQPoch (b * q ^ N) q n)⁻¹‖ *
                  ‖(RNotes.Upstream.finiteQPoch (t * q) q n)⁻¹‖ *
                  ‖1 - (a * q ^ N) * t * q ^ (2 * n)‖ ≤
                (1 + ‖a‖) ^ n * (‖b‖ + ‖a * t * q‖) ^ n *
                  D * Ct * (1 + ‖a * t‖) := by
          have h₁ :
              ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ *
                  ‖homogeneousPochhammer
                    (a * q ^ N) (b * q ^ N) q t n‖ ≤
                (1 + ‖a‖) ^ n *
                  (‖b‖ + ‖a * t * q‖) ^ n :=
            mul_le_mul hnum hhom (norm_nonneg _) (by positivity)
          have h₂ :
              ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ *
                    ‖homogeneousPochhammer
                      (a * q ^ N) (b * q ^ N) q t n‖ *
                    ‖(RNotes.Upstream.finiteQPoch
                      (b * q ^ N) q n)⁻¹‖ ≤
                (1 + ‖a‖) ^ n *
                  (‖b‖ + ‖a * t * q‖) ^ n * D :=
            mul_le_mul h₁ hden (norm_nonneg _) (by positivity)
          have h₃ :
              ‖RNotes.Upstream.finiteQPoch (a * q ^ N) q n‖ *
                      ‖homogeneousPochhammer
                        (a * q ^ N) (b * q ^ N) q t n‖ *
                      ‖(RNotes.Upstream.finiteQPoch
                        (b * q ^ N) q n)⁻¹‖ *
                    ‖(RNotes.Upstream.finiteQPoch (t * q) q n)⁻¹‖ ≤
                (1 + ‖a‖) ^ n *
                  (‖b‖ + ‖a * t * q‖) ^ n * D * Ct :=
            mul_le_mul h₂ hCt' (norm_nonneg _) (by positivity)
          have hupper :
              0 ≤ (1 + ‖a‖) ^ n *
                (‖b‖ + ‖a * t * q‖) ^ n * D * Ct := by
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hD0)
              hCt_nonneg
          exact mul_le_mul h₃ hlinear (norm_nonneg _) hupper
        calc
          _ ≤ ((1 + ‖a‖) ^ n * (‖b‖ + ‖a * t * q‖) ^ n *
                D * Ct * (1 + ‖a * t‖)) *
              ‖t‖ ^ n * ‖q‖ ^ (n * (n - 1)) := by
            gcongr
          _ = _ := by ring
      convert htarget using 1 <;> (try rfl) <;> ring
  have ht := tendsto_tsum_of_dominated_convergence
    hbound hpointwise hdominated
  simpa [rightSeries, limitTerm] using ht

/-- The iterated error itself tends to zero: the transformed side tends to
one, while multiplication by `1-t` turns the geometric limit of the
elementary side into one. -/
theorem difference_shift_tendsto_zero (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Tendsto
      (fun N : ℕ => difference (a * q ^ N) (b * q ^ N) q t)
      atTop (nhds 0) := by
  have hleft := leftSeries_shift_tendsto a b q t hsource hb
  have hright := rightSeries_shift_tendsto a b q t hsource hb
  have hgeom := tsum_geometric_of_norm_lt_one hsource.2
  have htne : 1 - t ≠ 0 := by
    intro h
    have ht1 : t = 1 := (sub_eq_zero.mp h).symm
    have htnorm := hsource.2
    rw [ht1, norm_one] at htnorm
    exact (lt_irrefl 1) htnorm
  have hscaled : Tendsto
      (fun N : ℕ => (1 - t) *
        leftSeries (a * q ^ N) (b * q ^ N) q t)
      atTop (nhds 1) := by
    have ht := hleft.const_mul (1 - t)
    convert ht using 1 <;> (try rfl)
    rw [hgeom]
    field_simp [htne]
  simpa [difference] using hright.sub hscaled

theorem difference_shift_bounded (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    IsBoundedUnder (· ≤ ·) atTop
      ((‖·‖) ∘ fun N : ℕ =>
        difference (a * q ^ N) (b * q ^ N) q t) := by
  have ht := difference_shift_tendsto_zero a b q t hsource hb
  simpa [Function.comp_def] using ht.norm.isBoundedUnder_le

theorem multiplier_tendsto_zero (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    Tendsto (multiplier a b q t) atTop (nhds 0) := by
  have hbinf := qPochhammerInfinity_ne_zero_of_finiteQPoch
    b q hsource.1 hb
  have hratio :=
    (tendsto_finiteQPoch_atTop a q hsource.1).div
      (tendsto_finiteQPoch_atTop b q hsource.1) hbinf
  have ht := tendsto_pow_atTop_nhds_zero_of_norm_lt_one hsource.2
  change Tendsto (fun N : ℕ =>
    (RNotes.Upstream.finiteQPoch a q N /
      RNotes.Upstream.finiteQPoch b q N) * t ^ N) atTop (nhds 0)
  first | exact hratio.mul ht | (have hsimpa_aux := hratio.mul ht; simp only [mul_zero] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hratio.mul ht; simp only [mul_zero] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta mul_zero; simpa only [mul_zero] using hratio.mul ht) | simpa only [mul_zero] using hratio.mul ht

/-- The homogeneous Rogers--Fine identity, including the removable point
`b=0`. -/
theorem identity (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) :
    statement a b q t := by
  have hproduct :=
    (multiplier_tendsto_zero a b q t hsource hb).zero_mul_isBoundedUnder_le
      (difference_shift_bounded a b q t hsource hb)
  have hconstant : Tendsto (fun _ : ℕ => difference a b q t)
      atTop (nhds (difference a b q t)) := tendsto_const_nhds
  have hconstantZero : Tendsto (fun _ : ℕ => difference a b q t)
      atTop (nhds 0) := by
    apply hproduct.congr'
    exact Eventually.of_forall fun N =>
      (difference_iterate a b q t hsource hb N).symm
  have hzero : difference a b q t = 0 :=
    tendsto_nhds_unique hconstant hconstantZero
  have heq :
      rightSeries a b q t = (1 - t) * leftSeries a b q t := by
    exact sub_eq_zero.mp (by simpa [difference] using hzero)
  exact heq.symm

/-- Away from the removable quotient point `b=0`, the homogeneous theorem
is exactly the classical Rogers--Fine identity. -/
theorem regularLocusIdentity (a b q t : ℂ)
    (hsource : sourceDomain q t)
    (hb : DenominatorAdmissible b q) (hb0 : b ≠ 0) :
    literalStatement a b q t := by
  have h := identity a b q t hsource hb
  rw [statement] at h
  rw [literalStatement, literalRightSeries]
  calc
    (1 - t) * leftSeries a b q t = rightSeries a b q t := h
    _ = ∑' n : ℕ, literalRightTerm a b q t n := by
      rw [rightSeries]
      exact tsum_congr (rightTerm_eq_literalRightTerm a b q t hb0)

end RNotes.PartII.Chapter01.RogersFine


