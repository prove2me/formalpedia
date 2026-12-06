-- Prove2me | Definitions.hex_33.hex_b7.Def_RNotes_PartII_Chapter02_Entry_2_3_2
-- name    : RNotes_PartII_Chapter02_Entry_2_3_2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T23:37:32.422274+00:00
-- url     : https://prove2.me/theorems/33b77b9a-6cfa-52c7-96dc-1b0db9638a4f
-- title:
--   Lost Notebook formalization support module PartII.Chapter02.Entry_2_3_2
-- statement:
--   Support module `RNotes.PartII.Chapter02.Entry_2_3_2` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 36 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter02.Entry_2_3_2 of the rnote repository at 10f18208.

import Definitions.hex_a1.hex_e5.Def_RNotes_PartII_Chapter02_BoundaryLimitingSearsThomae
import Definitions.hex_83.hex_28.Def_RNotes_PartII_Chapter01_Entry_1_7_14

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 2.3.2

Entry 2.3.2, notebook page 34, states that for `|q|<1`,

    sum n>=0 (-1;q)_n^2 q^(n(n+1)/2)
      / ((q;q)_n (q;q^2)_n) = phi(q) / phi(-q).

The printed proof specializes the limiting Sears--Thomae transformation at
`A=B=-1`, `D=q^(1/2)`, and `E=-q^(1/2)`.  Its subsequent calculation introduces
fourth roots and fractional powers to project a q-binomial series onto its
even indices.

We retain the mathematical structure but remove both informal points.  The
new Abel extension of limiting Sears--Thomae justifies the boundary upper
parameter `A=-1`.  We choose algebraic roots `r^2=q` and `z^2=r`, never write
a fractional or negative exponent, and express the transformed series as the
even part of a q-binomial series with base `r`.  A direct parity split of the
bilateral theta series then evaluates that even part.  The case `q=0` is
separated before roots are chosen, so every cancellation is regular.
-/

namespace RNotes.PartII.Chapter02.Entry_2_3_2

open RNotes
open SearsThomae
open LimitingSearsThomae
open BoundaryLimitingSearsThomae
open Filter
open scoped Topology

/-- The surrounding Chapter 2 analytic convention. -/
def chapterDomain (q : ℂ) : Prop := ‖q‖ < 1

/-- The summand printed in Entry 2.3.2. -/
noncomputable def leftTerm (q : ℂ) (n : ℕ) : ℂ :=
  (RNotes.Upstream.finiteQPoch (-1) q n) ^ 2 *
      q ^ RNotesQseries.triangular n /
    (RNotes.Upstream.finiteQPoch q q n *
      RNotes.Upstream.finiteQPoch q (q ^ 2) n)

/-- The source series. -/
noncomputable def leftSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, leftTerm q n

/-- The exact source assertion.  In the repository notation,
`phiNeg (-q)=phi(q)` and `phiNeg q=phi(-q)`. -/
noncomputable def statement (q : ℂ) : Prop :=
  leftSeries q =
    Chapter01.Entry_1_4_9.phiNeg (-q) /
      Chapter01.Entry_1_4_9.phiNeg q

/-! ## Root and denominator facts -/

theorem norm_sq_lt_one (q : ℂ) (hq : chapterDomain q) :
    ‖q ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one q hq

/-- Every finite denominator in the printed series and its theta denominator
is nonzero on the chapter disk. -/
theorem sourceDenominators (q : ℂ) (hq : chapterDomain q) :
    (∀ n : ℕ, RNotes.Upstream.finiteQPoch q q n ≠ 0) ∧
      (∀ n : ℕ, RNotes.Upstream.finiteQPoch q (q ^ 2) n ≠ 0) ∧
      Chapter01.Entry_1_4_9.phiNeg q ≠ 0 := by
  have hq2 := norm_sq_lt_one q hq
  refine ⟨finiteEulerPochhammer_ne_zero q hq, ?_,
    Chapter01.Entry_1_7_13.phiNeg_ne_zero q hq⟩
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2

/-- A square root of a point in the chapter disk is again in the disk. -/
theorem root_norm_lt_one (q r : ℂ) (hq : chapterDomain q)
    (hr : r ^ 2 = q) : ‖r‖ < 1 :=
  Chapter01.Entry_1_7_6.sqrt_norm_lt_one q r hq hr

/-- Parameters of norm less than one give admissible finite lower products. -/
theorem root_admissible (q r : ℂ) (hq : chapterDomain q)
    (hrnorm : ‖r‖ < 1) : DenominatorAdmissible r q := by
  intro n
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    r q hrnorm hq n

/-! ## The boundary Sears specialization -/

/-- Pairing the two root parameters gives the odd finite Euler product:
`(r;q)_n(-r;q)_n=(q;q^2)_n` when `r^2=q`. -/
theorem finite_root_pair (q r : ℂ) (hr : r ^ 2 = q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch r q n *
        RNotes.Upstream.finiteQPoch (-r) q n =
      RNotes.Upstream.finiteQPoch q (q ^ 2) n := by
  have hpair := Chapter01.Entry_1_4_6.finitePoch_mul_neg r q n
  simpa [show r * r = r ^ 2 by ring, hr] using hpair

/-- The specialized left Sears summand is literally the source summand. -/
theorem limitingLeftTerm_eq_leftTerm
    (q r : ℂ) (hr : r ^ 2 = q) (hq : chapterDomain q) (n : ℕ) :
    limitingLeftTerm (-1) (-1) r (-r) q n = leftTerm q n := by
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hq2 := norm_sq_lt_one q hq
  have hodd :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hq2 n
  have hpair := finite_root_pair q r hr n
  have hpower :
      (-1 : ℂ) ^ n *
          (r * -r / ((-1 : ℂ) * (-1 : ℂ))) ^ n *
          q ^ Nat.choose n 2 =
        q ^ RNotesQseries.triangular n := by
    have hratio : r * -r / ((-1 : ℂ) * (-1 : ℂ)) = -q := by
      rw [show r * -r = -(r ^ 2) by ring, hr]
      ring
    rw [hratio, show (-q) ^ n = (-1 : ℂ) ^ n * q ^ n by
      rw [show -q = (-1 : ℂ) * q by ring, mul_pow]]
    have hsign : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
      rw [← mul_pow]
      norm_num
    rw [show RNotesQseries.triangular n = Nat.choose n 2 + n by
      rw [RNotesQseries.triangular,
        RNotes.forward_triangular_eq_choose_add]]
    rw [pow_add]
    calc
      (-1 : ℂ) ^ n * ((-1 : ℂ) ^ n * q ^ n) *
            q ^ Nat.choose n 2 =
          ((-1 : ℂ) ^ n * (-1 : ℂ) ^ n) *
            (q ^ n * q ^ Nat.choose n 2) := by ring
      _ = q ^ Nat.choose n 2 * q ^ n := by rw [hsign]; ring
  unfold limitingLeftTerm leftTerm
  calc
    (-1 : ℂ) ^ n * RNotes.Upstream.finiteQPoch (-1) q n *
            RNotes.Upstream.finiteQPoch (-1) q n /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch r q n *
            RNotes.Upstream.finiteQPoch (-r) q n) *
          (r * -r / ((-1 : ℂ) * (-1 : ℂ))) ^ n *
          q ^ Nat.choose n 2 =
        (RNotes.Upstream.finiteQPoch (-1) q n) ^ 2 *
          ((-1 : ℂ) ^ n *
            (r * -r / ((-1 : ℂ) * (-1 : ℂ))) ^ n *
            q ^ Nat.choose n 2) /
          (RNotes.Upstream.finiteQPoch q q n *
            (RNotes.Upstream.finiteQPoch r q n *
              RNotes.Upstream.finiteQPoch (-r) q n)) := by ring
    _ = (RNotes.Upstream.finiteQPoch (-1) q n) ^ 2 *
          q ^ RNotesQseries.triangular n /
          (RNotes.Upstream.finiteQPoch q q n *
            RNotes.Upstream.finiteQPoch q (q ^ 2) n) := by
      rw [hpower, hpair]

/-- Hence the complete specialized Sears left series is the printed series. -/
theorem limitingLeft_eq_leftSeries
    (q r : ℂ) (hr : r ^ 2 = q) (hq : chapterDomain q) :
    limitingLeft (-1) (-1) r (-r) q = leftSeries q := by
  rw [limitingLeft, leftSeries]
  exact tsum_congr fun n => limitingLeftTerm_eq_leftTerm q r hr hq n

/-! ## Even q-binomial form of the transformed series -/

/-- The even-index part of the q-binomial series used after the Sears
specialization. -/
noncomputable def evenBinomialSeries (r z : ℂ) : ℂ :=
  ∑' n : ℕ, qBinomialTerm (-1) r z (2 * n)

/-- Finite products with base `r` split into their even and odd factors. -/
theorem finite_half_base_products
    (q r : ℂ) (hr : r ^ 2 = q) (n : ℕ) :
    RNotes.Upstream.finiteQPoch (-1) r (2 * n) =
        RNotes.Upstream.finiteQPoch (-1) q n *
          RNotes.Upstream.finiteQPoch (-r) q n ∧
      RNotes.Upstream.finiteQPoch r r (2 * n) =
        RNotes.Upstream.finiteQPoch r q n *
          RNotes.Upstream.finiteQPoch q q n := by
  constructor
  · have h := Chapter01.Entry_1_4_6.finitePoch_even_odd (-1) r n
    simpa [hr, show (-1 : ℂ) * r = -r by ring] using h
  · have h := Chapter01.Entry_1_4_6.finitePoch_even_odd r r n
    simpa [hr, show r * r = r ^ 2 by ring] using h

/-- One transformed Sears term is one even q-binomial coefficient. -/
theorem limitingRightTerm_eq_evenBinomialTerm
    (q r z : ℂ) (hr : r ^ 2 = q) (hz : z ^ 2 = r)
    (hq : chapterDomain q) (n : ℕ) :
    limitingRightTerm (-1) (-1) r (-r) q n =
      qBinomialTerm (-1) r z (2 * n) := by
  have hrnorm := root_norm_lt_one q r hq hr
  have hrden := finiteEulerPochhammer_ne_zero r hrnorm (2 * n)
  have hEuler := finiteEulerPochhammer_ne_zero q hq n
  have hrfinite :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      r q hrnorm hq n
  have hproducts := finite_half_base_products q r hr n
  have hzpow : z ^ (2 * n) = r ^ n := by rw [pow_mul, hz]
  unfold limitingRightTerm qBinomialTerm
    qBinomialCoefficient
  rw [show r / (-1 : ℂ) = -r by ring,
    show (-r) / (-1 : ℂ) = r by ring,
    hproducts.1, hproducts.2, hzpow]
  field_simp [hrden, hEuler, hrfinite]

/-- The specialized transformed series is exactly the even q-binomial
series. -/
theorem limitingRight_eq_evenBinomialSeries
    (q r z : ℂ) (hr : r ^ 2 = q) (hz : z ^ 2 = r)
    (hq : chapterDomain q) :
    limitingRight (-1) (-1) r (-r) q = evenBinomialSeries r z := by
  rw [limitingRight, evenBinomialSeries]
  exact tsum_congr fun n =>
    limitingRightTerm_eq_evenBinomialTerm q r z hr hz hq n

/-! ## Elementary even projection of the q-binomial series -/

theorem qBinomialTerm_neg_even (r z : ℂ) (n : ℕ) :
    qBinomialTerm (-1) r (-z) (2 * n) =
      qBinomialTerm (-1) r z (2 * n) := by
  unfold qBinomialTerm
  rw [(by simp : Even (2 * n)).neg_pow]

theorem qBinomialTerm_neg_odd (r z : ℂ) (n : ℕ) :
    qBinomialTerm (-1) r (-z) (2 * n + 1) =
      -qBinomialTerm (-1) r z (2 * n + 1) := by
  unfold qBinomialTerm
  rw [(by simp : Odd (2 * n + 1)).neg_pow]
  ring

/-- Adding the q-binomial series at opposite arguments kills every odd
coefficient and doubles every even coefficient. -/
theorem qBinomial_even_projection (r z : ℂ)
    (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    qBinomialSeries (-1) r z + qBinomialSeries (-1) r (-z) =
      2 * evenBinomialSeries r z := by
  have hs := qBinomialSeries_summable (-1) r z hr hz
  have hsn := qBinomialSeries_summable (-1) r (-z) hr (by simpa using hz)
  have hse : Summable (fun n : ℕ => qBinomialTerm (-1) r z (2 * n)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hso : Summable (fun n : ℕ => qBinomialTerm (-1) r z (2 * n + 1)) :=
    hs.comp_injective (fun _ _ h => by omega)
  have hsne : Summable (fun n : ℕ => qBinomialTerm (-1) r (-z) (2 * n)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hsno : Summable (fun n : ℕ =>
      qBinomialTerm (-1) r (-z) (2 * n + 1)) :=
    hsn.comp_injective (fun _ _ h => by omega)
  have hsplit := tsum_even_add_odd (f := qBinomialTerm (-1) r z) hse hso
  have hsplitNeg :=
    tsum_even_add_odd (f := qBinomialTerm (-1) r (-z)) hsne hsno
  rw [qBinomialSeries, qBinomialSeries, ← hsplit, ← hsplitNeg]
  have heven :
      (∑' n : ℕ, qBinomialTerm (-1) r (-z) (2 * n)) =
        ∑' n : ℕ, qBinomialTerm (-1) r z (2 * n) :=
    tsum_congr (qBinomialTerm_neg_even r z)
  have hodd :
      (∑' n : ℕ, qBinomialTerm (-1) r (-z) (2 * n + 1)) =
        -(∑' n : ℕ, qBinomialTerm (-1) r z (2 * n + 1)) := by
    calc
      (∑' n : ℕ, qBinomialTerm (-1) r (-z) (2 * n + 1)) =
          ∑' n : ℕ, -qBinomialTerm (-1) r z (2 * n + 1) :=
        tsum_congr (qBinomialTerm_neg_odd r z)
      _ = -(∑' n : ℕ, qBinomialTerm (-1) r z (2 * n + 1)) := by
        rw [tsum_neg]
  rw [heven, hodd, evenBinomialSeries]
  ring

/-- The q-binomial theorem turns the even projection into a symmetric sum of
two product quotients.  We keep the denominator-cleared form used later. -/
theorem evenBinomial_product_cross
    (r z : ℂ) (hr : ‖r‖ < 1) (hz : ‖z‖ < 1) :
    2 * qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
        evenBinomialSeries r z =
      qPochhammerInfinity z r ^ 2 +
        qPochhammerInfinity (-z) r ^ 2 := by
  have hprojection := qBinomial_even_projection r z hr hz
  have hplus := qBinomialTheorem (-1) r z hr hz
  have hminus := qBinomialTheorem (-1) r (-z) hr (by simpa using hz)
  have hplus' :
      qBinomialSeries (-1) r z =
        qPochhammerInfinity (-z) r / qPochhammerInfinity z r := by
    simpa using hplus
  have hminus' :
      qBinomialSeries (-1) r (-z) =
        qPochhammerInfinity z r / qPochhammerInfinity (-z) r := by
    simpa using hminus
  rw [hplus', hminus'] at hprojection
  have hz0 := qPochhammerInfinity_ne_zero_of_norm_lt_one z r hz hr
  have hnegz0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-z) r (by simpa using hz) hr
  calc
    2 * qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
          evenBinomialSeries r z =
        qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
          (2 * evenBinomialSeries r z) := by ring
    _ = qPochhammerInfinity z r * qPochhammerInfinity (-z) r *
          (qPochhammerInfinity (-z) r / qPochhammerInfinity z r +
            qPochhammerInfinity z r /
              qPochhammerInfinity (-z) r) := by rw [← hprojection]
    _ = qPochhammerInfinity z r ^ 2 +
          qPochhammerInfinity (-z) r ^ 2 := by
      field_simp [hz0, hnegz0]
      ring

/-- Infinite sign pairing at the two algebraic roots. -/
theorem infinite_half_base_pair
    (q r z : ℂ) (hr : r ^ 2 = q) (hz : z ^ 2 = r)
    (hrnorm : ‖r‖ < 1) :
    qPochhammerInfinity z r * qPochhammerInfinity (-z) r =
      qPochhammerInfinity r q := by
  have hpair := qPochhammerInfinity_mul_neg z r hrnorm
  convert hpair using 1 <;> (try rfl)
  rw [hz, hr]

/-! ## Elementary even projection of the symmetric theta series -/

/-- For a nonnegative bilateral index, the symmetric theta term is the
ordinary square power `z^(n^2)`. -/
theorem symmetricThetaTerm_nat (z : ℂ) (n : ℕ) :
    ramanujanThetaTerm z z (n : ℤ) = z ^ (n ^ 2) := by
  rw [ramanujanThetaTerm_natCast]
  unfold thetaNatTerm
  rw [show z * z = z ^ 2 by ring, ← pow_mul, ← pow_add]
  congr 1
  have hsquare := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  omega

/-- The same square-power formula holds at a negative natural index because
the two theta parameters coincide. -/
theorem symmetricThetaTerm_neg (z : ℂ) (n : ℕ) :
    ramanujanThetaTerm z z (-(n : ℤ)) = z ^ (n ^ 2) := by
  rw [ramanujanThetaTerm_neg_natCast]
  unfold thetaNatTerm
  rw [show z * z = z ^ 2 by ring, ← pow_mul, ← pow_add]
  congr 1
  have hsquare := Chapter01.Entry_1_7_6.two_choose_add_eq_sq n
  omega

/-- Reindexing an even symmetric theta term through `k=2m` replaces the
fourth root `z` by `q=z^4`. -/
theorem symmetricThetaTerm_even
    (q z : ℂ) (hz4 : z ^ 4 = q) (n : ℤ) :
    ramanujanThetaTerm z z (2 * n) =
      ramanujanThetaTerm q q n := by
  cases n with
  | ofNat n =>
      change ramanujanThetaTerm z z ((2 * n : ℕ) : ℤ) =
        ramanujanThetaTerm q q (n : ℤ)
      rw [symmetricThetaTerm_nat, symmetricThetaTerm_nat,
        show (2 * n) ^ 2 = 4 * (n ^ 2) by ring,
        pow_mul z 4 (n ^ 2), hz4]
  | negSucc n =>
      change ramanujanThetaTerm z z (-((2 * (n + 1) : ℕ) : ℤ)) =
        ramanujanThetaTerm q q (-((n + 1 : ℕ) : ℤ))
      rw [symmetricThetaTerm_neg, symmetricThetaTerm_neg,
        show (2 * (n + 1)) ^ 2 = 4 * ((n + 1) ^ 2) by ring,
        pow_mul z 4 ((n + 1) ^ 2), hz4]

/-- Adding `f(z,z)` and `f(-z,-z)` projects the bilateral sum onto even
indices.  This is calculation (2.3.3) without fractional exponents. -/
theorem symmetricTheta_even_projection
    (q z : ℂ) (hq : chapterDomain q) (hz4 : z ^ 4 = q)
    (hz : ‖z‖ < 1) :
    ramanujanTheta z z + ramanujanTheta (-z) (-z) =
      2 * ramanujanTheta q q := by
  have hz2 : ‖z ^ 2‖ < 1 := Chapter01.Heine.norm_sq_lt_one z hz
  have hq2 : ‖q ^ 2‖ < 1 := norm_sq_lt_one q hq
  have hfirst : ThetaSummable z z := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [pow_two] using hz2
  have hsecond : ThetaSummable (-z) (-z) := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [show (-z) * (-z) = z ^ 2 by ring] using hz2
  have htarget : ThetaSummable q q := by
    apply thetaSummable_of_norm_mul_lt_one
    simpa [pow_two] using hq2
  let f : ℤ → ℂ := fun k =>
    ramanujanThetaTerm z z k + ramanujanThetaTerm (-z) (-z) k
  have hf : Summable f := hfirst.add hsecond
  let evenSet : Set ℤ := {k | Even k}
  have hsplit := hf.tsum_subtype_add_tsum_subtype_compl evenSet
  have heven :
      (∑' k : evenSet, f k) = 2 * ramanujanTheta q q := by
    calc
      (∑' k : evenSet, f k) = ∑' n : ℤ, f (2 * n) := by
        first | exact (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm
              | (have hsimpa_aux := (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm; simp [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] at hsimpa_aux; exact hsimpa_aux)
              | (have hsimpa_aux := (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm; simp [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] at hsimpa_aux ⊢; exact hsimpa_aux)
              | (delta evenSet; simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | (delta Chapter01.Entry_1_7_8.evenIntEquiv; simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | (delta two_mul; simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm)
              | simpa [evenSet, Chapter01.Entry_1_7_8.evenIntEquiv, two_mul] using (Chapter01.Entry_1_7_8.evenIntEquiv.tsum_eq (fun k : evenSet => f k)).symm
      _ = ∑' n : ℤ, 2 * ramanujanThetaTerm q q n := by
        apply tsum_congr
        intro n
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_even 1 z n
        simp only [mul_one] at hneg
        rw [hneg, symmetricThetaTerm_even q z hz4 n]
        ring
      _ = 2 * ∑' n : ℤ, ramanujanThetaTerm q q n := by
        rw [tsum_mul_left]
      _ = 2 * ramanujanTheta q q := by rw [ramanujanTheta]
  have hodd :
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, f k) = 0 := by
    have hterm : ∀ k : {k : ℤ // k ∈ evenSetᶜ}, f k = 0 := by
      rintro ⟨k, hk⟩
      have hnotEven : ¬Even k := by simpa [evenSet] using hk
      rcases Int.even_or_odd k with heven' | ⟨n, hn⟩
      · exact (hnotEven heven').elim
      · have hkform : k = 2 * n + 1 := by omega
        dsimp [f]
        have hneg := Chapter01.Entry_1_7_6.thetaTerm_neg_odd 1 z n
        simp only [mul_one] at hneg
        rw [hkform, hneg]
        ring
    calc
      (∑' k : {k : ℤ // k ∈ evenSetᶜ}, f k) =
          ∑' _k : {k : ℤ // k ∈ evenSetᶜ}, (0 : ℂ) :=
        tsum_congr hterm
      _ = 0 := tsum_zero
  rw [heven, hodd, add_zero] at hsplit
  rw [ramanujanTheta, ramanujanTheta]
  calc
    (∑' n : ℤ, ramanujanThetaTerm z z n) +
          ∑' n : ℤ, ramanujanThetaTerm (-z) (-z) n =
        ∑' n : ℤ, f n := (hfirst.tsum_add hsecond).symm
    _ = 2 * ramanujanTheta q q := hsplit.symm

/-! ## Product evaluation of the even projection -/

/-- Jacobi's product gives the two squares that occur after q-binomial even
projection.  The first theta value produces the negative-parameter square;
the simultaneously negated value produces the positive-parameter square. -/
theorem symmetricTheta_product_pair
    (r z : ℂ) (hz : z ^ 2 = r) (hz0 : z ≠ 0) (hrnorm : ‖r‖ < 1) :
    ramanujanTheta z z =
        qPochhammerInfinity (-z) r ^ 2 *
          qPochhammerInfinity r r ∧
      ramanujanTheta (-z) (-z) =
        qPochhammerInfinity z r ^ 2 *
          qPochhammerInfinity r r := by
  have hab : ‖z * z‖ < 1 := by
    simpa [show z * z = z ^ 2 by ring, hz] using hrnorm
  have hplus := ramanujanTheta_eq_thetaProduct z z hz0 hz0 hab
  have hminus := ramanujanTheta_eq_thetaProduct (-z) (-z)
    (neg_ne_zero.mpr hz0) (neg_ne_zero.mpr hz0) (by simpa using hab)
  constructor
  · rw [hplus]
    simp only [ramanujanThetaProduct]
    rw [show z * z = r by rw [← pow_two, hz]]
    ring
  · rw [hminus]
    simp only [ramanujanThetaProduct, neg_neg]
    rw [show (-z) * (-z) = r by rw [show (-z) * (-z) = z ^ 2 by ring, hz]]
    ring

/-- Combining the theta parity projection with the two Jacobi products
evaluates the symmetric square sum. -/
theorem product_square_sum_eq_phi
    (q r z : ℂ) (hq : chapterDomain q) (hr : r ^ 2 = q)
    (hz : z ^ 2 = r) (hq0 : q ≠ 0) :
    qPochhammerInfinity r r *
        (qPochhammerInfinity z r ^ 2 +
          qPochhammerInfinity (-z) r ^ 2) =
      2 * Chapter01.Entry_1_4_9.phiNeg (-q) := by
  have hr0 : r ≠ 0 := by
    intro hzero
    apply hq0
    simpa [hzero] using hr.symm
  have hz0 : z ≠ 0 := by
    intro hzero
    apply hr0
    simpa [hzero] using hz.symm
  have hrnorm := root_norm_lt_one q r hq hr
  have hznorm := root_norm_lt_one r z hrnorm hz
  have hz4 : z ^ 4 = q := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz, hr]
  have hprojection := symmetricTheta_even_projection q z hq hz4 hznorm
  have hproducts := symmetricTheta_product_pair r z hz hz0 hrnorm
  calc
    qPochhammerInfinity r r *
          (qPochhammerInfinity z r ^ 2 +
            qPochhammerInfinity (-z) r ^ 2) =
        ramanujanTheta z z + ramanujanTheta (-z) (-z) := by
      rw [hproducts.1, hproducts.2]
      ring
    _ = 2 * ramanujanTheta q q := hprojection
    _ = 2 * Chapter01.Entry_1_4_9.phiNeg (-q) := by
      simp [Chapter01.Entry_1_4_9.phiNeg]

/-! ## Assembly with the boundary Sears transformation -/

/-- The Abel-extended Sears--Thomae theorem gives the exact source bridge,
with no remaining artificial condition on the upper parameter `-1`. -/
theorem searsBridge
    (q r z : ℂ) (hq : chapterDomain q) (hr : r ^ 2 = q)
    (hz : z ^ 2 = r) (hq0 : q ≠ 0) :
    qPochhammerInfinity (-r) q * leftSeries q =
      qPochhammerInfinity r q * evenBinomialSeries r z := by
  have hrnorm := root_norm_lt_one q r hq hr
  have hr0 : r ≠ 0 := by
    intro hzero
    apply hq0
    simpa [hzero] using hr.symm
  have hD := root_admissible q r hq hrnorm
  have hE : DenominatorAdmissible (-r) q := by
    intro n
    exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-r) q (by simpa using hrnorm) hq n
  have hcross := limitingSearsThomae_crossMultiplied_upper_neg_one
    (-1) r (-r) q hq hq0 (by norm_num) hr0 (neg_ne_zero.mpr hr0)
      (by simpa using hrnorm) hD hE
  rw [limitingLeft_eq_leftSeries q r hr hq,
    limitingRight_eq_evenBinomialSeries q r z hr hz hq] at hcross
  simpa using hcross

/-- The even q-binomial product identity and the Sears bridge eliminate the
transformed series, leaving only the symmetric product-square sum. -/
theorem twice_rootProduct_mul_leftSeries
    (q r z : ℂ) (hq : chapterDomain q) (hr : r ^ 2 = q)
    (hz : z ^ 2 = r) (hq0 : q ≠ 0) :
    2 * qPochhammerInfinity (-r) q * leftSeries q =
      qPochhammerInfinity z r ^ 2 +
        qPochhammerInfinity (-z) r ^ 2 := by
  have hrnorm := root_norm_lt_one q r hq hr
  have hznorm := root_norm_lt_one r z hrnorm hz
  have hproducts := evenBinomial_product_cross r z hrnorm hznorm
  have hpair := infinite_half_base_pair q r z hr hz hrnorm
  have hsears := searsBridge q r z hq hr hz hq0
  calc
    2 * qPochhammerInfinity (-r) q * leftSeries q =
        2 * (qPochhammerInfinity (-r) q * leftSeries q) := by ring
    _ = 2 * (qPochhammerInfinity r q * evenBinomialSeries r z) := by
      rw [hsears]
    _ = 2 * qPochhammerInfinity z r *
          qPochhammerInfinity (-z) r * evenBinomialSeries r z := by
      rw [← hpair]
      ring
    _ = qPochhammerInfinity z r ^ 2 +
          qPochhammerInfinity (-z) r ^ 2 := hproducts

/-- The root products that appear in the source proof multiply to the
already formalized denominator `phi(-q)`.  The proof uses only even--odd and
sign pairing of Euler products, so the chosen square root disappears. -/
theorem rootProduct_eq_phiNeg
    (q r : ℂ) (hq : chapterDomain q) (hr : r ^ 2 = q) :
    qPochhammerInfinity (-r) q * qPochhammerInfinity r r =
      Chapter01.Entry_1_4_9.phiNeg q := by
  have hrnorm := root_norm_lt_one q r hq hr
  have hsplit := qPochhammerInfinity_even_odd r r hrnorm
  have hsplit' :
      qPochhammerInfinity r r =
        qPochhammerInfinity r q * qPochhammerInfinity q q := by
    simpa [show r * r = r ^ 2 by ring, hr] using hsplit
  have hpair := qPochhammerInfinity_mul_neg r q hq
  have hpair' :
      qPochhammerInfinity r q * qPochhammerInfinity (-r) q =
        qPochhammerInfinity q (q ^ 2) := by
    convert hpair using 1 <;> (try rfl)
    rw [hr]
  have hneg0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
  apply mul_right_cancel₀ hneg0
  calc
    (qPochhammerInfinity (-r) q * qPochhammerInfinity r r) *
          qPochhammerInfinity (-q) q =
        qPochhammerInfinity q q *
          (qPochhammerInfinity q (q ^ 2) *
            qPochhammerInfinity (-q) q) := by
      rw [hsplit']
      rw [show qPochhammerInfinity (-r) q *
          (qPochhammerInfinity r q * qPochhammerInfinity q q) *
            qPochhammerInfinity (-q) q =
        qPochhammerInfinity q q *
          ((qPochhammerInfinity r q * qPochhammerInfinity (-r) q) *
            qPochhammerInfinity (-q) q) by ring,
        hpair']
    _ = qPochhammerInfinity q q := by
      rw [Chapter01.Entry_1_7_14.oddProduct_mul_negProduct q hq, mul_one]
    _ = Chapter01.Entry_1_4_9.phiNeg q *
          qPochhammerInfinity (-q) q :=
      (Chapter01.Entry_1_4_9.phiNeg_mul_neg_product q hq).symm

/-- Denominator-cleared Entry 2.3.2 away from the harmless zero endpoint. -/
theorem crossMultipliedIdentity_of_ne_zero
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Chapter01.Entry_1_4_9.phiNeg q * leftSeries q =
      Chapter01.Entry_1_4_9.phiNeg (-q) := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hr' : r ^ 2 = q := by simpa using hr
  rcases IsAlgClosed.exists_pow_nat_eq r (by norm_num : 0 < 2) with ⟨z, hz⟩
  have hz' : z ^ 2 = r := by simpa using hz
  have htwice := twice_rootProduct_mul_leftSeries q r z hq hr' hz' hq0
  have hsquare := product_square_sum_eq_phi q r z hq hr' hz' hq0
  have hroot := rootProduct_eq_phiNeg q r hq hr'
  apply mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0)
  calc
    2 * (Chapter01.Entry_1_4_9.phiNeg q * leftSeries q) =
        qPochhammerInfinity r r *
          (2 * qPochhammerInfinity (-r) q * leftSeries q) := by
      rw [← hroot]
      ring
    _ = qPochhammerInfinity r r *
          (qPochhammerInfinity z r ^ 2 +
            qPochhammerInfinity (-z) r ^ 2) := by rw [htwice]
    _ = 2 * Chapter01.Entry_1_4_9.phiNeg (-q) := hsquare

/-! ## Endpoint, convergence, and source theorem -/

/-- At the zero base every positive-index source term vanishes because its
triangular exponent is positive. -/
@[simp] theorem leftTerm_zero_succ (n : ℕ) : leftTerm 0 (n + 1) = 0 := by
  unfold leftTerm
  have htri : RNotesQseries.triangular (n + 1) ≠ 0 := by
    rw [RNotesQseries.triangular_succ]
    omega
  rw [zero_pow htri]
  ring

@[simp] theorem leftSeries_zero : leftSeries 0 = 1 := by
  rw [leftSeries, tsum_eq_single 0]
  · simp [leftTerm]
  · intro n hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact leftTerm_zero_succ n

/-- The printed series is absolutely summable on the full chapter disk.  For
nonzero `q` this is inherited termwise from the quadratically decaying Sears
series; the zero endpoint is the one-term series above. -/
theorem leftTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (leftTerm q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := {0})
    intro n hn
    have hn0 : n ≠ 0 := by simpa using hn
    obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
    exact leftTerm_zero_succ n
  · rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
    have hr' : r ^ 2 = q := by simpa using hr
    have hrnorm := root_norm_lt_one q r hq hr'
    have hD := root_admissible q r hq hrnorm
    have hE : DenominatorAdmissible (-r) q := by
      intro n
      exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
        (-r) q (by simpa using hrnorm) hq n
    have hs := limitingLeft_summable (-1) (-1) r (-r) q hq hD hE
    exact hs.congr fun n => limitingLeftTerm_eq_leftTerm q r hr' hq n

/-- Entry 2.3.2 in denominator-cleared form, including `q=0`. -/
theorem crossMultipliedIdentity (q : ℂ) (hq : chapterDomain q) :
    Chapter01.Entry_1_4_9.phiNeg q * leftSeries q =
      Chapter01.Entry_1_4_9.phiNeg (-q) := by
  by_cases hq0 : q = 0
  · subst q
    simp [Chapter01.Entry_1_4_9.phiNeg,
      ramanujanTheta_right_zero]
  · exact crossMultipliedIdentity_of_ne_zero q hq hq0

/-- Source-fidelity certificate for the nonzero case.  It records the three
actual stages of the printed argument after replacing fractional powers by
algebraic roots: boundary Sears specialization, q-binomial even projection,
and the bilateral theta even projection. -/
theorem relationToSource (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ∃ r z : ℂ, r ^ 2 = q ∧ z ^ 2 = r ∧
      qPochhammerInfinity (-r) q * leftSeries q =
        qPochhammerInfinity r q * evenBinomialSeries r z ∧
      qBinomialSeries (-1) r z + qBinomialSeries (-1) r (-z) =
        2 * evenBinomialSeries r z ∧
      ramanujanTheta z z + ramanujanTheta (-z) (-z) =
        2 * ramanujanTheta q q := by
  rcases IsAlgClosed.exists_pow_nat_eq q (by norm_num : 0 < 2) with ⟨r, hr⟩
  have hr' : r ^ 2 = q := by simpa using hr
  rcases IsAlgClosed.exists_pow_nat_eq r (by norm_num : 0 < 2) with ⟨z, hz⟩
  have hz' : z ^ 2 = r := by simpa using hz
  have hrnorm := root_norm_lt_one q r hq hr'
  have hznorm := root_norm_lt_one r z hrnorm hz'
  have hz4 : z ^ 4 = q := by
    rw [show z ^ 4 = (z ^ 2) ^ 2 by ring, hz', hr']
  exact ⟨r, z, hr', hz', searsBridge q r z hq hr' hz' hq0,
    qBinomial_even_projection r z hrnorm hznorm,
    symmetricTheta_even_projection q z hq hz4 hznorm⟩

/-- Entry 2.3.2 exactly as printed. -/
theorem identity (q : ℂ) (hq : chapterDomain q) : statement q := by
  have hphi := (sourceDenominators q hq).2.2
  rw [statement]
  exact (eq_div_iff hphi).2 (by
    simpa [mul_comm] using crossMultipliedIdentity q hq)

end RNotes.PartII.Chapter02.Entry_2_3_2


