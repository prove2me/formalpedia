-- Prove2me | Definitions.hex_da.hex_71.Def_RNotes_PartII_Chapter03_Entry_3_3_4
-- name    : RNotes_PartII_Chapter03_Entry_3_3_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:15:03.481552+00:00
-- url     : https://prove2.me/theorems/da710d5d-7ca6-5bb1-9bce-51d9e190965b
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_3_4
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_3_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 30 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_3_4 of the rnote repository at 10f18208.

import Definitions.hex_49.hex_09.Def_RNotes_PartII_Chapter03_Entry_3_3_2

set_option autoImplicit true
set_option relaxedAutoImplicit true

open RNotes
open RNotes.PartII.Chapter03.RamanujanOnePsiOne

set_option maxHeartbeats 2000000

/-!
# Part II, Entry 3.3.4

Ramanujan gives two forms of a cubic Lambert-series identity.  The first
display is obtained from his `1ψ1` summation at
`(A,B,Q,z)=(q,q^4,q^3,q)`.  The finite q-Pochhammer quotients telescope to
the denominators `1-q^(3n+1)` and `1-q^(3n+2)`, while a residue-class
factorization of `(q;q)_∞` supplies the product side.

For the second display the source explicitly expands a Lambert denominator
as a geometric series and partitions the lattice `ℕ × ℕ` into `m ≤ n` and
`m > n`.  We formalize that elementary argument as `lambert_dissection` for
general positive integers `j,k`.  Absolute summability justifies both the
triangle split and the interchange of its two coordinates; each resulting
row is then an ordinary geometric series.  This retains the nonstandard,
elementary proof mechanism rather than replacing it with a later identity.
-/

namespace RNotes.PartII.Chapter03.Entry_3_3_4

/-! ## The product side of the `1ψ1` specialization -/

/-- Splitting the Euler factors by their residue modulo three gives
`(q;q)_∞=(q;q³)_∞(q²;q³)_∞(q³;q³)_∞`.  The proof reindexes the convergent
product by `Nat.divModEquiv 3`; no formal-product rearrangement is used. -/
private theorem residueHasProd_zero (q : ℂ) (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => qPochhammerFactor q q (n * 3))
      (qPochhammerInfinity q (q ^ 3)) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  refine (qPochhammer_converges q (q ^ 3) hq3).congr_fun ?_
  intro n
  simp only [qPochhammerFactor]
  congr 2
  rw [Nat.mul_comm]
  exact pow_mul q 3 n

private theorem residueHasProd_one (q : ℂ) (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => qPochhammerFactor q q (n * 3 + 1))
      (qPochhammerInfinity (q ^ 2) (q ^ 3)) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  refine (qPochhammer_converges (q ^ 2) (q ^ 3) hq3).congr_fun ?_
  intro n
  simp [qPochhammerFactor, pow_add, pow_mul]
  ring

private theorem residueHasProd_two (q : ℂ) (hq : ‖q‖ < 1) :
    HasProd (fun n : ℕ => qPochhammerFactor q q (n * 3 + 2))
      (qPochhammerInfinity (q ^ 3) (q ^ 3)) := by
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  refine (qPochhammer_converges (q ^ 3) (q ^ 3) hq3).congr_fun ?_
  intro n
  simp [qPochhammerFactor, pow_add, pow_mul]
  ring

theorem qPochhammerInfinity_mod_three (q : ℂ) (hq : ‖q‖ < 1) :
    qPochhammerInfinity q q =
      qPochhammerInfinity q (q ^ 3) *
        qPochhammerInfinity (q ^ 2) (q ^ 3) *
        qPochhammerInfinity (q ^ 3) (q ^ 3) := by
  let e := Nat.divModEquiv 3
  have hsource := qPochhammer_converges q q hq
  have hpairRaw : HasProd ((qPochhammerFactor q q) ∘ e.symm)
      (qPochhammerInfinity q q) := e.symm.hasProd_iff.mpr hsource
  have hpair : HasProd
      (fun p : ℕ × Fin 3 => qPochhammerFactor q q (p.1 * 3 + p.2))
      (qPochhammerInfinity q q) := by
    simpa [e, Function.comp_def, Nat.divModEquiv] using hpairRaw
  have hblocks : HasProd
      (fun n : ℕ => ∏' r : Fin 3, qPochhammerFactor q q (n * 3 + r))
      (qPochhammerInfinity q q) :=
    hpair.prod_fiberwise fun n => by
      simpa [tprod_fintype] using
        (hasProd_fintype (fun r : Fin 3 => qPochhammerFactor q q (n * 3 + r)))
  have hblocks' : HasProd
      (fun n : ℕ => qPochhammerFactor q q (n * 3) *
        qPochhammerFactor q q (n * 3 + 1) *
        qPochhammerFactor q q (n * 3 + 2))
      (qPochhammerInfinity q q) := by
    apply hblocks.congr_fun
    intro n
    rw [tprod_fintype]
    simp [Fin.prod_univ_succ]
    ring
  have htarget := ((residueHasProd_zero q hq).mul
    (residueHasProd_one q hq)).mul (residueHasProd_two q hq)
  exact hblocks'.unique htarget

/-- The chapter disk and `q ≠ 0` imply the annulus hypotheses of `1ψ1` at
`(A,B,Q,z)=(q,q⁴,q³,q)`.  The annulus ratio reduces exactly to `q²`. -/
theorem specializedDomain (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    Domain q (q ^ 4) (q ^ 3) q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  refine ⟨hq3, hq, ?_, hq0, pow_ne_zero 4 hq0, pow_ne_zero 3 hq0, hq0⟩
  rw [show q ^ 4 / (q * q) = q ^ 2 by field_simp [hq0]]
  exact hq2

/-- Both finite denominator families in the specialization have parameters
`q⁴` and `q²` with base `q³`, hence every factor is nonzero on the disk. -/
theorem specializedDenominators (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    DenominatorAdmissible q (q ^ 4) (q ^ 3) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  constructor
  · exact fun n => finiteQPoch_ne_zero_of_norm_lt_one (q ^ 4) (q ^ 3) hq4 hq3 n
  · have hparam : q ^ 3 / q = q ^ 2 := by field_simp [hq0]
    rw [hparam]
    exact fun n => finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 3) hq2 hq3 n

/-- Adjacent finite products telescope the nonnegative `1ψ1` coefficient to
`(1-q) qⁿ/(1-q^(3n+1))`.  The zero index is handled separately because the
reusable adjacent-product lemma is stated at a positive length. -/
theorem positiveTerm_specialization (q : ℂ) (hq : ‖q‖ < 1) (n : ℕ) :
    positiveTerm q (q ^ 4) (q ^ 3) q n =
      (1 - q) * (q ^ n / (1 - q ^ (3 * n + 1))) := by
  cases n with
  | zero =>
      have h1q : 1 - q ≠ 0 := by
        apply sub_ne_zero.mpr
        intro heq
        rw [← heq, norm_one] at hq
        exact lt_irrefl 1 hq
      simp [positiveTerm, Upstream.finiteQPoch, h1q]
  | succ j =>
      have hq3 : ‖q ^ 3‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hq4 : ‖q ^ 4‖ < 1 := by
        rw [norm_pow]
        exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
      have hfinite : ∀ r : ℕ,
          Upstream.finiteQPoch (q * q ^ 3) (q ^ 3) r ≠ 0 := by
        intro r
        rw [show q * q ^ 3 = q ^ 4 by ring]
        exact finiteQPoch_ne_zero_of_norm_lt_one (q ^ 4) (q ^ 3) hq4 hq3 r
      have htel := RNotes.PartII.Chapter03.Entry_3_3_2.finiteQPoch_adjacent_ratio
        q (q ^ 3) j hfinite
      unfold positiveTerm
      rw [show q ^ 4 = q * q ^ 3 by ring, htel]
      have hpow : q * (q ^ 3) ^ (j + 1) = q ^ (3 * (j + 1) + 1) := by
        rw [← pow_mul, ← pow_succ']
      rw [hpow]
      ring

/-- The negative `1ψ1` coefficient telescopes with adjacent parameters
`q⁻¹` and `q²`; clearing the single inverse of `q` yields the minus sign and
the source denominator `1-q^(3m+2)`. -/
theorem negativeTerm_specialization (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) (m : ℕ) :
    negativeTerm q (q ^ 4) (q ^ 3) q m =
      -(1 - q) * (q ^ (2 * m + 1) / (1 - q ^ (3 * m + 2))) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hfinite : ∀ r : ℕ,
      Upstream.finiteQPoch (q⁻¹ * q ^ 3) (q ^ 3) r ≠ 0 := by
    intro r
    have hparam : q⁻¹ * q ^ 3 = q ^ 2 := by field_simp [hq0]
    rw [hparam]
    exact finiteQPoch_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 3) hq2 hq3 r
  have htel := RNotes.PartII.Chapter03.Entry_3_3_2.finiteQPoch_adjacent_ratio
    q⁻¹ (q ^ 3) m hfinite
  have hQB : q ^ 3 / q ^ 4 = q⁻¹ := by field_simp [hq0]
  have hQA : q ^ 3 / q = q ^ 2 := by field_simp [hq0]
  have hratio : q ^ 4 / (q * q) = q ^ 2 := by field_simp [hq0]
  have hshift : q⁻¹ * q ^ 3 = q ^ 2 := by field_simp [hq0]
  have htel' :
      Upstream.finiteQPoch q⁻¹ (q ^ 3) (m + 1) /
          Upstream.finiteQPoch (q ^ 2) (q ^ 3) (m + 1) =
        (1 - q⁻¹) / (1 - q⁻¹ * (q ^ 3) ^ (m + 1)) := by
    rw [← hshift]
    exact htel
  unfold negativeTerm
  rw [hQB, hQA, hratio, htel']
  have hdenPow : q⁻¹ * (q ^ 3) ^ (m + 1) = q ^ (3 * m + 2) := by
    field_simp [hq0]
    rw [← pow_mul, ← pow_succ']
    congr 1
  have hnum : 1 - q⁻¹ = -(1 - q) / q := by
    field_simp [hq0]
    ring
  have hsq : (q ^ 2) ^ (m + 1) = q * q ^ (2 * m + 1) := by
    rw [← pow_mul, ← pow_succ']
    congr 1
  rw [hdenPow, hnum, hsq]
  field_simp [hq0]

/-- The specialized four-over-four `1ψ1` product reduces to `(1-q)` times
the cubic Euler quotient.  The one-step shift and the mod-three factorization
above account for every cancellation explicitly. -/
theorem productValue_specialization (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    productValue q (q ^ 4) (q ^ 3) q =
      (1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 3) ^ 3 /
        qPochhammerInfinity q q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq3 : ‖q ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hPq : qPochhammerInfinity q (q ^ 3) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 3) hq hq3
  have hPq2 : qPochhammerInfinity (q ^ 2) (q ^ 3) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 3) hq2 hq3
  have hPq3 : qPochhammerInfinity (q ^ 3) (q ^ 3) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 3) (q ^ 3) hq3 hq3
  have hPq4 : qPochhammerInfinity (q ^ 4) (q ^ 3) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 4) (q ^ 3) hq4 hq3
  have hBA : q ^ 4 / q = q ^ 3 := by field_simp [hq0]
  have hAz : q * q = q ^ 2 := by ring
  have hQAz : q ^ 3 / q ^ 2 = q := by field_simp [hq0]
  have hQA : q ^ 3 / q = q ^ 2 := by field_simp [hq0]
  have hBAz : q ^ 4 / q ^ 2 = q ^ 2 := by field_simp [hq0]
  have hraw : productValue q (q ^ 4) (q ^ 3) q =
      qPochhammerInfinity (q ^ 3) (q ^ 3) ^ 2 /
        (qPochhammerInfinity (q ^ 4) (q ^ 3) *
          qPochhammerInfinity (q ^ 2) (q ^ 3)) := by
    unfold productValue
    rw [hBA, hAz, hQAz, hQA, hBAz]
    field_simp [hPq, hPq2, hPq3, hPq4]
  have hstep := qPochhammerInfinity_one_step q (q ^ 3) hq3
  have hmod3 := qPochhammerInfinity_mod_three q hq
  have h1q : 1 - q ≠ 0 := by
    apply sub_ne_zero.mpr
    intro heq
    rw [← heq, norm_one] at hq
    exact lt_irrefl 1 hq
  rw [hraw, hmod3, hstep]
  field_simp [hPq, hPq2, hPq3, hPq4, h1q]

/-! ## The two printed displays -/

/-- The first Lambert summand in equation (3.3.7). -/
noncomputable def firstLambertTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ n / (1 - q ^ (3 * n + 1))

/-- The second Lambert summand in equation (3.3.7), before subtraction. -/
noncomputable def secondLambertTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (2 * n + 1) / (1 - q ^ (3 * n + 2))

/-- The first unilateral Lambert series in equation (3.3.7). -/
noncomputable def firstLambertSeries (q : ℂ) : ℂ := ∑' n, firstLambertTerm q n

/-- The second unilateral Lambert series in equation (3.3.7). -/
noncomputable def secondLambertSeries (q : ℂ) : ℂ := ∑' n, secondLambertTerm q n

/-- The first quadratic-exponent summand in equation (3.3.8). -/
noncomputable def firstQuadraticTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (3 * n ^ 2 + 2 * n) * (1 + q ^ (3 * n + 1)) / (1 - q ^ (3 * n + 1))

/-- The second quadratic-exponent summand in equation (3.3.8). -/
noncomputable def secondQuadraticTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (3 * n ^ 2 + 4 * n + 1) * (1 + q ^ (3 * n + 2)) / (1 - q ^ (3 * n + 2))

/-- The first quadratic-exponent series in equation (3.3.8). -/
noncomputable def firstQuadraticSeries (q : ℂ) : ℂ := ∑' n, firstQuadraticTerm q n

/-- The second quadratic-exponent series in equation (3.3.8). -/
noncomputable def secondQuadraticSeries (q : ℂ) : ℂ := ∑' n, secondQuadraticTerm q n

/-- The cubic Euler quotient on the left of equations (3.3.7)--(3.3.8). -/
noncomputable def sourceProduct (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 3) (q ^ 3) ^ 3 / qPochhammerInfinity q q

/-- Summing the two coefficient telescopes identifies the two unilateral
halves of `1ψ1` with the Lambert series in the book. -/
theorem bilateralSeries_specialization (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    positiveSeries q (q ^ 4) (q ^ 3) q = (1 - q) * firstLambertSeries q ∧
      negativeSeries q (q ^ 4) (q ^ 3) q = -(1 - q) * secondLambertSeries q := by
  constructor
  · unfold positiveSeries firstLambertSeries
    rw [← tsum_mul_left]
    exact tsum_congr fun n => positiveTerm_specialization q hq n
  · unfold negativeSeries secondLambertSeries
    rw [← tsum_mul_left]
    exact tsum_congr fun n => negativeTerm_specialization q hq hq0 n

/-- The three exact bridges from Ramanujan's `1ψ1` notation to equation
(3.3.7).  The auxiliary hypothesis `q ≠ 0` belongs only to the ordinary
quotients in `1ψ1`; the final source identity separately includes `q=0`. -/
theorem specializationBridges (q : ℂ) (hq : ‖q‖ < 1) (hq0 : q ≠ 0) :
    positiveSeries q (q ^ 4) (q ^ 3) q = (1 - q) * firstLambertSeries q ∧
      negativeSeries q (q ^ 4) (q ^ 3) q = -(1 - q) * secondLambertSeries q ∧
      productValue q (q ^ 4) (q ^ 3) q = (1 - q) * sourceProduct q := by
  exact ⟨(bilateralSeries_specialization q hq hq0).1,
    (bilateralSeries_specialization q hq hq0).2,
    by simpa [sourceProduct, div_eq_mul_inv, mul_assoc] using
      productValue_specialization q hq hq0⟩

/-- Equation (3.3.7).  For `q ≠ 0` this is the specialized `1ψ1` theorem
after cancellation of `1-q`; the removable endpoint `q=0` is direct. -/
theorem product_eq_lambertSeries (q : ℂ) (hq : ‖q‖ < 1) :
    sourceProduct q = firstLambertSeries q - secondLambertSeries q := by
  by_cases hq0 : q = 0
  · subst q
    have hfirst : firstLambertSeries 0 = 1 := by
      have hgeom := tsum_geometric_of_norm_lt_one
        (ξ := (0 : ℂ)) (by norm_num)
      simpa [firstLambertSeries, firstLambertTerm] using hgeom
    have hsecond : secondLambertSeries 0 = 0 := by
      simp [secondLambertSeries, secondLambertTerm]
    rw [hfirst, hsecond]
    simp [sourceProduct, qPochhammerInfinity, qPochhammerFactor]
  · have hpsi := onePsiOne (specializedDomain q hq hq0)
        (specializedDenominators q hq hq0)
    rw [(bilateralSeries_specialization q hq hq0).1,
      (bilateralSeries_specialization q hq hq0).2,
      productValue_specialization q hq hq0] at hpsi
    have h1q : 1 - q ≠ 0 := by
      apply sub_ne_zero.mpr
      intro heq
      rw [← heq, norm_one] at hq
      exact lt_irrefl 1 hq
    unfold sourceProduct
    apply (mul_left_cancel₀ h1q)
    linear_combination hpsi.symm

/-! ## Ramanujan's elementary double-series dissection -/

/-- The geometric double-series kernel
`q^(k*n+k*m+j*n*m)` used in the source proof. -/
noncomputable def lambertKernel (q : ℂ) (j k : ℕ) (p : ℕ × ℕ) : ℂ :=
  q ^ (k * p.1 + k * p.2 + j * p.1 * p.2)

/-- The kernel is absolutely summable.  Dropping the mixed exponent gives
the product majorant `|q^k|^n |q^k|^m`. -/
theorem lambertKernel_summable (q : ℂ) (j k : ℕ) (hq : ‖q‖ < 1) (hk : 0 < k) :
    Summable (lambertKernel q j k) := by
  have hqk : ‖q ^ k‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (Nat.ne_of_gt hk)
  have hgeom : Summable (fun n : ℕ => ‖q ^ k‖ ^ n) :=
    summable_geometric_of_lt_one (norm_nonneg (q ^ k)) hqk
  have hmajor : Summable (fun p : ℕ × ℕ =>
      ‖q ^ k‖ ^ p.1 * ‖q ^ k‖ ^ p.2) :=
    hgeom.mul_of_nonneg hgeom
      (fun _ => pow_nonneg (norm_nonneg _) _)
      (fun _ => pow_nonneg (norm_nonneg _) _)
  apply hmajor.of_norm_bounded
  rintro ⟨n, m⟩
  change ‖q ^ (k * n + k * m + j * n * m)‖ ≤
    ‖q ^ k‖ ^ n * ‖q ^ k‖ ^ m
  rw [norm_pow, show k * n + k * m + j * n * m =
    k * n + (k * m + j * n * m) by omega, pow_add, pow_add]
  have hcross : ‖q‖ ^ (j * n * m) ≤ 1 :=
    pow_le_one₀ (norm_nonneg q) hq.le
  have hkn : ‖q‖ ^ (k * n) = ‖q ^ k‖ ^ n := by
    rw [norm_pow, pow_mul]
  have hkm : ‖q‖ ^ (k * m) = ‖q ^ k‖ ^ m := by
    rw [norm_pow, pow_mul]
  calc
    ‖q‖ ^ (k * n) * (‖q‖ ^ (k * m) * ‖q‖ ^ (j * n * m)) ≤
        ‖q‖ ^ (k * n) * (‖q‖ ^ (k * m) * 1) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hcross (pow_nonneg (norm_nonneg q) _))
        (pow_nonneg (norm_nonneg q) _)
    _ = ‖q ^ k‖ ^ n * ‖q ^ k‖ ^ m := by rw [mul_one, hkn, hkm]

/-- Expanding `1/(1-q^(jn+k))` as a geometric series recovers one row of
the common double-series kernel. -/
theorem lambertKernel_row (q : ℂ) (j k n : ℕ) (hq : ‖q‖ < 1) (hk : 0 < k) :
    (∑' m : ℕ, lambertKernel q j k (n, m)) =
      q ^ (k * n) / (1 - q ^ (j * n + k)) := by
  have hratio : ‖q ^ (j * n + k)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [show (∑' m : ℕ, lambertKernel q j k (n, m)) =
      ∑' m : ℕ, q ^ (k * n) * (q ^ (j * n + k)) ^ m by
    apply tsum_congr
    intro m
    unfold lambertKernel
    change q ^ (k * n + k * m + j * n * m) = _
    rw [← pow_mul, ← pow_add]
    congr 1
    ring]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hratio]
  rfl

/-- On the triangle `m ≤ n`, write `n=m+d`; summing over the difference
`d` gives the first quadratic-exponent row. -/
theorem lambertKernel_lower_row (q : ℂ) (j k m : ℕ) (hq : ‖q‖ < 1) (hk : 0 < k) :
    (∑' d : ℕ, lambertKernel q j k (d + m, m)) =
      q ^ (j * m ^ 2 + 2 * k * m) / (1 - q ^ (j * m + k)) := by
  have hratio : ‖q ^ (j * m + k)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [show (∑' d : ℕ, lambertKernel q j k (d + m, m)) =
      ∑' d : ℕ, q ^ (j * m ^ 2 + 2 * k * m) *
        (q ^ (j * m + k)) ^ d by
    apply tsum_congr
    intro d
    unfold lambertKernel
    change q ^ (k * (d + m) + k * m + j * (d + m) * m) = _
    rw [← pow_mul, ← pow_add]
    congr 1
    ring]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hratio]
  rfl

/-- On the strict triangle `m>n`, write `m=n+d+1`; the extra unit produces
the second numerator term in Ramanujan's formula. -/
theorem lambertKernel_upper_row (q : ℂ) (j k n : ℕ) (hq : ‖q‖ < 1) (hk : 0 < k) :
    (∑' d : ℕ, lambertKernel q j k (n, n + d + 1)) =
      q ^ (j * n ^ 2 + (j + 2 * k) * n + k) /
        (1 - q ^ (j * n + k)) := by
  have hratio : ‖q ^ (j * n + k)‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
  rw [show (∑' d : ℕ, lambertKernel q j k (n, n + d + 1)) =
      ∑' d : ℕ, q ^ (j * n ^ 2 + (j + 2 * k) * n + k) *
        (q ^ (j * n + k)) ^ d by
    apply tsum_congr
    intro d
    unfold lambertKernel
    change q ^ (k * n + k * (n + d + 1) + j * n * (n + d + 1)) = _
    rw [← pow_mul, ← pow_add]
    congr 1
    ring]
  rw [tsum_mul_left, tsum_geometric_of_norm_lt_one hratio]
  rfl

/-- Ramanujan's general elementary Lambert dissection.  It expands the
denominator, splits `ℕ × ℕ` into its two triangles, interchanges absolutely
summable coordinates, and recombines the two geometric rows. -/
theorem lambert_dissection (q : ℂ) (j k : ℕ) (hq : ‖q‖ < 1) (hk : 0 < k) :
    (∑' n : ℕ, q ^ (k * n) / (1 - q ^ (j * n + k))) =
      ∑' n : ℕ,
        q ^ (j * n ^ 2 + 2 * k * n) * (1 + q ^ (j * n + k)) /
          (1 - q ^ (j * n + k)) := by
  have hF := lambertKernel_summable q j k hq hk
  have hlower : Summable (fun p : ℕ × ℕ =>
      lambertKernel q j k (p.1 + p.2, p.2)) :=
    hF.comp_injective (by
      rintro ⟨d, m⟩ ⟨d', m'⟩ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega)
  have hupper : Summable (fun p : ℕ × ℕ =>
      lambertKernel q j k (p.2, p.2 + p.1 + 1)) :=
    hF.comp_injective (by
      rintro ⟨d, n⟩ ⟨d', n'⟩ h
      simp only [Prod.mk.injEq] at h
      ext <;> omega)
  have hsplit := tsum_split_by_difference (lambertKernel q j k) hF
  have hlowerComm :
      (∑' d : ℕ, ∑' m : ℕ, lambertKernel q j k (d + m, m)) =
        ∑' m : ℕ, ∑' d : ℕ, lambertKernel q j k (d + m, m) := by
    exact hlower.tsum_comm.symm
  have hupperComm :
      (∑' d : ℕ, ∑' n : ℕ, lambertKernel q j k (n, n + d + 1)) =
        ∑' n : ℕ, ∑' d : ℕ, lambertKernel q j k (n, n + d + 1) := by
    exact hupper.tsum_comm.symm
  calc
    (∑' n : ℕ, q ^ (k * n) / (1 - q ^ (j * n + k))) =
        ∑' n : ℕ, ∑' m : ℕ, lambertKernel q j k (n, m) := by
      exact tsum_congr fun n => (lambertKernel_row q j k n hq hk).symm
    _ = ∑' p : ℕ × ℕ, lambertKernel q j k p := hF.tsum_prod.symm
    _ = (∑' d : ℕ, ∑' m : ℕ, lambertKernel q j k (d + m, m)) +
        (∑' d : ℕ, ∑' n : ℕ, lambertKernel q j k (n, n + d + 1)) := hsplit
    _ = (∑' m : ℕ, q ^ (j * m ^ 2 + 2 * k * m) /
          (1 - q ^ (j * m + k))) +
        (∑' n : ℕ, q ^ (j * n ^ 2 + (j + 2 * k) * n + k) /
          (1 - q ^ (j * n + k))) := by
      rw [hlowerComm, hupperComm]
      congr 1
      · exact tsum_congr fun m => lambertKernel_lower_row q j k m hq hk
      · exact tsum_congr fun n => lambertKernel_upper_row q j k n hq hk
    _ = ∑' n : ℕ,
        q ^ (j * n ^ 2 + 2 * k * n) * (1 + q ^ (j * n + k)) /
          (1 - q ^ (j * n + k)) := by
      have hlow : Summable (fun m : ℕ =>
          q ^ (j * m ^ 2 + 2 * k * m) / (1 - q ^ (j * m + k))) := by
        rw [← summable_congr (fun m => lambertKernel_lower_row q j k m hq hk)]
        exact hlower.prod_symm.prod
      have hupp : Summable (fun n : ℕ =>
          q ^ (j * n ^ 2 + (j + 2 * k) * n + k) /
            (1 - q ^ (j * n + k))) := by
        rw [← summable_congr (fun n => lambertKernel_upper_row q j k n hq hk)]
        exact hupper.prod_symm.prod
      rw [← hlow.tsum_add hupp]
      apply tsum_congr
      intro n
      have hden : 1 - q ^ (j * n + k) ≠ 0 := by
        apply sub_ne_zero.mpr
        intro heq
        have : ‖q ^ (j * n + k)‖ < 1 := by
          rw [norm_pow]
          exact pow_lt_one₀ (norm_nonneg q) hq (by omega)
        rw [← heq, norm_one] at this
        exact lt_irrefl 1 this
      have hpow :
          q ^ (j * n ^ 2 + (j + 2 * k) * n + k) =
            q ^ (j * n ^ 2 + 2 * k * n) * q ^ (j * n + k) := by
        rw [← pow_add]
        congr 1
        ring
      rw [hpow]
      field_simp [hden]

/-- Equation (3.3.8), obtained from `lambert_dissection` at `(j,k)=(3,1)`
and `(3,2)`; the latter specialization carries the source's leading `q`. -/
theorem lambertSeries_eq_quadraticSeries (q : ℂ) (hq : ‖q‖ < 1) :
    firstLambertSeries q - secondLambertSeries q =
      firstQuadraticSeries q - secondQuadraticSeries q := by
  have hfirst := lambert_dissection q 3 1 hq (by omega)
  have hsecond := lambert_dissection q 3 2 hq (by omega)
  have hfirst' : firstLambertSeries q = firstQuadraticSeries q := by
    simpa [firstLambertSeries, firstLambertTerm, firstQuadraticSeries,
      firstQuadraticTerm] using hfirst
  have hsecond' : secondLambertSeries q = secondQuadraticSeries q := by
    unfold secondLambertSeries secondQuadraticSeries
    calc
      (∑' n : ℕ, secondLambertTerm q n) =
          q * (∑' n : ℕ, q ^ (2 * n) / (1 - q ^ (3 * n + 2))) := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        unfold secondLambertTerm
        rw [show q ^ (2 * n + 1) = q * q ^ (2 * n) by rw [pow_succ']]
        ring
      _ = q * (∑' n : ℕ,
          q ^ (3 * n ^ 2 + 4 * n) * (1 + q ^ (3 * n + 2)) /
            (1 - q ^ (3 * n + 2))) := by rw [hsecond]
      _ = ∑' n : ℕ, secondQuadraticTerm q n := by
        rw [← tsum_mul_left]
        apply tsum_congr
        intro n
        unfold secondQuadraticTerm
        rw [show q ^ (3 * n ^ 2 + 4 * n + 1) =
          q * q ^ (3 * n ^ 2 + 4 * n) by rw [pow_succ']]
        ring
  rw [hfirst', hsecond']

/-- The complete two-line identity printed as equations (3.3.7) and (3.3.8). -/
noncomputable def statement (q : ℂ) : Prop :=
  sourceProduct q = firstLambertSeries q - secondLambertSeries q ∧
    firstLambertSeries q - secondLambertSeries q =
      firstQuadraticSeries q - secondQuadraticSeries q

/-- Entry 3.3.4 on the chapter's standing disk `|q|<1`.  The first equality
is the exact `1ψ1` specialization used by the source, including the endpoint
`q=0`; the second is the source's elementary lattice dissection. -/
theorem sourceIdentity (q : ℂ) (hq : ‖q‖ < 1) : statement q := by
  exact ⟨product_eq_lambertSeries q hq,
    lambertSeries_eq_quadraticSeries q hq⟩

end RNotes.PartII.Chapter03.Entry_3_3_4


