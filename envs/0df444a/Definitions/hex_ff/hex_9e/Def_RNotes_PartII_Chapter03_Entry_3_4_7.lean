-- Prove2me | Definitions.hex_ff.hex_9e.Def_RNotes_PartII_Chapter03_Entry_3_4_7
-- name    : RNotes_PartII_Chapter03_Entry_3_4_7
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:38:53.528138+00:00
-- url     : https://prove2.me/theorems/ff9eac65-e936-510a-af8d-8f4efff308a1
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_7
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_7` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 38 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_7 of the rnote repository at ff7e780a.

import Definitions.hex_c7.hex_2b.Def_RNotes_PartII_Chapter03_Entry_3_4_1
import Definitions.hex_17.hex_46.Def_RNotes_PartII_Chapter02_Entry_2_3_1
import Definitions.hex_ee.hex_09.Def_RNotes_PartII_Chapter02_SearsThomae

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.4.7

Entry 3.4.7 (p. 15) is equation (3.4.11):

```text
  sum n >= 0, a^(-n-1)b^(-n)q^(n^2) /
      ((-1/a;q)_(n+1)(-q/b;q)_n)
    + sum n >= 1, (-aq;q)_(n-1)(-b;q)_n q^n
  = (-aq;q)_infinity / ((q;q)_infinity(-q/b;q)_infinity)
      * (sum n >= 0, b^n q^(n(n+1)/2)/(1+aq^n)
        + a^(-1) sum n >= 1,
            b^(-n)q^(n(n+1)/2)/(1+q^n/a)).
```

The source joins each pair of unilateral sums into a bilateral series and
then applies Bailey's `2psi2` transformation (3.2.2), with both upper
parameters equal to `1/tau`, before taking `tau -> 0`.

The printed assumptions `a,b != 0` do not exclude poles.  In particular,
`a=-1` and `q=0` make both `(-1/a;q)_1` and `1+a` vanish.  We therefore
record every displayed denominator separately from the source domain.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_7

open RNotes
open Filter
open scoped Topology

/-! ## Literal statement and regular locus -/

/-- The chapter disk and the two nonzero parameters stated by the source. -/
def printedDomain (a b q : ℂ) : Prop :=
  ‖q‖ < 1 ∧ a ≠ 0 ∧ b ≠ 0

/-- Regularity of every denominator family displayed in (3.4.11). -/
def DenominatorAdmissible (a b q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (-1 / a) q (n + 1) ≠ 0) ∧
  (∀ n : ℕ, Upstream.finiteQPoch (-q / b) q n ≠ 0) ∧
  (∀ n : ℕ, 1 + a * q ^ n ≠ 0) ∧
  (∀ n : ℕ, 1 + q ^ (n + 1) / a ≠ 0) ∧
  qPochhammerInfinity (-q / b) q ≠ 0

/-- The source domain allows a pole already in the zeroth first summand. -/
theorem printedDomain_allows_zero_first_denominator :
    printedDomain (-1) 1 0 ∧
      Upstream.finiteQPoch (-1 / (-1 : ℂ)) 0 1 = 0 := by
  constructor
  · norm_num [printedDomain]
  · norm_num [Upstream.finiteQPoch]

/-- The first summand in (3.4.11). -/
noncomputable def firstTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  a⁻¹ ^ (n + 1) * b⁻¹ ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch (-1 / a) q (n + 1) *
      Upstream.finiteQPoch (-q / b) q n)

/-- The first unilateral series in (3.4.11). -/
noncomputable def firstSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm a b q n

/-- The second source summand with its printed index written as `m+1`. -/
noncomputable def secondTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (-a * q) q m *
    Upstream.finiteQPoch (-b) q (m + 1) * q ^ (m + 1)

/-- The second unilateral series in (3.4.11). -/
noncomputable def secondSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, secondTerm a b q m

/-- The nonnegative half of the Lambert series on the right. -/
noncomputable def firstLambertTerm (a b q : ℂ) (n : ℕ) : ℂ :=
  b ^ n * q ^ RNotesQseries.triangular n / (1 + a * q ^ n)

noncomputable def firstLambertSeries (a b q : ℂ) : ℂ :=
  ∑' n : ℕ, firstLambertTerm a b q n

/-- The negative half of the bilateral Lambert series, indexed by `-(m+1)`. -/
noncomputable def secondLambertTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  a⁻¹ * b⁻¹ ^ (m + 1) *
    q ^ RNotesQseries.triangular (m + 1) /
      (1 + q ^ (m + 1) / a)

noncomputable def secondLambertSeries (a b q : ℂ) : ℂ :=
  ∑' m : ℕ, secondLambertTerm a b q m

/-- The product multiplying the two Lambert halves. -/
noncomputable def sourcePrefactor (a b q : ℂ) : ℂ :=
  qPochhammerInfinity (-a * q) q /
    (qPochhammerInfinity q q * qPochhammerInfinity (-q / b) q)

/-- Entry 3.4.7 exactly as printed, with both `n>=1` sums reindexed. -/
noncomputable def statement (a b q : ℂ) : Prop :=
  firstSeries a b q + secondSeries a b q =
    sourcePrefactor a b q *
      (firstLambertSeries a b q + secondLambertSeries a b q)

/-! ## Absolute convergence -/

private theorem firstFinitePochhammer_all_ne_zero
    {a b q : ℂ} (hden : DenominatorAdmissible a b q) :
    ∀ n : ℕ, Upstream.finiteQPoch (-1 / a) q n ≠ 0 := by
  intro n
  cases n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n => simpa using hden.1 n

/-- The first source series is absolutely summable.  Uniform bounds on the
two reciprocal finite products leave an arbitrary exponential factor times
the quadratic `q^(n^2)` tail. -/
theorem firstTerm_summable {a b q : ℂ}
    (h : printedDomain a b q) (hden : DenominatorAdmissible a b q) :
    Summable (firstTerm a b q) := by
  have hfirstInf : qPochhammerInfinity (-1 / a) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_finiteQPoch
      (-1 / a) q h.1 (firstFinitePochhammer_all_ne_zero hden)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-1 / a) q h.1 hfirstInf
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q / b) q h.1 hden.2.2.2.2
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-1 / a) q 0)⁻¹).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (-q / b) q 0)⁻¹).trans (hC₂ 0)
  let K : ℝ := ‖a⁻¹‖ * ‖b⁻¹‖
  have hmajor : Summable (fun n : ℕ =>
      (C₁ * C₂ * ‖a⁻¹‖) *
        (K ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (Chapter01.EntirePochSeries.summable_pow_mul_triangular
      K q (by positivity) h.1).mul_left (C₁ * C₂ * ‖a⁻¹‖)
  apply hmajor.of_norm_bounded
  intro n
  have hcoeff :
      ‖(Upstream.finiteQPoch (-q / b) q n)⁻¹‖ *
          ‖(Upstream.finiteQPoch (-1 / a) q (n + 1))⁻¹‖ ≤ C₂ * C₁ :=
    mul_le_mul (hC₂ n) (hC₁ (n + 1)) (norm_nonneg _) hC₂0
  have hsq := Chapter01.Entry_1_4_6.norm_sqPower_le_triangularPower q h.1 n
  rw [firstTerm, div_eq_mul_inv, mul_inv_rev, norm_mul, norm_mul,
    norm_mul, norm_mul, norm_pow, norm_pow, norm_pow]
  calc
    ‖a⁻¹‖ ^ (n + 1) * ‖b⁻¹‖ ^ n * ‖q‖ ^ n ^ 2 *
          (‖(Upstream.finiteQPoch (-q / b) q n)⁻¹‖ *
            ‖(Upstream.finiteQPoch (-1 / a) q (n + 1))⁻¹‖) ≤
        ‖a⁻¹‖ ^ (n + 1) * ‖b⁻¹‖ ^ n *
          ‖q ^ RNotesQseries.triangular n‖ * (C₂ * C₁) := by
      gcongr
      simpa [norm_pow] using hsq
    _ = (C₁ * C₂ * ‖a⁻¹‖) *
          (K ^ n * ‖q ^ RNotesQseries.triangular n‖) := by
      rw [pow_succ, mul_pow]
      ring

/-- The second source series has geometric decay after bounding its two
finite numerator products. -/
theorem secondTerm_summable {a b q : ℂ} (h : printedDomain a b q) :
    Summable (secondTerm a b q) := by
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-a * q) q h.1
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-b) q h.1
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-a * q) q 0)).trans (hC₁ 0)
  have hmajor : Summable (fun m : ℕ =>
      (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg q) h.1).mul_left
      (C₁ * C₂ * ‖q‖)
  apply hmajor.of_norm_bounded
  intro m
  rw [secondTerm, norm_mul, norm_mul, norm_pow, pow_succ]
  have hcoeff :
      ‖Upstream.finiteQPoch (-a * q) q m‖ *
          ‖Upstream.finiteQPoch (-b) q (m + 1)‖ ≤ C₁ * C₂ :=
    mul_le_mul (hC₁ m) (hC₂ (m + 1)) (norm_nonneg _) hC₁0
  calc
    ‖Upstream.finiteQPoch (-a * q) q m‖ *
          ‖Upstream.finiteQPoch (-b) q (m + 1)‖ * (‖q‖ ^ m * ‖q‖) ≤
        (C₁ * C₂) * (‖q‖ ^ m * ‖q‖) := by
      gcongr
    _ = C₁ * C₂ * ‖q‖ * ‖q‖ ^ m := by ring

/-- Reciprocals of `1+c*q^n` are uniformly bounded on the chapter disk.
The statement is analytic and does not need finite regularity; at a pole the
field inverse is totalized, while `DenominatorAdmissible` separately records
that the source quotient is literal. -/
private theorem exists_one_add_pow_inv_norm_bound
    (c q : ℂ) (hq : ‖q‖ < 1) :
    ∃ C : ℝ, ∀ n : ℕ, ‖(1 + c * q ^ n)⁻¹‖ ≤ C := by
  have hpow : Tendsto (fun n : ℕ => c * q ^ n) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_norm_lt_one hq).const_mul c
  have hden : Tendsto (fun n : ℕ => 1 + c * q ^ n) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.add hpow
  have hinv : Tendsto (fun n : ℕ => (1 + c * q ^ n)⁻¹)
      atTop (𝓝 (1 : ℂ)) := by
    simpa using hden.inv₀ (by norm_num : (1 : ℂ) ≠ 0)
  obtain ⟨C, hC⟩ :=
    (Metric.isBounded_range_of_tendsto _ hinv).exists_norm_le
  exact ⟨C, fun n => hC _ ⟨n, rfl⟩⟩

/-- The nonnegative Lambert half is absolutely summable. -/
theorem firstLambertTerm_summable {a b q : ℂ} (h : printedDomain a b q) :
    Summable (firstLambertTerm a b q) := by
  obtain ⟨C, hC⟩ := exists_one_add_pow_inv_norm_bound a q h.1
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((1 + a * q ^ 0)⁻¹)).trans (hC 0)
  have hmajor : Summable (fun n : ℕ =>
      C * (‖b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖)) :=
    (Chapter01.EntirePochSeries.summable_pow_mul_triangular
      ‖b‖ q (norm_nonneg b) h.1).mul_left C
  apply hmajor.of_norm_bounded
  intro n
  rw [firstLambertTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_pow]
  calc
    ‖b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ *
          ‖(1 + a * q ^ n)⁻¹‖ ≤
        ‖b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖ * C := by
      gcongr
      exact hC n
    _ = C * (‖b‖ ^ n * ‖q ^ RNotesQseries.triangular n‖) := by ring

/-- The strictly negative Lambert half is absolutely summable. -/
theorem secondLambertTerm_summable {a b q : ℂ}
    (h : printedDomain a b q) :
    Summable (secondLambertTerm a b q) := by
  obtain ⟨C, hC⟩ := exists_one_add_pow_inv_norm_bound (1 / a) q h.1
  have hC0 : 0 ≤ C :=
    (norm_nonneg ((1 + (1 / a) * q ^ 0)⁻¹)).trans (hC 0)
  let K : ℝ := ‖b⁻¹‖ * ‖q‖
  have hmajor : Summable (fun m : ℕ =>
      (C * ‖a⁻¹‖ * ‖b⁻¹‖ * ‖q‖) *
        (K ^ m * ‖q ^ RNotesQseries.triangular m‖)) :=
    (Chapter01.EntirePochSeries.summable_pow_mul_triangular
      K q (by positivity) h.1).mul_left (C * ‖a⁻¹‖ * ‖b⁻¹‖ * ‖q‖)
  apply hmajor.of_norm_bounded
  intro m
  have hden :
      ‖(1 + q ^ (m + 1) / a)⁻¹‖ ≤ C := by
    simpa [div_eq_mul_inv, mul_comm] using hC (m + 1)
  have htri :
      RNotesQseries.triangular (m + 1) =
        RNotesQseries.triangular m + (m + 1) := by
    simpa [Nat.succ_eq_add_one] using
      RNotesQseries.triangular_succ m
  rw [secondLambertTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
    norm_pow, norm_pow, htri,
    pow_add ‖q‖ (RNotesQseries.triangular m) (m + 1),
    pow_succ ‖b⁻¹‖ m, pow_succ ‖q‖ m]
  calc
    ‖a⁻¹‖ * (‖b⁻¹‖ ^ m * ‖b⁻¹‖) *
            (‖q‖ ^ RNotesQseries.triangular m * (‖q‖ ^ m * ‖q‖)) *
          ‖(1 + q ^ (m + 1) / a)⁻¹‖ ≤
        ‖a⁻¹‖ * (‖b⁻¹‖ ^ m * ‖b⁻¹‖) *
            (‖q‖ ^ RNotesQseries.triangular m * (‖q‖ ^ m * ‖q‖)) * C := by
      gcongr
    _ = (C * ‖a⁻¹‖ * ‖b⁻¹‖ * ‖q‖) *
          (K ^ m * ‖q ^ RNotesQseries.triangular m‖) := by
      rw [mul_pow, norm_pow]
      ring

/-! ## The degenerate base -/

@[simp] theorem firstTerm_zero_base_succ (a b : ℂ) (n : ℕ) :
    firstTerm a b 0 (n + 1) = 0 := by
  unfold firstTerm
  rw [zero_pow (by positivity : (n + 1) ^ 2 ≠ 0)]
  ring

theorem firstTerm_zero_base_zero {a : ℂ} (ha : a ≠ 0)
    (hone : 1 + a ≠ 0) (b : ℂ) :
    firstTerm a b 0 0 = 1 / (1 + a) := by
  rw [firstTerm]
  simp only [pow_zero, mul_one]
  rw [show Upstream.finiteQPoch (-1 / a) 0 1 = 1 + 1 / a by
    simp [Upstream.finiteQPoch]
    ring]
  have hden : 1 + 1 / a ≠ 0 := by
    rw [show 1 + 1 / a = (a + 1) / a by field_simp [ha]]
    exact div_ne_zero (by simpa [add_comm] using hone) ha
  simp [Upstream.finiteQPoch]
  field_simp [ha, hone, hden]
  rw [show 1 + a = a + 1 by ring,
    div_self (by simpa [add_comm] using hone)]

theorem firstSeries_zero_base {a b : ℂ} (ha : a ≠ 0)
    (hone : 1 + a ≠ 0) :
    firstSeries a b 0 = 1 / (1 + a) := by
  rw [firstSeries, tsum_eq_single 0]
  · exact firstTerm_zero_base_zero ha hone b
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact firstTerm_zero_base_succ a b m

@[simp] theorem secondSeries_zero_base (a b : ℂ) :
    secondSeries a b 0 = 0 := by
  have hzero : (fun m : ℕ => secondTerm a b 0 m) =
      (fun _ : ℕ => (0 : ℂ)) := by
    funext m
    rw [secondTerm, zero_pow (by omega : m + 1 ≠ 0)]
    ring
  rw [secondSeries, hzero, tsum_zero]

@[simp] theorem firstLambertTerm_zero_base_succ (a b : ℂ) (n : ℕ) :
    firstLambertTerm a b 0 (n + 1) = 0 := by
  unfold firstLambertTerm
  rw [zero_pow (by
    rw [RNotesQseries.triangular_succ]
    omega : RNotesQseries.triangular (n + 1) ≠ 0)]
  ring

theorem firstLambertSeries_zero_base (a b : ℂ) :
    firstLambertSeries a b 0 = 1 / (1 + a) := by
  rw [firstLambertSeries, tsum_eq_single 0]
  · simp [firstLambertTerm, RNotesQseries.triangular]
  · intro n hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    exact firstLambertTerm_zero_base_succ a b m

@[simp] theorem secondLambertSeries_zero_base (a b : ℂ) :
    secondLambertSeries a b 0 = 0 := by
  have hzero : (fun m : ℕ => secondLambertTerm a b 0 m) =
      (fun _ : ℕ => (0 : ℂ)) := by
    funext m
    rw [secondLambertTerm, zero_pow (by
      rw [RNotesQseries.triangular_succ]
      omega : RNotesQseries.triangular (m + 1) ≠ 0)]
    ring
  rw [secondLambertSeries, hzero, tsum_zero]

@[simp] theorem sourcePrefactor_zero_base (a b : ℂ) :
    sourcePrefactor a b 0 = 1 := by
  simp [sourcePrefactor,
    Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]

/-- The singular reciprocal-coordinate proof is unnecessary at `q=0`;
the two sides reduce directly to their zeroth Lambert term. -/
theorem statement_zero {a b : ℂ} (ha : a ≠ 0) (hone : 1 + a ≠ 0) :
    statement a b 0 := by
  rw [statement, firstSeries_zero_base ha hone,
    secondSeries_zero_base, sourcePrefactor_zero_base,
    firstLambertSeries_zero_base, secondLambertSeries_zero_base]
  ring

/-! ## Elimination of the negative bilateral indices -/

/-- The coefficient of bilateral index `-(m+1)` before finite-product
reversal.  The two products are the reciprocals of the negative-index
q-Pochhammer factors in (3.4.12). -/
noncomputable def negativeBilateralTerm (a b q : ℂ) (m : ℕ) : ℂ :=
  a ^ m * b ^ (m + 1) * q ^ ((m + 1) ^ 2) *
    Upstream.finiteQPoch ((-1 / a) * q⁻¹ ^ m) q m *
    Upstream.finiteQPoch ((-q / b) * q⁻¹ ^ (m + 1)) q (m + 1)

/-- Reversal of the two negative-index products produces exactly the second
summand printed by Ramanujan. -/
theorem negativeBilateralTerm_eq_secondTerm
    (a b q : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    negativeBilateralTerm a b q m = secondTerm a b q m := by
  have hx : -1 / a ≠ 0 := div_ne_zero (by norm_num) ha
  have hy : -q / b ≠ 0 := div_ne_zero (neg_ne_zero.mpr hq) hb
  rw [negativeBilateralTerm, secondTerm,
    Entry_3_4_1.finiteQPoch_reverse (-1 / a) q hx hq m,
    Entry_3_4_1.finiteQPoch_reverse (-q / b) q hy hq (m + 1)]
  have hfirst : q / (-1 / a) = -a * q := by field_simp [ha]
  have hsecond : q / (-q / b) = -b := by field_simp [hb, hq]
  rw [hfirst, hsecond]
  have hnegFirst : -(-1 / a) = 1 / a := by ring
  have hnegSecond : -(-q / b) = q / b := by ring
  have haScalar : a ^ m * (1 / a) ^ m = 1 := by
    rw [← mul_pow]
    field_simp [ha]
    simp
  have hbScalar : b ^ (m + 1) * (q / b) ^ (m + 1) = q ^ (m + 1) := by
    rw [← mul_pow]
    field_simp [hb]
  have htri :
      m * (m + 1) / 2 + (m + 1) * (m + 2) / 2 = (m + 1) ^ 2 := by
    change RNotesQseries.triangular m +
      RNotesQseries.triangular (m + 1) = (m + 1) ^ 2
    rw [RNotesQseries.triangular_succ]
    have htwo := RNotesQseries.two_mul_triangular m
    nlinarith
  have hqScalar :
      q ^ ((m + 1) ^ 2) * q⁻¹ ^ (m * (m + 1) / 2) *
          q⁻¹ ^ ((m + 1) * (m + 2) / 2) = 1 := by
    rw [show
      q ^ ((m + 1) ^ 2) * q⁻¹ ^ (m * (m + 1) / 2) *
            q⁻¹ ^ ((m + 1) * (m + 2) / 2) =
          q ^ ((m + 1) ^ 2) *
            q⁻¹ ^
              (m * (m + 1) / 2 + (m + 1) * (m + 2) / 2) by
        rw [pow_add]
        ring,
      htri, ← mul_pow]
    field_simp [hq]
    simp
  rw [hnegFirst, hnegSecond,
    show m + 1 + 1 = m + 2 by omega,
    show -a * q = -(a * q) by ring]
  calc
    a ^ m * b ^ (m + 1) * q ^ (m + 1) ^ 2 *
            ((1 / a) ^ m * q⁻¹ ^ (m * (m + 1) / 2) *
              Upstream.finiteQPoch (-(a * q)) q m) *
          ((q / b) ^ (m + 1) *
            q⁻¹ ^ ((m + 1) * (m + 2) / 2) *
              Upstream.finiteQPoch (-b) q (m + 1)) =
        (a ^ m * (1 / a) ^ m) *
          (b ^ (m + 1) * (q / b) ^ (m + 1)) *
          (q ^ ((m + 1) ^ 2) * q⁻¹ ^ (m * (m + 1) / 2) *
            q⁻¹ ^ ((m + 1) * (m + 2) / 2)) *
          Upstream.finiteQPoch (-(a * q)) q m *
          Upstream.finiteQPoch (-b) q (m + 1) := by ring
    _ = Upstream.finiteQPoch (-(a * q)) q m *
          Upstream.finiteQPoch (-b) q (m + 1) * q ^ (m + 1) := by
      rw [haScalar, hbScalar, hqScalar]
      ring

/-- The bilateral Lambert coefficient at index `-(m+1)`, before clearing
its negative power of `q`. -/
noncomputable def negativeLambertBilateralTerm
    (a b q : ℂ) (m : ℕ) : ℂ :=
  b⁻¹ ^ (m + 1) * q ^ RNotesQseries.triangular m /
    (1 + a * q⁻¹ ^ (m + 1))

/-- Clearing the negative power in the Lambert denominator gives the second
unilateral Lambert summand in (3.4.11). -/
theorem negativeLambertBilateralTerm_eq_secondLambertTerm
    (a b q : ℂ) (ha : a ≠ 0) (hb : b ≠ 0) (hq : q ≠ 0) (m : ℕ) :
    negativeLambertBilateralTerm a b q m =
      secondLambertTerm a b q m := by
  have hdenLeft :
      1 + a * q⁻¹ ^ (m + 1) =
        (q ^ (m + 1) + a) / q ^ (m + 1) := by
    have hcancel : q⁻¹ ^ (m + 1) * q ^ (m + 1) = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ hq, one_pow]
    apply (eq_div_iff (pow_ne_zero (m + 1) hq)).2
    calc
      (1 + a * q⁻¹ ^ (m + 1)) * q ^ (m + 1) =
          q ^ (m + 1) + a * (q⁻¹ ^ (m + 1) * q ^ (m + 1)) := by ring
      _ = q ^ (m + 1) + a := by rw [hcancel, mul_one]
  have hdenRight :
      1 + q ^ (m + 1) / a =
        (a + q ^ (m + 1)) / a := by
    field_simp [ha]
  have htriSucc :
      RNotesQseries.triangular (m + 1) =
        RNotesQseries.triangular m + (m + 1) := by
    simpa [Nat.succ_eq_add_one] using
      RNotesQseries.triangular_succ m
  rw [negativeLambertBilateralTerm, secondLambertTerm,
    hdenLeft, hdenRight,
    htriSucc, pow_add]
  field_simp [ha, hb, hq]
  ring

/-! ## A unilateral reduction of the first half

The first source series is already a specialization of Entry 2.3.1.  This
does not prove the bilateral transformation, but it gives an independent
unilateral certificate and isolates the genuinely new second half.
-/

/-- Removing the initial factor from `(-1/a;q)_(n+1)` leaves
`(-q/a;q)_n`. -/
theorem finiteQPoch_neg_inv_succ_shift (a q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch (-1 / a) q (n + 1) =
      (1 + 1 / a) * Upstream.finiteQPoch (-q / a) q n := by
  have hshift := finiteQPoch_parameter_shift (-1 / a) q n
  rw [Upstream.finiteQPoch_succ]
  calc
    Upstream.finiteQPoch (-1 / a) q n *
          (1 - (-1 / a) * q ^ n) =
        (1 - (-1 / a) * q ^ n) *
          Upstream.finiteQPoch (-1 / a) q n := by ring
    _ = (1 - (-1 / a)) *
          Upstream.finiteQPoch ((-1 / a) * q) q n := hshift.symm
    _ = (1 + 1 / a) *
          Upstream.finiteQPoch (-q / a) q n := by
      congr 2 <;> ring

/-- Termwise, the first half of Entry 3.4.7 is `1/(1+a)` times the first
series in Entry 2.3.1 at reciprocal negative parameters. -/
theorem firstTerm_eq_entry_2_3_1
    (a b q : ℂ) (ha : a ≠ 0) (hone : 1 + a ≠ 0) (n : ℕ) :
    firstTerm a b q n =
      (1 / (1 + a)) *
        Chapter02.Entry_2_3_1.firstLeftTerm (-1 / a) (-1 / b) q n := by
  rw [firstTerm, Chapter02.Entry_2_3_1.firstLeftTerm,
    finiteQPoch_neg_inv_succ_shift]
  have hshift0 : 1 + 1 / a = (1 + a) / a := by
    field_simp [ha]
    ring
  rw [hshift0]
  field_simp [ha, hone]
  have haPow : a * (1 / a) ^ (n + 1) = (1 / a) ^ n := by
    rw [pow_succ]
    field_simp [ha]
  have habPow : (1 / (a * b)) ^ n = (1 / a) ^ n * (1 / b) ^ n := by
    simp only [one_div, mul_inv_rev, mul_pow]
    ring
  rw [haPow, habPow]
  ring

/-- The corresponding equality of sums. -/
theorem firstSeries_eq_entry_2_3_1
    (a b q : ℂ) (ha : a ≠ 0) (hone : 1 + a ≠ 0) :
    firstSeries a b q =
      (1 / (1 + a)) *
        Chapter02.Entry_2_3_1.firstLeftSeries (-1 / a) (-1 / b) q := by
  rw [firstSeries, Chapter02.Entry_2_3_1.firstLeftSeries]
  calc
    ∑' n : ℕ, firstTerm a b q n =
        ∑' n : ℕ, (1 / (1 + a)) *
          Chapter02.Entry_2_3_1.firstLeftTerm (-1 / a) (-1 / b) q n :=
      tsum_congr (firstTerm_eq_entry_2_3_1 a b q ha hone)
    _ = (1 / (1 + a)) *
          ∑' n : ℕ, Chapter02.Entry_2_3_1.firstLeftTerm
            (-1 / a) (-1 / b) q n := tsum_mul_left

/-- The first displayed denominator at index zero already excludes the
additional pole `a=-1` used in the source's normalization. -/
theorem one_add_a_ne_zero
    {a b q : ℂ} (ha : a ≠ 0) (hden : DenominatorAdmissible a b q) :
    1 + a ≠ 0 := by
  have hzero := hden.1 0
  rw [finiteQPoch_neg_inv_succ_shift a q 0] at hzero
  simp only [Upstream.finiteQPoch_zero, mul_one] at hzero
  intro hone
  apply hzero
  rw [show 1 + 1 / a = (1 + a) / a by
    field_simp [ha]
    ring]
  simp [hone]

/-- The shifted denominator required by Entry 2.3.1 is inherited from the
first denominator family of Entry 3.4.7. -/
theorem entry_2_3_1_denominatorAdmissible
    {a b q : ℂ} (hden : DenominatorAdmissible a b q) :
    Chapter02.Entry_2_3_1.DenominatorAdmissible (-q / a) q := by
  intro n
  have hn := hden.1 n
  rw [finiteQPoch_neg_inv_succ_shift a q n] at hn
  exact right_ne_zero_of_mul hn

/-- On the auxiliary disk `‖q/b‖<1`, Entry 2.3.1 evaluates the first
source series.  This is a local certificate only; the quadratic source
series itself converges without that extra bound. -/
theorem firstSeries_local_evaluation
    {a b q : ℂ} (h : printedDomain a b q)
    (hden : DenominatorAdmissible a b q) (hqb : ‖q / b‖ < 1) :
    firstSeries a b q =
      (1 / (1 + a)) *
        (1 + (-1 / a) *
          ∑' n : ℕ, Chapter02.Entry_2_3_1.firstRightTailTerm
            (-1 / a) (-1 / b) q n) := by
  have hone := one_add_a_ne_zero h.2.1 hden
  have hbq : ‖(-1 / b) * q‖ < 1 := by
    simpa [norm_div, div_eq_mul_inv, mul_comm] using hqb
  have hdenEntry :
      Chapter02.Entry_2_3_1.DenominatorAdmissible ((-1 / a) * q) q := by
    simpa [show (-1 / a) * q = -q / a by ring] using
      entry_2_3_1_denominatorAdmissible hden
  have hentry := Chapter02.Entry_2_3_1.regularLocusIdentity
    (-1 / a) (-1 / b) q h.1 hbq
      hdenEntry
  rw [Chapter02.Entry_2_3_1.firstStatement] at hentry
  rw [firstSeries_eq_entry_2_3_1 a b q h.2.1 hone, hentry]

end RNotes.PartII.Chapter03.Entry_3_4_7


