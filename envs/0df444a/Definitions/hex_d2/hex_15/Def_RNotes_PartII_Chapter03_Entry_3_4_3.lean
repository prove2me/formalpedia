-- Prove2me | Definitions.hex_d2.hex_15.Def_RNotes_PartII_Chapter03_Entry_3_4_3
-- name    : RNotes_PartII_Chapter03_Entry_3_4_3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-06T00:17:40.22464+00:00
-- url     : https://prove2.me/theorems/d2151dcf-a03c-589e-9008-c9ad3ae5bc9e
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_4_3
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_4_3` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 67 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_4_3 of the rnote repository at 10f18208.

import Definitions.hex_96.hex_fa.Def_RNotes_PartII_Chapter03_Entry_3_4_1_SpecialValue
import Definitions.hex_da.hex_71.Def_RNotes_PartII_Chapter03_Entry_3_3_4
import Definitions.hex_64.hex_42.Def_RNotes_PartII_Chapter01_Entry_1_4_9
import Definitions.hex_a9.hex_64.Def_RNotes_PartII_Chapter01_Entry_1_7_13
import Definitions.hex_3c.hex_24.Def_RNotes_PartII_Chapter01_QPochhammerLogDerivative

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part II, Entry 3.4.3

Entry 3.4.3 is equation (3.4.6):

```text
sum n >= 0, (-1)^n (q;q^2)_n / (-q;q)_(2n) q^(n^2)
  + 2 sum n >= 1, (-q;q)_(2n-1) / (q;q^2)_n q^n
= (-q;q^2)_infinity / phi(-q^2)
    * (1 + 6 sum n >= 0, q^(6n+2)/(1-q^(6n+2))
         - 6 sum n >= 0, q^(6n+4)/(1-q^(6n+4))).
```

The left side is the specialization `a = -1` of Entry 3.4.1.  The right
side is not obtained by literal substitution: both the theta numerator and
the denominator theta in (3.4.1) vanish at `a = -1`.  The source computes
their removable quotient by logarithmic differentiation.  This file first
records the printed identity and the exact left-series specialization.
-/

namespace RNotes.PartII.Chapter03.Entry_3_4_3

open RNotes
open Filter
open scoped Topology

/-! ## Source statement -/

/-- The chapter-wide disk condition in force at Entry 3.4.3. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand in the first series of (3.4.6). -/
noncomputable def firstTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch q (q ^ 2) n /
      Upstream.finiteQPoch (-q) q (2 * n) *
    (-1 : ℂ) ^ n * q ^ (n ^ 2)

/-- The first series of (3.4.6). -/
noncomputable def firstSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, firstTerm q n

/-- The summand in the second source series, with its printed index written
as `m+1` so that the Lean series is indexed by all natural numbers. -/
noncomputable def secondTerm (q : ℂ) (m : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q (2 * m + 1) /
      Upstream.finiteQPoch q (q ^ 2) (m + 1) *
    q ^ (m + 1)

/-- The second series of (3.4.6), before its printed scalar factor `2`. -/
noncomputable def secondSeries (q : ℂ) : ℂ :=
  ∑' m : ℕ, secondTerm q m

/-- A Lambert-series summand in residue class `r` modulo six. -/
noncomputable def lambertTerm (q : ℂ) (r n : ℕ) : ℂ :=
  q ^ (6 * n + r) / (1 - q ^ (6 * n + r))

/-- The residue-class `2` Lambert series in (3.4.6). -/
noncomputable def lambertTwo (q : ℂ) : ℂ :=
  ∑' n : ℕ, lambertTerm q 2 n

/-- The residue-class `4` Lambert series in (3.4.6). -/
noncomputable def lambertFour (q : ℂ) : ℂ :=
  ∑' n : ℕ, lambertTerm q 4 n

/-- The bracket multiplying the infinite-product quotient in (3.4.6). -/
noncomputable def lambertCombination (q : ℂ) : ℂ :=
  1 + 6 * lambertTwo q - 6 * lambertFour q

/-- The product coefficient `(-q;q^2)_infinity / phi(-q^2)`. -/
noncomputable def sourceCoefficient (q : ℂ) : ℂ :=
  qPochhammerInfinity (-q) (q ^ 2) /
    Chapter01.Entry_1_4_9.phiNeg (q ^ 2)

/-- Euler's signed-product identity and Entry 1.4.9 reduce the source
coefficient to the reciprocal Euler product.  This is the last product
simplification on printed page 65. -/
theorem sourceCoefficient_eq_euler_inv {q : ℂ} (hq : chapterDomain q) :
    sourceCoefficient q = (qPochhammerInfinity q q)⁻¹ := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnegEven : qPochhammerInfinity (-q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q ^ 2) (q ^ 2) (by simpa) hq2
  have hEuler : qPochhammerInfinity q q ≠ 0 :=
    eulerPochhammerInfinity_ne_zero q hq
  have hphi : Chapter01.Entry_1_4_9.phiNeg (q ^ 2) ≠ 0 :=
    Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hq2
  have hsplit := qPochhammerInfinity_even_odd (-q) q hq
  have hsplit' :
      qPochhammerInfinity (-q) q =
        qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := by
    convert hsplit using 1 <;> (try rfl) <;> ring
  have hmul := qPochhammerInfinity_mul_neg q q hq
  have hphimul :=
    Chapter01.Entry_1_4_9.phiNeg_mul_neg_product (q ^ 2) hq2
  have hcross :
      qPochhammerInfinity (-q) (q ^ 2) * qPochhammerInfinity q q =
        Chapter01.Entry_1_4_9.phiNeg (q ^ 2) := by
    apply mul_right_cancel₀ hnegEven
    calc
      (qPochhammerInfinity (-q) (q ^ 2) * qPochhammerInfinity q q) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2) =
          qPochhammerInfinity q q *
            (qPochhammerInfinity (-q) (q ^ 2) *
              qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by ring
      _ = qPochhammerInfinity q q * qPochhammerInfinity (-q) q := by
        rw [← hsplit']
      _ = qPochhammerInfinity (q ^ 2) (q ^ 2) := hmul
      _ = Chapter01.Entry_1_4_9.phiNeg (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) := hphimul.symm
  unfold sourceCoefficient
  apply (div_eq_iff hphi).2
  rw [← hcross]
  field_simp [hEuler]

/-- Entry 3.4.3 in the source's two-series presentation. -/
noncomputable def statement (q : ℂ) : Prop :=
  firstSeries q + 2 * secondSeries q =
    sourceCoefficient q * lambertCombination q

/-- Nonvanishing of every denominator literally displayed in (3.4.6).
Unlike the singular Entry 3.4.1 quotient at `a=-1`, these conditions follow
from the chapter disk and require no strengthened source domain. -/
def DenominatorAdmissible (q : ℂ) : Prop :=
  (∀ n : ℕ, Upstream.finiteQPoch (-q) q (2 * n) ≠ 0) ∧
  (∀ m : ℕ, Upstream.finiteQPoch q (q ^ 2) (m + 1) ≠ 0) ∧
  Chapter01.Entry_1_4_9.phiNeg (q ^ 2) ≠ 0 ∧
  (∀ n : ℕ, 1 - q ^ (6 * n + 2) ≠ 0) ∧
  (∀ n : ℕ, 1 - q ^ (6 * n + 4) ≠ 0)

/-- The chapter disk makes every denominator in the printed formula nonzero. -/
theorem chapterDomain_denominatorAdmissible {q : ℂ}
    (hq : chapterDomain q) : DenominatorAdmissible q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnegq : ‖-q‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq
  refine ⟨fun n => finiteQPoch_ne_zero_of_norm_lt_one
      (-q) q hnegq hq (2 * n),
    fun m => finiteQPoch_ne_zero_of_norm_lt_one
      q (q ^ 2) hq hq2 (m + 1),
    Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hq2, ?_, ?_⟩
  · intro n
    apply sub_ne_zero.mpr
    intro hpow
    have hnorm : ‖q‖ ^ (6 * n + 2) = 1 := by
      rw [← norm_pow, ← hpow, norm_one]
    exact (ne_of_lt (pow_lt_one₀ (norm_nonneg q) hq (by omega))) hnorm
  · intro n
    apply sub_ne_zero.mpr
    intro hpow
    have hnorm : ‖q‖ ^ (6 * n + 4) = 1 := by
      rw [← norm_pow, ← hpow, norm_one]
    exact (ne_of_lt (pow_lt_one₀ (norm_nonneg q) hq (by omega))) hnorm

/-! ## Absolute convergence -/

/-- The first series converges absolutely under the chapter hypothesis. -/
theorem firstTerm_summable {q : ℂ} (hq : chapterDomain q) :
    Summable (firstTerm q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hnegq : ‖-q‖ < 1 := by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq
  have hnegInf : qPochhammerInfinity (-q) q ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (-q) q hnegq hq
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound q (q ^ 2) hq2
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (-q) q hq hnegInf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)⁻¹).trans (hC₂ 0)
  have hmajor : Summable
      (fun n : ℕ => (C₁ * C₂) *
        ‖thetaNatTerm (-q) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (-q) (q ^ 2) hq2).norm.mul_left (C₁ * C₂)
  apply hmajor.of_norm_bounded
  intro n
  have hweight : ‖(-1 : ℂ)‖ ^ n * ‖q‖ ^ (n ^ 2) =
      ‖thetaNatTerm (-q) (q ^ 2) n‖ := by
    simpa only [norm_mul, norm_pow, neg_one_mul] using
      congrArg norm (Entry_3_4_1.quadraticWeight_eq_thetaNatTerm (-1) q n)
  rw [firstTerm, norm_mul, norm_mul, norm_pow, norm_pow,
    div_eq_mul_inv, norm_mul]
  have hcoeff :
      ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q) q (2 * n))⁻¹‖ ≤ C₁ * C₂ :=
    mul_le_mul (hC₁ n) (hC₂ (2 * n)) (norm_nonneg _) hC₁0
  calc
    ‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q) q (2 * n))⁻¹‖ *
          ‖(-1 : ℂ)‖ ^ n * ‖q‖ ^ (n ^ 2) =
        (‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q) q (2 * n))⁻¹‖) *
          (‖(-1 : ℂ)‖ ^ n * ‖q‖ ^ (n ^ 2)) := by ring
    _ = (‖Upstream.finiteQPoch q (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch (-q) q (2 * n))⁻¹‖) *
          ‖thetaNatTerm (-q) (q ^ 2) n‖ := by rw [hweight]
    _ ≤ (C₁ * C₂) * ‖thetaNatTerm (-q) (q ^ 2) n‖ :=
      mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _)

/-- The second series converges absolutely under the chapter hypothesis. -/
theorem secondTerm_summable {q : ℂ} (hq : chapterDomain q) :
    Summable (secondTerm q) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hqInf : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q (q ^ 2) hq2 hqInf
  have hC₁0 : 0 ≤ C₁ :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans (hC₁ 0)
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg (Upstream.finiteQPoch q (q ^ 2) 0)⁻¹).trans (hC₂ 0)
  have hmajor : Summable
      (fun n : ℕ => (C₁ * C₂ * ‖q‖) * ‖q‖ ^ n) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (C₁ * C₂ * ‖q‖)
  apply hmajor.of_norm_bounded
  intro n
  rw [secondTerm, norm_mul, norm_pow, div_eq_mul_inv, norm_mul]
  have hcoeff :
      ‖Upstream.finiteQPoch (-q) q (2 * n + 1)‖ *
          ‖(Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ ≤ C₁ * C₂ :=
    mul_le_mul (hC₁ (2 * n + 1)) (hC₂ (n + 1))
      (norm_nonneg _) hC₁0
  calc
    ‖Upstream.finiteQPoch (-q) q (2 * n + 1)‖ *
          ‖(Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ *
          ‖q‖ ^ (n + 1) =
        ‖Upstream.finiteQPoch (-q) q (2 * n + 1)‖ *
          ‖(Upstream.finiteQPoch q (q ^ 2) (n + 1))⁻¹‖ *
          (‖q‖ ^ n * ‖q‖) := by rw [pow_succ ‖q‖ n]
    _ ≤ (C₁ * C₂) * (‖q‖ ^ n * ‖q‖) :=
      mul_le_mul_of_nonneg_right hcoeff
        (mul_nonneg (pow_nonneg (norm_nonneg q) n) (norm_nonneg q))
    _ = C₁ * C₂ * ‖q‖ * ‖q‖ ^ n := by ring

/-- Every modulus-six Lambert series whose residue is at least two is
absolutely summable.  The denominator has the uniform lower bound
`1-‖q‖²`, while the numerator is a geometric sequence with ratio `‖q‖⁶`. -/
theorem lambertTerm_summable {q : ℂ} (hq : chapterDomain q)
    (r : ℕ) (hr : 2 ≤ r) : Summable (lambertTerm q r) := by
  let c : ℝ := 1 - ‖q‖ ^ 2
  have hq2 : ‖q‖ ^ 2 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hc : 0 < c := by
    dsimp [c]
    exact sub_pos.mpr hq2
  have hq6 : ‖q‖ ^ 6 < 1 :=
    pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hgeom : Summable (fun n : ℕ => (‖q‖ ^ 6) ^ n) :=
    summable_geometric_of_lt_one (pow_nonneg (norm_nonneg q) 6) hq6
  have hmajor : Summable (fun n : ℕ =>
      ((1 / c) * ‖q‖ ^ r) * (‖q‖ ^ 6) ^ n) :=
    hgeom.mul_left ((1 / c) * ‖q‖ ^ r)
  apply hmajor.of_norm_bounded
  intro n
  have hexp : 2 ≤ 6 * n + r := by omega
  have hpowle : ‖q‖ ^ (6 * n + r) ≤ ‖q‖ ^ 2 :=
    pow_le_pow_of_le_one (norm_nonneg q) hq.le hexp
  have hdenLower : c ≤ ‖1 - q ^ (6 * n + r)‖ := by
    calc
      c ≤ 1 - ‖q ^ (6 * n + r)‖ := by
        dsimp [c]
        rw [norm_pow]
        exact sub_le_sub_left hpowle 1
      _ = ‖(1 : ℂ)‖ - ‖q ^ (6 * n + r)‖ := by simp
      _ ≤ ‖1 - q ^ (6 * n + r)‖ :=
        norm_sub_norm_le (1 : ℂ) (q ^ (6 * n + r))
  have hdenPos : 0 < ‖1 - q ^ (6 * n + r)‖ :=
    hc.trans_le hdenLower
  rw [lambertTerm, norm_div, norm_pow]
  calc
    ‖q‖ ^ (6 * n + r) / ‖1 - q ^ (6 * n + r)‖ ≤
        ‖q‖ ^ (6 * n + r) / c :=
      div_le_div_of_nonneg_left
        (pow_nonneg (norm_nonneg q) (6 * n + r)) hc hdenLower
    _ = ((1 / c) * ‖q‖ ^ r) * (‖q‖ ^ 6) ^ n := by
      rw [pow_add, ← pow_mul]
      ring

/-- Absolute convergence of the residue-class `2` Lambert series. -/
theorem lambertTwo_summable {q : ℂ} (hq : chapterDomain q) :
    Summable (lambertTerm q 2) :=
  lambertTerm_summable hq 2 (by omega)

/-- Absolute convergence of the residue-class `4` Lambert series. -/
theorem lambertFour_summable {q : ℂ} (hq : chapterDomain q) :
    Summable (lambertTerm q 4) :=
  lambertTerm_summable hq 4 (by omega)

/-! ## Logarithmic derivatives of the Jacobi products -/

/-- The first pair of base-`q^6` factors in the Jacobi numerator. -/
noncomputable def q6FirstProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a ^ 3 * q ^ 2) (q ^ 6) *
    qPochhammerInfinity (-(a⁻¹) ^ 3 * q ^ 4) (q ^ 6)

/-- The second pair of base-`q^6` factors in the Jacobi numerator. -/
noncomputable def q6SecondProduct (a q : ℂ) : ℂ :=
  qPochhammerInfinity (-a ^ 3 * q ^ 4) (q ^ 6) *
    qPochhammerInfinity (-(a⁻¹) ^ 3 * q ^ 2) (q ^ 6)

/-- The two Jacobi products after removing their common
`(q^6;q^6)_infinity` factor. -/
noncomputable def q6Core (a q : ℂ) : ℂ :=
  q6FirstProduct a q + a * q6SecondProduct a q

/-- Multiplying the generic logarithmic-derivative series by `q^2` gives
the residue-class-two Lambert series printed in Entry 3.4.3. -/
theorem qpowTwo_mul_logLambert (q : ℂ) :
    q ^ 2 *
        (∑' n : ℕ,
          Chapter01.QPochhammerLogDerivative.lambertTerm
            (q ^ 2) (q ^ 6) n) =
      lambertTwo q := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold Chapter01.QPochhammerLogDerivative.lambertTerm lambertTerm
  rw [← pow_mul]
  rw [← mul_div_assoc]
  have hpow : q ^ 2 * q ^ (6 * n) = q ^ (6 * n + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]

/-- Multiplying the generic logarithmic-derivative series by `q^4` gives
the residue-class-four Lambert series printed in Entry 3.4.3. -/
theorem qpowFour_mul_logLambert (q : ℂ) :
    q ^ 4 *
        (∑' n : ℕ,
          Chapter01.QPochhammerLogDerivative.lambertTerm
            (q ^ 4) (q ^ 6) n) =
      lambertFour q := by
  rw [← tsum_mul_left]
  apply tsum_congr
  intro n
  unfold Chapter01.QPochhammerLogDerivative.lambertTerm lambertTerm
  rw [← pow_mul]
  rw [← mul_div_assoc]
  have hpow : q ^ 4 * q ^ (6 * n) = q ^ (6 * n + 4) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]

/-- Derivative at `a=-1` of the first `q^2` factor in the Jacobi numerator. -/
theorem hasDerivAt_q6FirstTwo_neg_one {q : ℂ} (hq : chapterDomain q) :
    HasDerivAt
      (fun a : ℂ => qPochhammerInfinity (-a ^ 3 * q ^ 2) (q ^ 6))
      (3 * qPochhammerInfinity (q ^ 2) (q ^ 6) * lambertTwo q) (-1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hout :=
    Chapter01.QPochhammerLogDerivative.hasDerivAt_qPochhammerInfinity
      hq2 hq6
  have hin : HasDerivAt (fun a : ℂ => -a ^ 3 * q ^ 2)
      (-3 * q ^ 2) (-1) := by
    convert (((hasDerivAt_id (-1 : ℂ)).pow 3).neg.mul_const (q ^ 2))
      using 1 <;> (try rfl) <;> norm_num <;> ring
  have hval : -(-1 : ℂ) ^ 3 * q ^ 2 = q ^ 2 := by ring
  have hout' : HasDerivAt
      (fun w : ℂ => qPochhammerInfinity w (q ^ 6))
      (-qPochhammerInfinity (q ^ 2) (q ^ 6) *
        ∑' n : ℕ,
          Chapter01.QPochhammerLogDerivative.lambertTerm
            (q ^ 2) (q ^ 6) n)
      (-(-1 : ℂ) ^ 3 * q ^ 2) := by
    rw [hval]
    exact hout
  convert hout'.comp (-1) hin using 1 <;> (try rfl)
  rw [← qpowTwo_mul_logLambert]
  ring

/-- Derivative at `a=-1` of the inverse-parameter `q^4` factor in the first
Jacobi product. -/
theorem hasDerivAt_q6FirstFour_neg_one {q : ℂ} (hq : chapterDomain q) :
    HasDerivAt
      (fun a : ℂ => qPochhammerInfinity (-(a⁻¹) ^ 3 * q ^ 4) (q ^ 6))
      (-3 * qPochhammerInfinity (q ^ 4) (q ^ 6) * lambertFour q) (-1) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hout :=
    Chapter01.QPochhammerLogDerivative.hasDerivAt_qPochhammerInfinity
      hq4 hq6
  have hin : HasDerivAt (fun a : ℂ => -(a⁻¹) ^ 3 * q ^ 4)
      (3 * q ^ 4) (-1) := by
    convert (((((hasDerivAt_id (-1 : ℂ)).inv (by norm_num)).pow 3).neg).mul_const
      (q ^ 4)) using 1 <;> (try rfl) <;> norm_num <;> ring
  have hval : -((-1 : ℂ)⁻¹) ^ 3 * q ^ 4 = q ^ 4 := by norm_num
  have hout' : HasDerivAt
      (fun w : ℂ => qPochhammerInfinity w (q ^ 6))
      (-qPochhammerInfinity (q ^ 4) (q ^ 6) *
        ∑' n : ℕ,
          Chapter01.QPochhammerLogDerivative.lambertTerm
            (q ^ 4) (q ^ 6) n)
      (-((-1 : ℂ)⁻¹) ^ 3 * q ^ 4) := by
    rw [hval]
    exact hout
  convert hout'.comp (-1) hin using 1 <;> (try rfl)
  rw [← qpowFour_mul_logLambert]
  ring

/-- Derivative of the first two-factor Jacobi product at the removable
parameter. -/
theorem hasDerivAt_q6FirstProduct_neg_one {q : ℂ} (hq : chapterDomain q) :
    HasDerivAt (fun a : ℂ => q6FirstProduct a q)
      (3 * (qPochhammerInfinity (q ^ 2) (q ^ 6) *
          qPochhammerInfinity (q ^ 4) (q ^ 6)) *
        (lambertTwo q - lambertFour q)) (-1) := by
  have h := (hasDerivAt_q6FirstTwo_neg_one hq).mul
    (hasDerivAt_q6FirstFour_neg_one hq)
  first | exact h.congr_deriv (by ring) | (have hsimpa_aux := h.congr_deriv (by ring); simp [q6FirstProduct] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h.congr_deriv (by ring); simp [q6FirstProduct] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta q6FirstProduct; simpa [q6FirstProduct] using h.congr_deriv (by ring)) | simpa [q6FirstProduct] using h.congr_deriv (by ring)

/-- Derivative at `a=-1` of the first `q^4` factor in the second Jacobi
product. -/
theorem hasDerivAt_q6SecondFour_neg_one {q : ℂ} (hq : chapterDomain q) :
    HasDerivAt
      (fun a : ℂ => qPochhammerInfinity (-a ^ 3 * q ^ 4) (q ^ 6))
      (3 * qPochhammerInfinity (q ^ 4) (q ^ 6) * lambertFour q) (-1) := by
  have hq4 : ‖q ^ 4‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hout :=
    Chapter01.QPochhammerLogDerivative.hasDerivAt_qPochhammerInfinity
      hq4 hq6
  have hin : HasDerivAt (fun a : ℂ => -a ^ 3 * q ^ 4)
      (-3 * q ^ 4) (-1) := by
    convert (((hasDerivAt_id (-1 : ℂ)).pow 3).neg.mul_const (q ^ 4))
      using 1 <;> (try rfl) <;> norm_num <;> ring
  have hval : -(-1 : ℂ) ^ 3 * q ^ 4 = q ^ 4 := by ring
  have hout' : HasDerivAt
      (fun w : ℂ => qPochhammerInfinity w (q ^ 6))
      (-qPochhammerInfinity (q ^ 4) (q ^ 6) *
        ∑' n : ℕ,
          Chapter01.QPochhammerLogDerivative.lambertTerm
            (q ^ 4) (q ^ 6) n)
      (-(-1 : ℂ) ^ 3 * q ^ 4) := by
    rw [hval]
    exact hout
  convert hout'.comp (-1) hin using 1 <;> (try rfl)
  rw [← qpowFour_mul_logLambert]
  ring

/-- Derivative at `a=-1` of the inverse-parameter `q^2` factor in the second
Jacobi product. -/
theorem hasDerivAt_q6SecondTwo_neg_one {q : ℂ} (hq : chapterDomain q) :
    HasDerivAt
      (fun a : ℂ => qPochhammerInfinity (-(a⁻¹) ^ 3 * q ^ 2) (q ^ 6))
      (-3 * qPochhammerInfinity (q ^ 2) (q ^ 6) * lambertTwo q) (-1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hout :=
    Chapter01.QPochhammerLogDerivative.hasDerivAt_qPochhammerInfinity
      hq2 hq6
  have hin : HasDerivAt (fun a : ℂ => -(a⁻¹) ^ 3 * q ^ 2)
      (3 * q ^ 2) (-1) := by
    convert (((((hasDerivAt_id (-1 : ℂ)).inv (by norm_num)).pow 3).neg).mul_const
      (q ^ 2)) using 1 <;> (try rfl) <;> norm_num <;> ring
  have hval : -((-1 : ℂ)⁻¹) ^ 3 * q ^ 2 = q ^ 2 := by norm_num
  have hout' : HasDerivAt
      (fun w : ℂ => qPochhammerInfinity w (q ^ 6))
      (-qPochhammerInfinity (q ^ 2) (q ^ 6) *
        ∑' n : ℕ,
          Chapter01.QPochhammerLogDerivative.lambertTerm
            (q ^ 2) (q ^ 6) n)
      (-((-1 : ℂ)⁻¹) ^ 3 * q ^ 2) := by
    rw [hval]
    exact hout
  convert hout'.comp (-1) hin using 1 <;> (try rfl)
  rw [← qpowTwo_mul_logLambert]
  ring

/-- Derivative of the second two-factor Jacobi product at the removable
parameter. -/
theorem hasDerivAt_q6SecondProduct_neg_one {q : ℂ} (hq : chapterDomain q) :
    HasDerivAt (fun a : ℂ => q6SecondProduct a q)
      (-3 * (qPochhammerInfinity (q ^ 2) (q ^ 6) *
          qPochhammerInfinity (q ^ 4) (q ^ 6)) *
        (lambertTwo q - lambertFour q)) (-1) := by
  have h := (hasDerivAt_q6SecondFour_neg_one hq).mul
    (hasDerivAt_q6SecondTwo_neg_one hq)
  first | exact h.congr_deriv (by ring) | (have hsimpa_aux := h.congr_deriv (by ring); simp [q6SecondProduct] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h.congr_deriv (by ring); simp [q6SecondProduct] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta q6SecondProduct; simpa [q6SecondProduct] using h.congr_deriv (by ring)) | simpa [q6SecondProduct] using h.congr_deriv (by ring)

/-- The derivative of the two-product Jacobi core is the product prefactor
times the exact Lambert bracket printed in (3.4.6). -/
theorem hasDerivAt_q6Core_neg_one {q : ℂ} (hq : chapterDomain q) :
    HasDerivAt (fun a : ℂ => q6Core a q)
      ((qPochhammerInfinity (q ^ 2) (q ^ 6) *
          qPochhammerInfinity (q ^ 4) (q ^ 6)) *
        lambertCombination q) (-1) := by
  have hfirst := hasDerivAt_q6FirstProduct_neg_one hq
  have hsecond := ((hasDerivAt_id (-1 : ℂ)).mul
    (hasDerivAt_q6SecondProduct_neg_one hq))
  have h := hfirst.add hsecond
  have hsecondValue : q6SecondProduct (-1) q =
      qPochhammerInfinity (q ^ 2) (q ^ 6) *
        qPochhammerInfinity (q ^ 4) (q ^ 6) := by
    norm_num [q6SecondProduct]
    ring
  convert h using 1 <;> (try rfl)
  rw [hsecondValue]
  unfold lambertCombination
  norm_num
  ring

/-- Splitting `(q^2;q^2)_infinity` into its three residue classes supplies
the common product which accompanies the Jacobi-core derivative. -/
theorem qPochhammerInfinity_even_mod_three {q : ℂ}
    (hq : chapterDomain q) :
    qPochhammerInfinity (q ^ 2) (q ^ 2) =
      qPochhammerInfinity (q ^ 2) (q ^ 6) *
        qPochhammerInfinity (q ^ 4) (q ^ 6) *
          qPochhammerInfinity (q ^ 6) (q ^ 6) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  convert Entry_3_3_4.qPochhammerInfinity_mod_three (q ^ 2) hq2 using 1 <;> (try rfl) <;>
    ring

/-- Jacobi's product formula extracts the common `(q^6;q^6)_infinity`
factor from the theta combination in Entry 3.4.1. -/
theorem thetaCombination_eq_q6Product_mul_core
    {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0)
    (hq : chapterDomain q) :
    Entry_3_4_1.thetaCombination a q =
      qPochhammerInfinity (q ^ 6) (q ^ 6) * q6Core a q := by
  have hq6 : ‖q ^ 6‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hx2 : a ^ 3 * q ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 2 hq0)
  have hy4 : a⁻¹ ^ 3 * q ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (inv_ne_zero ha)) (pow_ne_zero 4 hq0)
  have hx4 : a ^ 3 * q ^ 4 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 ha) (pow_ne_zero 4 hq0)
  have hy2 : a⁻¹ ^ 3 * q ^ 2 ≠ 0 :=
    mul_ne_zero (pow_ne_zero 3 (inv_ne_zero ha)) (pow_ne_zero 2 hq0)
  have hprod₁ : (a ^ 3 * q ^ 2) * (a⁻¹ ^ 3 * q ^ 4) = q ^ 6 := by
    field_simp [ha]
  have hprod₂ : (a ^ 3 * q ^ 4) * (a⁻¹ ^ 3 * q ^ 2) = q ^ 6 := by
    field_simp [ha]
  have htheta₁ := ramanujanTheta_eq_thetaProduct
    (a ^ 3 * q ^ 2) (a⁻¹ ^ 3 * q ^ 4) hx2 hy4 (by
      rw [hprod₁]
      exact hq6)
  have htheta₂ := ramanujanTheta_eq_thetaProduct
    (a ^ 3 * q ^ 4) (a⁻¹ ^ 3 * q ^ 2) hx4 hy2 (by
      rw [hprod₂]
      exact hq6)
  unfold Entry_3_4_1.thetaCombination
  rw [htheta₁, htheta₂]
  unfold ramanujanThetaProduct q6Core q6FirstProduct q6SecondProduct
  rw [hprod₁, hprod₂]
  ring

/-! ## A regular sequence approaching the removable parameter -/

/-- Reflecting the radial sequence used for the `a=1` endpoint gives
regular parameters approaching `a=-1` through the same annulus. -/
noncomputable def negativeSpecialParameter (q : ℂ) (N : ℕ) : ℂ :=
  -Entry_3_4_1.specialParameter q N

/-- The reflected radial sequence converges to `-1`. -/
theorem tendsto_negativeSpecialParameter (q : ℂ) :
    Tendsto (negativeSpecialParameter q) Filter.atTop (nhds (-1)) := by
  have hneg : ContinuousAt (fun z : ℂ => -z) 1 := continuousAt_id.neg
  have h := hneg.tendsto.comp (Entry_3_4_1.tendsto_specialParameter q)
  first | exact h | (have hsimpa_aux := h; simp [negativeSpecialParameter] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := h; simp [negativeSpecialParameter] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta negativeSpecialParameter; simpa [negativeSpecialParameter] using h) | simpa [negativeSpecialParameter] using h

/-- Every reflected radial parameter lies outside the inner `q`-circle. -/
theorem norm_lt_negativeSpecialParameter {q : ℂ}
    (hq : chapterDomain q) (N : ℕ) :
    ‖q‖ < ‖negativeSpecialParameter q N‖ := by
  simpa [negativeSpecialParameter] using
    Entry_3_4_1.norm_lt_specialParameter hq N

/-- Every reflected radial parameter lies inside the unit circle. -/
theorem negativeSpecialParameter_norm_lt_one {q : ℂ}
    (hq : chapterDomain q) (N : ℕ) :
    ‖negativeSpecialParameter q N‖ < 1 := by
  simpa [negativeSpecialParameter] using
    Entry_3_4_1.specialParameter_norm_lt_one hq N

/-- No reflected radial parameter is either endpoint `1` or `-1`. -/
theorem negativeSpecialParameter_ne_endpoints {q : ℂ}
    (hq : chapterDomain q) (N : ℕ) :
    negativeSpecialParameter q N ≠ 1 ∧
      negativeSpecialParameter q N ≠ -1 := by
  constructor
  · intro h
    have hn := congrArg norm h
    exact (ne_of_lt (negativeSpecialParameter_norm_lt_one hq N))
      (by simpa using hn)
  · simpa [negativeSpecialParameter] using
      Entry_3_4_1.specialParameter_ne_one hq N

/-- Bailey's exact limit identity holds at every member of the reflected
radial sequence. -/
theorem baileyLimitStatement_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) (N : ℕ) :
    Entry_3_4_1.baileyLimitStatement
      (negativeSpecialParameter q N) q := by
  have hqa := norm_lt_negativeSpecialParameter hq N
  have ha := negativeSpecialParameter_norm_lt_one hq N
  have hsource : Entry_3_4_1.sourceDomain
      (negativeSpecialParameter q N) q :=
    ⟨hq, norm_ne_zero_iff.mp
      (ne_of_gt ((norm_nonneg q).trans_lt hqa))⟩
  have hden := Entry_3_4_1.denominatorAdmissible_of_norm_between
    hq0 hqa ha
  have hbailey := Entry_3_4_1.baileyProductAdmissible_of_norm_between
    hqa ha
  exact Entry_3_4_1.baileyLimitStatement_of_finiteWatson
    hsource hq0 (negativeSpecialParameter_ne_endpoints hq N).1
    hden hbailey

/-- Both two-factor products agree at `a=-1`, so the Jacobi core has the
simple zero required by the source's l'Hospital step. -/
@[simp] theorem q6Core_neg_one (q : ℂ) : q6Core (-1) q = 0 := by
  norm_num [q6Core, q6FirstProduct, q6SecondProduct]
  ring

/-- The quotient of the Jacobi core by `1+a` tends to its derivative at the
removable point along the reflected radial sequence. -/
theorem tendsto_q6Core_div_one_add_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ =>
        q6Core (negativeSpecialParameter q N) q /
          (1 + negativeSpecialParameter q N))
      Filter.atTop
      (nhds ((qPochhammerInfinity (q ^ 2) (q ^ 6) *
          qPochhammerInfinity (q ^ 4) (q ^ 6)) *
        lambertCombination q)) := by
  have hwithin : Tendsto (negativeSpecialParameter q) Filter.atTop
      (𝓝[≠] (-1)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨tendsto_negativeSpecialParameter q, ?_⟩
    exact Eventually.of_forall fun N => by
      simpa only [Set.mem_compl_iff, Set.mem_singleton_iff] using
        (negativeSpecialParameter_ne_endpoints hq N).2
  have hslope := (hasDerivAt_q6Core_neg_one hq).tendsto_slope.comp hwithin
  apply hslope.congr'
  filter_upwards with N
  have hne : 1 + negativeSpecialParameter q N ≠ 0 := by
    intro hzero
    apply (negativeSpecialParameter_ne_endpoints hq N).2
    linear_combination hzero
  have hne' : negativeSpecialParameter q N + 1 ≠ 0 := by
    simpa [add_comm] using hne
  change slope (fun a : ℂ => q6Core a q) (-1)
      (negativeSpecialParameter q N) =
    q6Core (negativeSpecialParameter q N) q /
      (1 + negativeSpecialParameter q N)
  rw [slope_def_field, q6Core_neg_one]
  simp only [sub_zero, neg_neg]
  field_simp [hne, hne']
  ring

/-! ## The regular part of Bailey's singular prefactor -/

/-- Bailey's product prefactor with the single vanishing factor `1+a`
removed.  This function is regular at `a=-1`. -/
noncomputable def regularBaileyPrefactor (a q : ℂ) : ℂ :=
  qPochhammerInfinity (q / a) (q ^ 2) *
      qPochhammerInfinity (q ^ 2 / a) (q ^ 2) *
      qPochhammerInfinity (-a * q) (q ^ 2) /
    (qPochhammerInfinity (a ^ 2 * q ^ 2) (q ^ 2) *
      qPochhammerInfinity (q ^ 2 / a ^ 2) (q ^ 2) *
      qPochhammerInfinity q (q ^ 2))

/-- The regular Bailey prefactor is continuous at the removable endpoint. -/
theorem continuousAt_regularBaileyPrefactor_neg_one
    {q : ℂ} (hq : chapterDomain q) :
    ContinuousAt (fun a : ℂ => regularBaileyPrefactor a q) (-1) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have h₁ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => q / a) (Q := q ^ 2) (x := -1)
      (by fun_prop (disch := norm_num)) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2
  have h₂ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => q ^ 2 / a) (Q := q ^ 2) (x := -1)
      (by fun_prop (disch := norm_num)) (by simpa using hq2) hq2
  have h₃ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => -a * q) (Q := q ^ 2) (x := -1)
      (by fun_prop) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2
  have h₄ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => a ^ 2 * q ^ 2) (Q := q ^ 2) (x := -1)
      (by fun_prop) (by simpa using hq2) hq2
  have h₅ :=
    Chapter01.QPochhammerLogDerivative.continuousAt_qPochhammerInfinity_comp
      (f := fun a : ℂ => q ^ 2 / a ^ 2) (Q := q ^ 2) (x := -1)
      (by fun_prop (disch := norm_num)) (by simpa using hq2) hq2
  have h₆ : ContinuousAt
      (fun _a : ℂ => qPochhammerInfinity q (q ^ 2)) (-1) :=
    continuousAt_const
  have hEven : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 2) hq2 hq2
  have hOdd : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hden :
      qPochhammerInfinity ((-1 : ℂ) ^ 2 * q ^ 2) (q ^ 2) *
          qPochhammerInfinity (q ^ 2 / (-1 : ℂ) ^ 2) (q ^ 2) *
          qPochhammerInfinity q (q ^ 2) ≠ 0 := by
    norm_num
    exact ⟨hEven, hOdd⟩
  exact ((h₁.mul h₂).mul h₃).div ((h₄.mul h₅).mul h₆) hden

/-- The regular prefactor evaluated at `a=-1`, multiplied by the residue
product supplied by the Jacobi derivative, is the coefficient printed in
Entry 3.4.3. -/
theorem regularBaileyPrefactor_neg_one_mul_evenProduct
    {q : ℂ} (hq : chapterDomain q) :
    regularBaileyPrefactor (-1) q *
        qPochhammerInfinity (q ^ 2) (q ^ 2) = sourceCoefficient q := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  have hOdd : qPochhammerInfinity q (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one q (q ^ 2) hq hq2
  have hEven : qPochhammerInfinity (q ^ 2) (q ^ 2) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one (q ^ 2) (q ^ 2) hq2 hq2
  have hPhi : Chapter01.Entry_1_4_9.phiNeg (q ^ 2) ≠ 0 :=
    Chapter01.Entry_1_7_13.phiNeg_ne_zero (q ^ 2) hq2
  have hPhiMul :=
    Chapter01.Entry_1_4_9.phiNeg_mul_neg_product (q ^ 2) hq2
  unfold regularBaileyPrefactor sourceCoefficient
  norm_num
  field_simp [hOdd, hEven, hPhi]
  calc
    qPochhammerInfinity (-q) (q ^ 2) *
          qPochhammerInfinity (-q ^ 2) (q ^ 2) *
          Chapter01.Entry_1_4_9.phiNeg (q ^ 2) =
        qPochhammerInfinity (-q) (q ^ 2) *
          (Chapter01.Entry_1_4_9.phiNeg (q ^ 2) *
            qPochhammerInfinity (-q ^ 2) (q ^ 2)) := by ring
    _ = qPochhammerInfinity (-q) (q ^ 2) *
        qPochhammerInfinity (q ^ 2) (q ^ 2) := by rw [hPhiMul]

/-- The regular prefactor converges along the reflected radial sequence. -/
theorem tendsto_regularBaileyPrefactor_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => regularBaileyPrefactor
        (negativeSpecialParameter q N) q)
      atTop (nhds (regularBaileyPrefactor (-1) q)) := by
  exact (continuousAt_regularBaileyPrefactor_neg_one hq).tendsto.comp
    (tendsto_negativeSpecialParameter q)

/-- Away from the removable point, the singular Bailey product times its
theta numerator is the regular prefactor times the Jacobi-core quotient. -/
theorem baileyPrefactor_mul_thetaCombination_eq_regular_core
    {a q : ℂ} (ha : a ≠ 0) (hq0 : q ≠ 0) (hq : chapterDomain q) :
    Entry_3_4_1.baileyPrefactor a q *
        Entry_3_4_1.thetaCombination a q =
      regularBaileyPrefactor a q *
        (qPochhammerInfinity (q ^ 6) (q ^ 6) *
          (q6Core a q / (1 + a))) := by
  rw [thetaCombination_eq_q6Product_mul_core ha hq0 hq]
  unfold Entry_3_4_1.baileyPrefactor regularBaileyPrefactor
  ring

/-- The complete right side of Bailey's identity has the source's removable
endpoint value along the reflected radial sequence. -/
theorem tendsto_baileyRight_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) (hq0 : q ≠ 0) :
    Tendsto
      (fun N : ℕ =>
        Entry_3_4_1.baileyPrefactor (negativeSpecialParameter q N) q *
          Entry_3_4_1.baileyThetaSeries
            (negativeSpecialParameter q N) q)
      atTop (nhds (sourceCoefficient q * lambertCombination q)) := by
  have hregular := tendsto_regularBaileyPrefactor_negativeSpecialParameter hq
  have hcore := tendsto_q6Core_div_one_add_negativeSpecialParameter hq
  have hq6const : Tendsto
      (fun _N : ℕ => qPochhammerInfinity (q ^ 6) (q ^ 6))
      atTop (nhds (qPochhammerInfinity (q ^ 6) (q ^ 6))) :=
    tendsto_const_nhds
  have hproduct := hregular.mul (hq6const.mul hcore)
  have hlimit :
      regularBaileyPrefactor (-1) q *
          (qPochhammerInfinity (q ^ 6) (q ^ 6) *
            ((qPochhammerInfinity (q ^ 2) (q ^ 6) *
                qPochhammerInfinity (q ^ 4) (q ^ 6)) *
              lambertCombination q)) =
        sourceCoefficient q * lambertCombination q := by
    calc
      regularBaileyPrefactor (-1) q *
            (qPochhammerInfinity (q ^ 6) (q ^ 6) *
              ((qPochhammerInfinity (q ^ 2) (q ^ 6) *
                  qPochhammerInfinity (q ^ 4) (q ^ 6)) *
                lambertCombination q)) =
          (regularBaileyPrefactor (-1) q *
            (qPochhammerInfinity (q ^ 2) (q ^ 6) *
              qPochhammerInfinity (q ^ 4) (q ^ 6) *
              qPochhammerInfinity (q ^ 6) (q ^ 6))) *
            lambertCombination q := by ring
      _ = (regularBaileyPrefactor (-1) q *
            qPochhammerInfinity (q ^ 2) (q ^ 2)) *
          lambertCombination q := by
        rw [qPochhammerInfinity_even_mod_three hq]
      _ = sourceCoefficient q * lambertCombination q := by
        rw [regularBaileyPrefactor_neg_one_mul_evenProduct hq]
  rw [← hlimit]
  apply hproduct.congr'
  filter_upwards with N
  have hqa := norm_lt_negativeSpecialParameter hq N
  have ha0 : negativeSpecialParameter q N ≠ 0 :=
    norm_ne_zero_iff.mp (ne_of_gt ((norm_nonneg q).trans_lt hqa))
  have hsource : Entry_3_4_1.sourceDomain
      (negativeSpecialParameter q N) q := ⟨hq, ha0⟩
  rw [Entry_3_4_1.baileyThetaSeries_eq_thetaCombination hsource]
  exact (baileyPrefactor_mul_thetaCombination_eq_regular_core
    ha0 hq0 hq).symm

/-! ## Dominated convergence of the two source series -/

/-- A positive real q-Pochhammer with extremal parameter gives a
factorwise lower bound for every product whose parameter lies in the same
disk. -/
theorem real_minorant_le_norm_finiteQPoch
    (z Q : ℂ) (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hQ : ‖Q‖ < 1) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖Upstream.finiteQPoch ((R : ℝ) : ℂ)
        (((‖Q‖ : ℝ) : ℂ)) n‖ ≤
      ‖Upstream.finiteQPoch z Q n‖ := by
  induction n with
  | zero => simp [Upstream.finiteQPoch]
  | succ n ih =>
      have hQpow : ‖Q‖ ^ n ≤ 1 :=
        pow_le_one₀ (norm_nonneg Q) hQ.le
      have hRpow : 0 ≤ R * ‖Q‖ ^ n :=
        mul_nonneg hR0 (pow_nonneg (norm_nonneg Q) n)
      have hRpowlt : R * ‖Q‖ ^ n < 1 := by
        calc
          R * ‖Q‖ ^ n ≤ R * 1 :=
            mul_le_mul_of_nonneg_left hQpow hR0
          _ < 1 := by simpa using hR1
      have hfixed :
          ‖1 - (((R : ℝ) : ℂ)) * (((‖Q‖ : ℝ) : ℂ)) ^ n‖ =
            1 - R * ‖Q‖ ^ n := by
        rw [show
          1 - (((R : ℝ) : ℂ)) * (((‖Q‖ : ℝ) : ℂ)) ^ n =
            (((1 - R * ‖Q‖ ^ n : ℝ) : ℂ)) by
              push_cast
              ring]
        rw [Complex.norm_real, Real.norm_of_nonneg]
        exact sub_nonneg.mpr hRpowlt.le
      have hparameter : ‖z * Q ^ n‖ ≤ R * ‖Q‖ ^ n := by
        rw [norm_mul, norm_pow]
        exact mul_le_mul_of_nonneg_right hz
          (pow_nonneg (norm_nonneg Q) n)
      have hfactor :
          ‖1 - (((R : ℝ) : ℂ)) * (((‖Q‖ : ℝ) : ℂ)) ^ n‖ ≤
            ‖1 - z * Q ^ n‖ := by
        rw [hfixed]
        calc
          1 - R * ‖Q‖ ^ n ≤ 1 - ‖z * Q ^ n‖ := by linarith
          _ ≤ ‖1 - z * Q ^ n‖ := by
            simpa using norm_sub_norm_le (1 : ℂ) (z * Q ^ n)
      rw [Upstream.finiteQPoch_succ, Upstream.finiteQPoch_succ,
        norm_mul, norm_mul]
      exact mul_le_mul ih hfactor (norm_nonneg _) (norm_nonneg _)

/-- Taking inverses reverses the preceding positive lower bound.  The
right side is a fixed convergent finite-product sequence and hence admits a
uniform bound in the truncation length. -/
theorem norm_inv_finiteQPoch_le_real_minorant
    (z Q : ℂ) (R : ℝ) (hR0 : 0 ≤ R) (hR1 : R < 1)
    (hQ : ‖Q‖ < 1) (hz : ‖z‖ ≤ R) (n : ℕ) :
    ‖(Upstream.finiteQPoch z Q n)⁻¹‖ ≤
      ‖(Upstream.finiteQPoch ((R : ℝ) : ℂ)
        (((‖Q‖ : ℝ) : ℂ)) n)⁻¹‖ := by
  have hbase : ‖(((‖Q‖ : ℝ) : ℂ))‖ < 1 := by
    simpa [Complex.norm_real] using hQ
  have hparam : ‖(((R : ℝ) : ℂ))‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hR0] using hR1
  have hne := finiteQPoch_ne_zero_of_norm_lt_one
    (((R : ℝ) : ℂ)) (((‖Q‖ : ℝ) : ℂ)) hparam hbase n
  rw [norm_inv, norm_inv]
  exact inv_anti₀ (norm_pos_iff.mpr hne)
    (real_minorant_le_norm_finiteQPoch z Q R hR0 hR1 hQ hz n)

/-- Each first-series summand is continuous along the reflected radial
sequence. -/
theorem tendsto_entry341_firstTerm_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) (n : ℕ) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.firstTerm
        (negativeSpecialParameter q N) q n)
      atTop (nhds (Entry_3_4_1.firstTerm (-1) q n)) := by
  have ha := tendsto_negativeSpecialParameter q
  have hnumParameter : Tendsto
      (fun N : ℕ => -negativeSpecialParameter q N * q)
      atTop (nhds q) := by
    convert ha.neg.mul_const q using 1 <;> (try rfl) <;> ring
  have hdenParameter : Tendsto
      (fun N : ℕ => negativeSpecialParameter q N * q)
      atTop (nhds (-q)) := by
    convert ha.mul_const q using 1 <;> (try rfl) <;> ring
  have hnum := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q ^ 2) hnumParameter n
  have hden := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q) hdenParameter (2 * n)
  have hden0 : Upstream.finiteQPoch (-q) q (2 * n) ≠ 0 :=
    (chapterDomain_denominatorAdmissible hq).1 n
  have hpow := ha.pow n
  simpa [Entry_3_4_1.firstTerm] using
    ((hnum.div hden hden0).mul hpow).mul_const (q ^ (n ^ 2))

/-- Each second-series summand is continuous along the reflected radial
sequence. -/
theorem tendsto_entry341_secondTerm_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) (m : ℕ) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.secondTerm
        (negativeSpecialParameter q N) q m)
      atTop (nhds (Entry_3_4_1.secondTerm (-1) q m)) := by
  have ha := tendsto_negativeSpecialParameter q
  have ha0 : (-1 : ℂ) ≠ 0 := by norm_num
  have hinv := ha.inv₀ ha0
  have hnumParameter : Tendsto
      (fun N : ℕ => 1 / negativeSpecialParameter q N)
      atTop (nhds (-1)) := by
    simpa [div_eq_mul_inv] using hinv
  have hdenParameter : Tendsto
      (fun N : ℕ => -q / negativeSpecialParameter q N)
      atTop (nhds q) := by
    convert hinv.const_mul (-q) using 1 <;> (try rfl) <;> ring
  have hnum := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q) hnumParameter (2 * (m + 1))
  have hden := Chapter01.Entry_1_7_4.tendsto_finiteQPoch_parameter
    (Q := q ^ 2) hdenParameter (m + 1)
  have hden0 : Upstream.finiteQPoch q (q ^ 2) (m + 1) ≠ 0 :=
    (chapterDomain_denominatorAdmissible hq).2.1 m
  simpa [Entry_3_4_1.secondTerm] using
    (hnum.div hden hden0).mul_const (q ^ (m + 1))

/-- Tannery's theorem passes the reflected radial limit through the first
unilateral series. -/
theorem tendsto_entry341_firstSeries_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.firstSeries
        (negativeSpecialParameter q N) q)
      atTop (nhds (Entry_3_4_1.firstSeries (-1) q)) := by
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound
      (-q) (q ^ 2) 1 hq2
  have hC₁0 : 0 ≤ C₁ :=
    (Chapter01.Entry_1_7_1.pochDiskMajorant_nonneg
      (-q) (q ^ 2) 1 0).trans (hC₁ 0)
  have hrealBase : ‖(((‖q‖ : ℝ) : ℂ))‖ < 1 := by
    first | exact hq | (have hsimpa_aux := hq; simp [Complex.norm_real, chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [Complex.norm_real, chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Complex.norm_real; simpa [Complex.norm_real, chapterDomain] using hq) | (delta chapterDomain; simpa [Complex.norm_real, chapterDomain] using hq) | simpa [Complex.norm_real, chapterDomain] using hq
  have hrealParam : ‖(((‖q‖ : ℝ) : ℂ))‖ < 1 := hrealBase
  have hrealInf : qPochhammerInfinity
      (((‖q‖ : ℝ) : ℂ)) (((‖q‖ : ℝ) : ℂ)) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hrealParam hrealBase
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (((‖q‖ : ℝ) : ℂ)) (((‖q‖ : ℝ) : ℂ)) hrealBase hrealInf
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (Upstream.finiteQPoch (((‖q‖ : ℝ) : ℂ))
        (((‖q‖ : ℝ) : ℂ)) 0)⁻¹).trans (hC₂ 0)
  have hbound : Summable
      (fun n : ℕ => (C₁ * C₂) *
        ‖thetaNatTerm (-q) (q ^ 2) n‖) :=
    (summable_thetaNatTerm (-q) (q ^ 2) hq2).norm.mul_left (C₁ * C₂)
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ n : ℕ,
      ‖Entry_3_4_1.firstTerm (negativeSpecialParameter q N) q n‖ ≤
        (C₁ * C₂) * ‖thetaNatTerm (-q) (q ^ 2) n‖ := by
    apply Eventually.of_forall
    intro N n
    have ha := negativeSpecialParameter_norm_lt_one hq N
    have hnum :
        ‖Upstream.finiteQPoch
          (-negativeSpecialParameter q N * q) (q ^ 2) n‖ ≤ C₁ := by
      calc
        ‖Upstream.finiteQPoch
            (-negativeSpecialParameter q N * q) (q ^ 2) n‖ =
            ‖Upstream.finiteQPoch
              (negativeSpecialParameter q N * (-q)) (q ^ 2) n‖ := by ring
        _ ≤ Chapter01.Entry_1_7_1.pochDiskMajorant
              (-q) (q ^ 2) 1 n :=
          Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
            (-q) (q ^ 2) (negativeSpecialParameter q N) 1
              (by norm_num) ha.le n
        _ ≤ C₁ := hC₁ n
    have hdenParameter :
        ‖negativeSpecialParameter q N * q‖ ≤ ‖q‖ := by
      rw [norm_mul]
      simpa using mul_le_mul_of_nonneg_right ha.le (norm_nonneg q)
    have hden :
        ‖(Upstream.finiteQPoch
          (negativeSpecialParameter q N * q) q (2 * n))⁻¹‖ ≤ C₂ :=
      (norm_inv_finiteQPoch_le_real_minorant
        (negativeSpecialParameter q N * q) q ‖q‖
        (norm_nonneg q) hq hq hdenParameter (2 * n)).trans (hC₂ (2 * n))
    have hapow : ‖negativeSpecialParameter q N‖ ^ n ≤ 1 :=
      pow_le_one₀ (norm_nonneg _) ha.le
    have hweight : ‖q‖ ^ (n ^ 2) =
        ‖thetaNatTerm (-q) (q ^ 2) n‖ := by
      simpa only [norm_mul, norm_pow, norm_neg, norm_one, one_mul,
        one_pow, neg_one_mul] using
        congrArg norm (Entry_3_4_1.quadraticWeight_eq_thetaNatTerm
          (-1) q n)
    rw [Entry_3_4_1.firstTerm, div_eq_mul_inv, norm_mul, norm_mul, norm_mul,
      norm_pow, norm_pow]
    calc
      ‖Upstream.finiteQPoch
            (-negativeSpecialParameter q N * q) (q ^ 2) n‖ *
          ‖(Upstream.finiteQPoch
            (negativeSpecialParameter q N * q) q (2 * n))⁻¹‖ *
          ‖negativeSpecialParameter q N‖ ^ n * ‖q‖ ^ (n ^ 2) ≤
        C₁ * C₂ * 1 * ‖q‖ ^ (n ^ 2) := by gcongr
      _ = (C₁ * C₂) * ‖thetaNatTerm (-q) (q ^ 2) n‖ := by
        rw [← hweight]
        ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_entry341_firstTerm_negativeSpecialParameter hq) hdominated
  simpa [Entry_3_4_1.firstSeries] using ht

/-- A fixed radius strictly between `‖q‖` and one. -/
noncomputable def negativeSpecialParameterLowerRadius (q : ℂ) : ℝ :=
  (1 + ‖q‖) / 2

theorem negativeSpecialParameterLowerRadius_pos (q : ℂ) :
    0 < negativeSpecialParameterLowerRadius q := by
  unfold negativeSpecialParameterLowerRadius
  linarith [norm_nonneg q]

theorem norm_lt_negativeSpecialParameterLowerRadius
    {q : ℂ} (hq : chapterDomain q) :
    ‖q‖ < negativeSpecialParameterLowerRadius q := by
  unfold chapterDomain at hq
  unfold negativeSpecialParameterLowerRadius
  linarith

theorem negativeSpecialParameterLowerRadius_lt_one
    {q : ℂ} (hq : chapterDomain q) :
    negativeSpecialParameterLowerRadius q < 1 := by
  unfold chapterDomain at hq
  unfold negativeSpecialParameterLowerRadius
  linarith

/-- Every reflected radial parameter stays outside the fixed intermediate
circle. -/
theorem negativeSpecialParameterLowerRadius_le_norm
    {q : ℂ} (hq : chapterDomain q) (N : ℕ) :
    negativeSpecialParameterLowerRadius q ≤
      ‖negativeSpecialParameter q N‖ := by
  unfold chapterDomain at hq
  have hp : (1 / 2 : ℝ) ^ (N + 1) ≤ 1 / 2 := by
    rw [pow_succ]
    have hle : (1 / 2 : ℝ) ^ N ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hdelta : 0 ≤ (1 - ‖q‖) / 2 := by linarith
  have hprod := mul_le_mul_of_nonneg_left hp hdelta
  have hlower : negativeSpecialParameterLowerRadius q ≤
      1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1) := by
    unfold negativeSpecialParameterLowerRadius
    nlinarith
  have hnonneg : 0 ≤
      1 - ((1 - ‖q‖) / 2) * (1 / 2 : ℝ) ^ (N + 1) :=
    (negativeSpecialParameterLowerRadius_pos q).le.trans hlower
  rw [negativeSpecialParameter, norm_neg,
    Entry_3_4_1.specialParameter, Complex.norm_real,
    Real.norm_of_nonneg hnonneg]
  exact hlower

/-- Tannery's theorem passes the reflected radial limit through the second
unilateral series. -/
theorem tendsto_entry341_secondSeries_negativeSpecialParameter
    {q : ℂ} (hq : chapterDomain q) :
    Tendsto
      (fun N : ℕ => Entry_3_4_1.secondSeries
        (negativeSpecialParameter q N) q)
      atTop (nhds (Entry_3_4_1.secondSeries (-1) q)) := by
  let r₀ : ℝ := negativeSpecialParameterLowerRadius q
  let R : ℝ := 1 / r₀
  let ρ : ℝ := ‖q‖ / r₀
  have hr₀pos : 0 < r₀ := negativeSpecialParameterLowerRadius_pos q
  have hqr₀ : ‖q‖ < r₀ := norm_lt_negativeSpecialParameterLowerRadius hq
  have hR0 : 0 ≤ R := by dsimp [R]; positivity
  have hρ0 : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hρ1 : ρ < 1 := by
    dsimp [ρ]
    rw [div_lt_one hr₀pos]
    exact hqr₀
  have hq2 : ‖q ^ 2‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by norm_num)
  obtain ⟨C₁, hC₁⟩ :=
    Chapter01.Entry_1_7_1.exists_pochDiskMajorant_bound 1 q R hq
  have hC₁0 : 0 ≤ C₁ :=
    (Chapter01.Entry_1_7_1.pochDiskMajorant_nonneg 1 q R 0).trans (hC₁ 0)
  have hrealBase : ‖(((‖q ^ 2‖ : ℝ) : ℂ))‖ < 1 := by
    simpa [Complex.norm_real] using hq2
  have hrealParam : ‖(((ρ : ℝ) : ℂ))‖ < 1 := by
    simpa [Complex.norm_real, Real.norm_of_nonneg hρ0] using hρ1
  have hrealInf : qPochhammerInfinity
      (((ρ : ℝ) : ℂ)) (((‖q ^ 2‖ : ℝ) : ℂ)) ≠ 0 :=
    qPochhammerInfinity_ne_zero_of_norm_lt_one _ _ hrealParam hrealBase
  obtain ⟨C₂, hC₂⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (((ρ : ℝ) : ℂ)) (((‖q ^ 2‖ : ℝ) : ℂ)) hrealBase hrealInf
  have hC₂0 : 0 ≤ C₂ :=
    (norm_nonneg
      (Upstream.finiteQPoch (((ρ : ℝ) : ℂ))
        (((‖q ^ 2‖ : ℝ) : ℂ)) 0)⁻¹).trans (hC₂ 0)
  have hbound : Summable
      (fun m : ℕ => (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m) :=
    (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left
      (C₁ * C₂ * ‖q‖)
  have hdominated : ∀ᶠ N : ℕ in atTop, ∀ m : ℕ,
      ‖Entry_3_4_1.secondTerm (negativeSpecialParameter q N) q m‖ ≤
        (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m := by
    apply Eventually.of_forall
    intro N m
    have haLower : r₀ ≤ ‖negativeSpecialParameter q N‖ :=
      negativeSpecialParameterLowerRadius_le_norm hq N
    have ha0 : 0 < ‖negativeSpecialParameter q N‖ :=
      hr₀pos.trans_le haLower
    have hinvNorm : ‖1 / negativeSpecialParameter q N‖ ≤ R := by
      rw [norm_div, norm_one]
      exact one_div_le_one_div_of_le hr₀pos haLower
    have hnum :
        ‖Upstream.finiteQPoch
          (1 / negativeSpecialParameter q N) q (2 * (m + 1))‖ ≤ C₁ := by
      calc
        ‖Upstream.finiteQPoch
            (1 / negativeSpecialParameter q N) q (2 * (m + 1))‖ =
            ‖Upstream.finiteQPoch
              ((1 / negativeSpecialParameter q N) * 1) q
                (2 * (m + 1))‖ := by simp
        _ ≤ Chapter01.Entry_1_7_1.pochDiskMajorant
              1 q R (2 * (m + 1)) :=
          Chapter01.Entry_1_7_1.norm_finiteQPoch_le_pochDiskMajorant
            1 q (1 / negativeSpecialParameter q N) R hR0 hinvNorm
              (2 * (m + 1))
        _ ≤ C₁ := hC₁ (2 * (m + 1))
    have hdenParameter :
        ‖-q / negativeSpecialParameter q N‖ ≤ ρ := by
      rw [norm_div, norm_neg]
      exact div_le_div_of_nonneg_left (norm_nonneg q) hr₀pos haLower
    have hden :
        ‖(Upstream.finiteQPoch
          (-q / negativeSpecialParameter q N) (q ^ 2) (m + 1))⁻¹‖ ≤ C₂ :=
      (norm_inv_finiteQPoch_le_real_minorant
        (-q / negativeSpecialParameter q N) (q ^ 2) ρ
        hρ0 hρ1 hq2 hdenParameter (m + 1)).trans (hC₂ (m + 1))
    rw [Entry_3_4_1.secondTerm, div_eq_mul_inv, norm_mul, norm_mul,
      norm_pow, pow_succ]
    calc
      ‖Upstream.finiteQPoch
            (1 / negativeSpecialParameter q N) q (2 * (m + 1))‖ *
          ‖(Upstream.finiteQPoch
            (-q / negativeSpecialParameter q N) (q ^ 2) (m + 1))⁻¹‖ *
          (‖q‖ ^ m * ‖q‖) ≤ C₁ * C₂ * (‖q‖ ^ m * ‖q‖) := by
        gcongr
      _ = (C₁ * C₂ * ‖q‖) * ‖q‖ ^ m := by ring
  have ht := tendsto_tsum_of_dominated_convergence hbound
    (tendsto_entry341_secondTerm_negativeSpecialParameter hq) hdominated
  simpa [Entry_3_4_1.secondSeries] using ht

/-! ## Finite parameter derivatives -/

/-- The exact logarithmic-derivative identity for a finite q-Pochhammer.
This is the algebraic core of the new analytic step in Entry 3.4.3; the
infinite-product theorem will follow by locally uniform convergence. -/
theorem parameterDeriv_eq_neg_finiteQPoch_mul_sum
    (z Q : ℂ) (N : ℕ)
    (hne : ∀ j ∈ Finset.range N, 1 - z * Q ^ j ≠ 0) :
    Chapter01.EntirePochSeries.parameterDeriv 1 Q N z =
      -Upstream.finiteQPoch z Q N *
        ∑ j ∈ Finset.range N, Q ^ j / (1 - z * Q ^ j) := by
  induction N with
  | zero =>
      simp [Chapter01.EntirePochSeries.parameterDeriv,
        Upstream.finiteQPoch]
  | succ N ih =>
      have hprefix : ∀ j ∈ Finset.range N, 1 - z * Q ^ j ≠ 0 := by
        intro j hj
        exact hne j (Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)))
      have hlast : 1 - z * Q ^ N ≠ 0 :=
        hne N (Finset.mem_range.mpr (Nat.lt_succ_self N))
      rw [Chapter01.EntirePochSeries.parameterDeriv,
        Upstream.finiteQPoch_succ, Finset.sum_range_succ, ih hprefix]
      simp only [one_mul]
      field_simp [hlast]
      ring

/-! ## Exact specialization of the left side of Entry 3.4.1 -/

/-- The first summand is literally the `a=-1` summand of Entry 3.4.1. -/
theorem firstTerm_eq_entry341_firstTerm (q : ℂ) (n : ℕ) :
    firstTerm q n = Entry_3_4_1.firstTerm (-1) q n := by
  norm_num [firstTerm, Entry_3_4_1.firstTerm]

/-- Splitting off the zeroth factor of `(-1;q)_(2m+2)` gives the factor `2`
appearing before the second series in (3.4.6). -/
theorem finiteQPoch_neg_one_even_split (q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch (-1 : ℂ) q (2 * (m + 1)) =
      2 * Upstream.finiteQPoch (-q) q (2 * m + 1) := by
  rw [show 2 * (m + 1) = 1 + (2 * m + 1) by omega,
    finiteQPoch_add]
  have hfirst : Upstream.finiteQPoch (-1 : ℂ) q 1 = 2 := by
    norm_num [Upstream.finiteQPoch]
  rw [hfirst]
  congr 2
  ring

/-- The `a=-1` second summand of Entry 3.4.1 is twice the corresponding
summand in (3.4.6). -/
theorem entry341_secondTerm_eq_two_mul (q : ℂ) (m : ℕ) :
    Entry_3_4_1.secondTerm (-1) q m = 2 * secondTerm q m := by
  unfold Entry_3_4_1.secondTerm secondTerm
  simp only [div_neg, div_one, neg_neg]
  change
    Upstream.finiteQPoch (-1 : ℂ) q (2 * (m + 1)) /
          Upstream.finiteQPoch q (q ^ 2) (m + 1) * q ^ (m + 1) =
      2 * (Upstream.finiteQPoch (-q) q (2 * m + 1) /
          Upstream.finiteQPoch q (q ^ 2) (m + 1) * q ^ (m + 1))
  rw [finiteQPoch_neg_one_even_split]
  ring

/-- The first source series is exactly the first Entry 3.4.1 series at
`a=-1`. -/
theorem firstSeries_eq_entry341_firstSeries (q : ℂ) :
    firstSeries q = Entry_3_4_1.firstSeries (-1) q := by
  exact tsum_congr (firstTerm_eq_entry341_firstTerm q)

/-- The second Entry 3.4.1 series at `a=-1` is twice the second source series. -/
theorem entry341_secondSeries_eq_two_mul (q : ℂ) :
    Entry_3_4_1.secondSeries (-1) q = 2 * secondSeries q := by
  calc
    Entry_3_4_1.secondSeries (-1) q =
        ∑' m : ℕ, 2 * secondTerm q m :=
      tsum_congr (entry341_secondTerm_eq_two_mul q)
    _ = 2 * secondSeries q := by
      rw [secondSeries, tsum_mul_left]

/-- Exact left-side specialization of Entry 3.4.1. -/
theorem leftSide_eq_entry341_leftSide (q : ℂ) :
    firstSeries q + 2 * secondSeries q =
      Entry_3_4_1.firstSeries (-1) q + Entry_3_4_1.secondSeries (-1) q := by
  rw [firstSeries_eq_entry341_firstSeries,
    entry341_secondSeries_eq_two_mul]

/-! ## The degenerate base -/

/-- Equation (3.4.6) is direct at `q=0`; the first series contributes its
zeroth term and every other displayed series vanishes. -/
@[simp] theorem statement_zero343 : statement 0 := by
  have hfirst : firstSeries 0 = 1 := by
    unfold firstSeries
    calc
      (∑' n : ℕ, firstTerm 0 n) =
          ∑' n : ℕ, if n = 0 then 1 else 0 := by
        apply tsum_congr
        intro n
        cases n <;> simp [firstTerm]
      _ = 1 := by simp
  have hphi : Chapter01.Entry_1_4_9.phiNeg 0 = 1 := by
    simp [Chapter01.Entry_1_4_9.phiNeg, ramanujanTheta_right_zero]
  rw [statement, hfirst]
  simp [secondSeries, secondTerm, sourceCoefficient, lambertCombination,
    lambertTwo, lambertFour, lambertTerm, hphi,
    qPochhammerInfinity, qPochhammerFactor]

/-! ## Entry 3.4.3 -/

/-- Ramanujan's equation (3.4.6) holds throughout the open unit disk.  The
proof approaches the removable Bailey parameter `a=-1` through regular
parameters, applies Tannery's theorem to both source series, and evaluates
the singular theta quotient by the Jacobi-core derivative. -/
theorem statement_of_chapterDomain {q : ℂ} (hq : chapterDomain q) :
    statement q := by
  by_cases hq0 : q = 0
  · subst q
    exact statement_zero343
  have hfirst := tendsto_entry341_firstSeries_negativeSpecialParameter hq
  have hsecond := tendsto_entry341_secondSeries_negativeSpecialParameter hq
  have hleft := hfirst.add hsecond
  have hright := tendsto_baileyRight_negativeSpecialParameter hq hq0
  have hleftAsRight : Tendsto
      (fun N : ℕ =>
        Entry_3_4_1.baileyPrefactor (negativeSpecialParameter q N) q *
          Entry_3_4_1.baileyThetaSeries
            (negativeSpecialParameter q N) q)
      atTop
      (nhds (Entry_3_4_1.firstSeries (-1) q +
        Entry_3_4_1.secondSeries (-1) q)) := by
    apply hleft.congr'
    apply Eventually.of_forall
    intro N
    have hbailey := baileyLimitStatement_negativeSpecialParameter hq hq0 N
    exact hbailey
  have hendpoint :
      Entry_3_4_1.firstSeries (-1) q +
          Entry_3_4_1.secondSeries (-1) q =
        sourceCoefficient q * lambertCombination q :=
    tendsto_nhds_unique hleftAsRight hright
  unfold statement
  rw [leftSide_eq_entry341_leftSide]
  exact hendpoint

end RNotes.PartII.Chapter03.Entry_3_4_3


