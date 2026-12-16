-- Prove2me | Definitions.hex_9f.hex_b5.Def_RNotes_PartII_Chapter03_Entry_3_5_4
-- name    : RNotes_PartII_Chapter03_Entry_3_5_4
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:43:40.850664+00:00
-- url     : https://prove2.me/theorems/9fb538ac-0f09-5f0d-ac5f-1e2a61102890
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_5_4
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_5_4` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 128 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_5_4 of the rnote repository at ff7e780a.

import Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
import Definitions.hex_8e.hex_3e.Def_RNotes_PartII_Chapter01_Entry_1_3_2
import Definitions.hex_c2.hex_7d.Def_RNotes_PartII_Chapter01_Entry_1_4_12
import Definitions.hex_de.hex_44.Def_RNotes_PartII_Chapter01_Entry_1_7_8
import Definitions.hex_e9.hex_ec.Def_RNotes_PartII_Chapter03_Entry_3_5_3

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.5.4

Entry 3.5.4 (pp. 71--72), equation (3.5.13), evaluates one unilateral
series in two equivalent forms.  The second equality is the quintuple product
identity at base `q^7`: its series is the difference of the two printed
Ramanujan theta functions, while its five product factors simplify to the
printed theta quotient.
-/

namespace RNotes.PartII.Chapter03.Entry_3_5_4

open RNotes
open Filter

/-! ## Source statement -/

def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the far left of (3.5.13). -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2) /
    (Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
      Upstream.finiteQPoch (-q) (q ^ 2) n)

/-- The unilateral series on the far left of (3.5.13). -/
noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- The intermediate Slater-series summand used in the printed proof. -/
noncomputable def slaterTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n *
      q ^ RNotesQseries.triangular n /
    Upstream.finiteQPoch q q (2 * n)

/-- Slater's series number 81 before its theta evaluation. -/
noncomputable def slaterSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, slaterTerm q n

noncomputable def thetaNumerator (q : ℂ) : ℂ :=
  ramanujanTheta (q ^ 10) (q ^ 11) -
    q * ramanujanTheta (q ^ 4) (q ^ 17)

noncomputable def thetaQuotient (q : ℂ) : ℂ :=
  thetaNumerator q / qPochhammerInfinity (q ^ 2) (q ^ 2)

noncomputable def firstStatement (q : ℂ) : Prop :=
  sourceSeries q = thetaQuotient q

noncomputable def productQuotient (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 7) (q ^ 7) *
      ramanujanTheta (-(q ^ 2)) (-(q ^ 5)) /
    (qPochhammerInfinity (q ^ 2) (q ^ 2) *
      ramanujanTheta q (q ^ 6))

noncomputable def secondStatement (q : ℂ) : Prop :=
  thetaQuotient q = productQuotient q

noncomputable def quintupleProduct (q : ℂ) : ℂ :=
  Upstream.quintupleTheoremProduct (q ^ 7) q⁻¹

theorem norm_q_pow_lt_one (q : ℂ) (hq : chapterDomain q)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-! ## The limiting Heine bridge used before Slater's identity -/

/-- The three finite products in the intermediate summand recombine into
the length-`2n` Euler product. -/
theorem finite_slater_denominator (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q q (2 * n) =
      Upstream.finiteQPoch q q n *
        Upstream.finiteQPoch q (q ^ 2) n *
          Upstream.finiteQPoch (-q) q n := by
  rw [Chapter01.Entry_1_4_2.finite_euler_even_odd,
    Chapter01.Entry_1_5_3.finiteSignPair_split]
  ring

/-- The quadratic power produced by the specialization `b=-q⁻¹`, `h=2`. -/
theorem specialized_heine_power (q : ℂ) (hq0 : q ≠ 0) (n : ℕ) :
    (-q⁻¹) ^ n * (q ^ 2) ^ RNotesQseries.triangular n =
      (-1 : ℂ) ^ n * q ^ (n ^ 2) := by
  have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
  rw [show (-q⁻¹) ^ n = (-1 : ℂ) ^ n * (q ^ n)⁻¹ by
    rw [neg_pow, inv_pow]]
  rw [← pow_mul, RNotesQseries.two_mul_triangular]
  rw [show n * (n + 1) = n ^ 2 + n by ring, pow_add]
  field_simp [hqn]

/-- The left summand of Entry 1.4.12 at `a=1`, `b=-q⁻¹`, `h=2` is
the intermediate Slater summand. -/
theorem specialized_heine_leftTerm (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (n : ℕ) :
    Chapter01.Entry_1_4_12.leftTerm 1 (-q⁻¹) q 2 n =
      slaterTerm q n := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hqEuler := finiteEulerPochhammer_ne_zero q hq n
  have hqOdd := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    q (q ^ 2) hq hq2 n
  have hqNeg := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq n
  have hqEven := finiteEulerPochhammer_ne_zero q hq (2 * n)
  rw [Chapter01.Entry_1_4_12.leftTerm, slaterTerm]
  have hparam : -(-q⁻¹) * q ^ 2 = q := by field_simp [hq0]
  rw [hparam, one_pow, finite_slater_denominator]
  field_simp [hqEuler, hqOdd, hqNeg, hqEven]

/-- The right summand of the same specialization is the source summand. -/
theorem specialized_heine_rightTerm (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (n : ℕ) :
    Chapter01.Entry_1_4_12.rightTerm 1 (-q⁻¹) q 2 n =
      sourceTerm q n := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hq4 := norm_q_pow_lt_one q hq 4 (by norm_num)
  have hqEven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hqFour := finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n
  have hqNegTwo :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq2 n
  have hqNeg :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq (2 * n)
  rw [Chapter01.Entry_1_4_12.rightTerm, sourceTerm,
    specialized_heine_power q hq0 n,
    Chapter01.Entry_1_4_14.finite_auxiliary_denominator]
  field_simp [hqEven, hqFour, hqNegTwo, hqNeg]

/-- The common double kernel for the specialized limiting Heine
transformation.  Entry 1.4.12 proves the same kernel on a smaller temporary
parameter disk; here its two parameters are fixed at the source values. -/
noncomputable def specializedDoubleTerm (q : ℂ) (r s : ℕ) : ℂ :=
  Chapter01.Entry_1_4_12.doubleTerm 1 (-q⁻¹) q 2 r s

/-- The specialized double series is absolutely summable.  No bound on the
auxiliary parameters is needed because both Euler series have quadratic
decay. -/
theorem specializedDoubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (specializedDoubleTerm q)) := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hfirst :=
    Chapter01.Entry_1_4_8.eulerParameterSeries_summable q 1 hq
  have hsecond :=
    Chapter01.Entry_1_4_8.eulerParameterSeries_summable
      (q ^ 2) (-q⁻¹) hq2
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Chapter01.Entry_1_4_6.eulerParameterTerm q 1 p.1‖ *
          ‖Chapter01.Entry_1_4_6.eulerParameterTerm
            (q ^ 2) (-q⁻¹) p.2‖) :=
    hfirst.norm.mul_of_nonneg hsecond.norm
      (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)
  apply hmajor.of_norm_bounded
  rintro ⟨r, s⟩
  have hcross : ‖q ^ 2‖ ^ (r * s) ≤ 1 :=
    pow_le_one₀ (norm_nonneg (q ^ 2)) hq2.le
  rw [Function.uncurry_apply_pair, specializedDoubleTerm,
    Chapter01.Entry_1_4_12.doubleTerm, norm_mul, norm_mul, norm_pow]
  simpa using
    (mul_le_mul_of_nonneg_left hcross
      (mul_nonneg
        (norm_nonneg (Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r))
        (norm_nonneg
          (Chapter01.Entry_1_4_6.eulerParameterTerm
            (q ^ 2) (-q⁻¹) s))))

/-- Euler's product formula evaluates a row of the specialized kernel. -/
theorem specializedRow_eq (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) (r : ℕ) :
    (∑' s : ℕ, specializedDoubleTerm q r s) =
      Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
        qPochhammerInfinity (q * (q ^ 2) ^ r) (q ^ 2) := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  calc
    (∑' s : ℕ, specializedDoubleTerm q r s) =
        ∑' s : ℕ,
          Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
            Chapter01.Entry_1_4_6.eulerParameterTerm
              (q ^ 2) ((-q⁻¹) * (q ^ 2) ^ r) s :=
      tsum_congr fun s => by
        exact Chapter01.Entry_1_4_12.doubleTerm_eq_rowTerm
          1 (-q⁻¹) q 2 r s
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
          Chapter01.Entry_1_4_6.eulerParameterSeries
            (q ^ 2) ((-q⁻¹) * (q ^ 2) ^ r) := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
          qPochhammerInfinity
            (-(((-q⁻¹) * (q ^ 2) ^ r)) * (q ^ 2)) (q ^ 2) := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) ((-q⁻¹) * (q ^ 2) ^ r) hq2]
    _ = _ := by
      congr 2
      field_simp [hq0]

/-- Multiplying a specialized left summand by its outside product gives one
row of the common double series. -/
theorem specializedLeftProductTerm_eq_row
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (r : ℕ) :
    qPochhammerInfinity q (q ^ 2) * slaterTerm q r =
      ∑' s : ℕ, specializedDoubleTerm q r s := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    q (q ^ 2) hq2 r
  have hEuler := finiteEulerPochhammer_ne_zero q hq r
  have hOdd :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      q (q ^ 2) hq hq2 r
  have hNeg :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq r
  have hEven := finiteEulerPochhammer_ne_zero q hq (2 * r)
  rw [specializedRow_eq q hq hq0 r, hsplit, slaterTerm,
    finite_slater_denominator]
  unfold Chapter01.Entry_1_4_6.eulerParameterTerm
  field_simp [hEuler, hOdd, hNeg, hEven]
  simp

/-- Euler's product formula evaluates a column of the specialized kernel. -/
theorem specializedColumn_eq (q : ℂ) (hq : chapterDomain q)
    (s : ℕ) :
    (∑' r : ℕ, specializedDoubleTerm q r s) =
      Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q⁻¹) s *
        qPochhammerInfinity (-q * (q ^ 2) ^ s) q := by
  calc
    (∑' r : ℕ, specializedDoubleTerm q r s) =
        ∑' r : ℕ,
          Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q⁻¹) s *
            Chapter01.Entry_1_4_6.eulerParameterTerm
              q ((1 : ℂ) * (q ^ 2) ^ s) r :=
      tsum_congr fun r => by
        exact Chapter01.Entry_1_4_12.doubleTerm_eq_columnTerm
          1 (-q⁻¹) q 2 r s
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q⁻¹) s *
          Chapter01.Entry_1_4_6.eulerParameterSeries
            q ((1 : ℂ) * (q ^ 2) ^ s) := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q⁻¹) s *
          qPochhammerInfinity
            (-(((1 : ℂ) * (q ^ 2) ^ s)) * q) q := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        q ((1 : ℂ) * (q ^ 2) ^ s) hq]
    _ = _ := by
      congr 2
      rw [← pow_mul]
      ring

/-- Multiplying a source summand by its outside product gives one column of
the common double series. -/
theorem specializedRightProductTerm_eq_column
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (s : ℕ) :
    qPochhammerInfinity (-q) q * sourceTerm q s =
      ∑' r : ℕ, specializedDoubleTerm q r s := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-q) q hq (2 * s)
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hEven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 s
  have hNeg :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq (2 * s)
  rw [specializedColumn_eq q hq s, hsplit,
    ← specialized_heine_rightTerm q hq hq0 s]
  unfold Chapter01.Entry_1_4_12.rightTerm
    Chapter01.Entry_1_4_6.eulerParameterTerm
  have htail : -q * q ^ (2 * s) = -q * (q ^ 2) ^ s := by
    rw [← pow_mul]
  rw [htail]
  field_simp [hEven, hNeg]

/-- The source's limiting Heine step, proved directly at its boundary
parameters by summing the common absolutely summable double series in the
two orders. -/
theorem sourceSeries_heine_bridge (q : ℂ) (hq : chapterDomain q)
    (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) * slaterSeries q =
      qPochhammerInfinity (-q) q * sourceSeries q := by
  have hdouble := specializedDoubleTerm_summable q hq
  rw [slaterSeries, sourceSeries, ← tsum_mul_left, ← tsum_mul_left]
  calc
    (∑' r : ℕ, qPochhammerInfinity q (q ^ 2) * slaterTerm q r) =
        ∑' r : ℕ, ∑' s : ℕ, specializedDoubleTerm q r s :=
      tsum_congr fun r => specializedLeftProductTerm_eq_row q hq hq0 r
    _ = ∑' s : ℕ, ∑' r : ℕ, specializedDoubleTerm q r s :=
      hdouble.tsum_comm.symm
    _ = ∑' s : ℕ, qPochhammerInfinity (-q) q * sourceTerm q s :=
      tsum_congr fun s => (specializedRightProductTerm_eq_column q hq hq0 s).symm

/-! ## The finite polynomial behind Slater's A(3) Bailey pair -/

/-- The Gaussian polynomial with an integer lower index, extended by zero
outside `0 ≤ k ≤ N`.  The companion Slater identities reuse this form
because their finite certificates are bilateral telescopes. -/
noncomputable def gaussianZ (q : ℂ) (N : ℕ) (k : ℤ) : ℂ :=
  RNotesQseries.PartII.Ch07.gBz q N k

/-- Adjacent Gaussian coefficients differ by the two missing Euler factors. -/
private theorem gaussianBinomial_adjacent (q : ℂ) (hq : chapterDomain q)
    (N k : ℕ) (hk : k < N) :
    (1 - q ^ (k + 1)) * Upstream.gaussianBinomial q N (k + 1) =
      (1 - q ^ (N - k)) * Upstream.gaussianBinomial q N k := by
  have hkN : k ≤ N := Nat.le_of_lt hk
  have hk1N : k + 1 ≤ N := by omega
  have hleft :
      Upstream.gaussianBinomial q N (k + 1) *
          Upstream.finiteQPoch q q (k + 1) *
            Upstream.finiteQPoch q q (N - (k + 1)) =
        Upstream.finiteQPoch q q N := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      Upstream.gaussianBinomial_mul_finiteQPochhammer q N (k + 1) hk1N
  have hright :
      Upstream.gaussianBinomial q N k *
          Upstream.finiteQPoch q q k *
            Upstream.finiteQPoch q q (N - k) =
        Upstream.finiteQPoch q q N := by
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer] using
      Upstream.gaussianBinomial_mul_finiteQPochhammer q N k hkN
  have hkP := finiteEulerPochhammer_ne_zero q hq k
  have htailP := finiteEulerPochhammer_ne_zero q hq (N - k - 1)
  have hcommon :
      Upstream.finiteQPoch q q k *
          Upstream.finiteQPoch q q (N - k - 1) ≠ 0 :=
    mul_ne_zero hkP htailP
  have hkSucc :
      Upstream.finiteQPoch q q (k + 1) =
        Upstream.finiteQPoch q q k * (1 - q ^ (k + 1)) := by
    rw [Upstream.finiteQPoch_succ, pow_succ]
    ring
  have htailSucc :
      Upstream.finiteQPoch q q (N - k) =
        Upstream.finiteQPoch q q (N - k - 1) *
          (1 - q ^ (N - k)) := by
    have hindex : N - k = (N - k - 1) + 1 := by omega
    calc
      Upstream.finiteQPoch q q (N - k) =
          Upstream.finiteQPoch q q ((N - k - 1) + 1) :=
        congrArg (Upstream.finiteQPoch q q) hindex
      _ = Upstream.finiteQPoch q q (N - k - 1) *
          (1 - q * q ^ (N - k - 1)) :=
        Upstream.finiteQPoch_succ q q (N - k - 1)
      _ = _ := by
        rw [show q * q ^ (N - k - 1) = q ^ (N - k) by
          calc
            q * q ^ (N - k - 1) = q ^ ((N - k - 1) + 1) := by
              rw [pow_succ]
              ring
            _ = q ^ (N - k) := by congr 1; omega]
  apply mul_left_cancel₀ hcommon
  calc
    (Upstream.finiteQPoch q q k *
          Upstream.finiteQPoch q q (N - k - 1)) *
        ((1 - q ^ (k + 1)) * Upstream.gaussianBinomial q N (k + 1)) =
      Upstream.gaussianBinomial q N (k + 1) *
        Upstream.finiteQPoch q q (k + 1) *
          Upstream.finiteQPoch q q (N - (k + 1)) := by
      have hsub : N - (k + 1) = N - k - 1 := by omega
      rw [hkSucc, hsub]
      ring
    _ = Upstream.finiteQPoch q q N := hleft
    _ = Upstream.gaussianBinomial q N k *
        Upstream.finiteQPoch q q k *
          Upstream.finiteQPoch q q (N - k) := hright.symm
    _ = (Upstream.finiteQPoch q q k *
          Upstream.finiteQPoch q q (N - k - 1)) *
        ((1 - q ^ (N - k)) * Upstream.gaussianBinomial q N k) := by
      rw [htailSucc]
      ring

/-- Zero extension makes the adjacent-factor relation valid for every
integer lower index, including both boundary terms. -/
private theorem gaussianZ_adjacent (q : ℂ) (hq : chapterDomain q)
    (N : ℕ) (k : ℤ) :
    (1 - q ^ (k + 1).toNat) * gaussianZ q N (k + 1) =
      (1 - q ^ ((N : ℤ) - k).toNat) * gaussianZ q N k := by
  change
    (1 - q ^ (k + 1).toNat) *
        RNotesQseries.PartII.Ch07.gBz q N (k + 1) =
      (1 - q ^ ((N : ℤ) - k).toNat) *
        RNotesQseries.PartII.Ch07.gBz q N k
  by_cases hk0 : 0 ≤ k
  · by_cases hkN : k < (N : ℤ)
    · have hk1N : k + 1 ≤ (N : ℤ) := by omega
      rw [RNotesQseries.PartII.Ch07.gBz_eq q N k hk0 hkN.le,
        RNotesQseries.PartII.Ch07.gBz_eq q N (k + 1)
          (by omega) hk1N]
      have hkcast : (k.toNat : ℤ) = k := Int.toNat_of_nonneg hk0
      have hkNatCast : (k.toNat : ℤ) < (N : ℤ) := by rw [hkcast]; exact hkN
      have hkNat : k.toNat < N := by exact_mod_cast hkNatCast
      have hsucc : (k + 1).toNat = k.toNat + 1 := by omega
      have htail : ((N : ℤ) - k).toNat = N - k.toNat := by omega
      rw [hsucc, htail]
      exact gaussianBinomial_adjacent q hq N k.toNat hkNat
    · by_cases hkEq : k = (N : ℤ)
      · subst k
        rw [RNotesQseries.PartII.Ch07.gBz_gt q N ((N : ℤ) + 1)
            (by omega),
          RNotesQseries.PartII.Ch07.gBz_natCast]
        simp
      · have hkGt : (N : ℤ) < k := by omega
        rw [RNotesQseries.PartII.Ch07.gBz_gt q N k hkGt,
          RNotesQseries.PartII.Ch07.gBz_gt q N (k + 1) (by omega)]
        ring
  · have hkNeg : k < 0 := by omega
    by_cases hkOne : k = -1
    · subst k
      rw [RNotesQseries.PartII.Ch07.gBz_neg q N (-1) (by norm_num)]
      norm_num
    · have hkSuccNeg : k + 1 < 0 := by omega
      rw [RNotesQseries.PartII.Ch07.gBz_neg q N k hkNeg,
        RNotesQseries.PartII.Ch07.gBz_neg q N (k + 1) hkSuccNeg]
      ring

/-- The three adjacent-factor relations combine into the correction that
changes the natural two-row coefficient `q^(N+1)` to the A(3) coefficient
`q`. -/
private theorem gaussianZ_difference_adjustment
    (q : ℂ) (hq : chapterDomain q) (N : ℕ) (k : ℤ) :
    (q ^ (N + 1) - q) * (gaussianZ q N k - gaussianZ q N (k - 1)) +
        q ^ (k + 1).toNat * gaussianZ q N (k + 1) -
          q ^ ((N : ℤ) + 2 - k).toNat * gaussianZ q N (k - 2) =
      q ^ (2 * k + 2).toNat * gaussianZ q N (k + 1) -
        q ^ (2 * ((N : ℤ) - k + 2)).toNat * gaussianZ q N (k - 2) := by
  have h1 := gaussianZ_adjacent q hq N k
  have h2 := gaussianZ_adjacent q hq N (k - 1)
  have h3 := gaussianZ_adjacent q hq N (k - 2)
  simp only [gaussianZ] at h1 h2 h3 ⊢
  have hkSub1 : k - 1 + 1 = k := by ring
  have hNSub1 : (N : ℤ) - (k - 1) = (N : ℤ) + 1 - k := by ring
  rw [hkSub1, hNSub1] at h2
  have hkSub2 : k - 2 + 1 = k - 1 := by ring
  have hNSub2 : (N : ℤ) - (k - 2) = (N : ℤ) + 2 - k := by ring
  rw [hkSub2, hNSub2] at h3
  by_cases hkNeg : k < 0
  · by_cases hkOne : k = -1
    · subst k
      simp only [Int.reduceNeg, Int.reduceAdd, Int.toNat_zero,
        Int.reduceSub, Int.reduceMul, pow_zero, one_mul]
      rw [RNotesQseries.PartII.Ch07.gBz_neg q N (-1) (by norm_num),
        RNotesQseries.PartII.Ch07.gBz_neg q N (-2) (by norm_num),
        RNotesQseries.PartII.Ch07.gBz_neg q N (-3) (by norm_num)]
      ring
    · have hk1Neg : k + 1 < 0 := by omega
      have hkSub1Neg : k - 1 < 0 := by omega
      have hkSub2Neg : k - 2 < 0 := by omega
      rw [RNotesQseries.PartII.Ch07.gBz_neg q N k hkNeg,
        RNotesQseries.PartII.Ch07.gBz_neg q N (k + 1) hk1Neg,
        RNotesQseries.PartII.Ch07.gBz_neg q N (k - 1) hkSub1Neg,
        RNotesQseries.PartII.Ch07.gBz_neg q N (k - 2) hkSub2Neg]
      ring
  · have hk0 : 0 ≤ k := by omega
    by_cases hkZero : k = 0
    · subst k
      simp only [Int.reduceAdd, Int.toNat_one, Int.reduceSub,
        Int.reduceNeg, Int.reduceMul, Int.toNat_zero, pow_one] at h1 h2 h3 ⊢
      rw [RNotesQseries.PartII.Ch07.gBz_neg q N (-1) (by norm_num),
        RNotesQseries.PartII.Ch07.gBz_neg q N (-2) (by norm_num)]
      have hzero : gaussianZ q N 0 = 1 := by
        change RNotesQseries.PartII.Ch07.gBz q N 0 = 1
        simp [RNotesQseries.PartII.Ch07.gBz]
      simp only [gaussianZ] at hzero
      norm_num at h1 ⊢
      simp only [hzero] at h1 ⊢
      have htwo : (2 : ℤ).toNat = 2 := rfl
      rw [htwo]
      have hpow : q * q ^ N = q ^ (N + 1) := by rw [pow_succ]; ring
      linear_combination q * h1
    · have hk1 : 1 ≤ k := by omega
      by_cases hkN : k ≤ (N : ℤ)
      · have e1 : (k + 1).toNat + ((N : ℤ) - k).toNat = N + 1 := by omega
        have e2 : (k + 1).toNat + (k + 1).toNat = (2 * k + 2).toNat := by omega
        have e3 : ((N : ℤ) + 2 - k).toNat + (k - 1).toNat = N + 1 := by omega
        have e4 : ((N : ℤ) + 2 - k).toNat +
            ((N : ℤ) + 2 - k).toNat =
              (2 * ((N : ℤ) - k + 2)).toNat := by omega
        have e5 : 1 + k.toNat = (k + 1).toNat := by omega
        have hcombo :
            q ^ (k + 1).toNat *
                ((1 - q ^ (k + 1).toNat) * gaussianZ q N (k + 1) -
                  (1 - q ^ ((N : ℤ) - k).toNat) * gaussianZ q N k) -
              q *
                ((1 - q ^ k.toNat) * gaussianZ q N k -
                  (1 - q ^ ((N : ℤ) + 1 - k).toNat) *
                    gaussianZ q N (k - 1)) +
              q ^ ((N : ℤ) + 2 - k).toNat *
                ((1 - q ^ (k - 1).toNat) * gaussianZ q N (k - 1) -
                  (1 - q ^ ((N : ℤ) + 2 - k).toNat) *
                    gaussianZ q N (k - 2)) = 0 := by
          simp only [gaussianZ]
          rw [h1, h2, h3]
          ring
        simp only [gaussianZ] at hcombo
        rw [show q ^ (N + 1) =
              q ^ (k + 1).toNat * q ^ ((N : ℤ) - k).toNat by
                rw [← pow_add, e1],
          show q ^ (2 * k + 2).toNat =
              q ^ (k + 1).toNat * q ^ (k + 1).toNat by
                rw [← pow_add, e2],
          show q ^ (2 * ((N : ℤ) - k + 2)).toNat =
              q ^ ((N : ℤ) + 2 - k).toNat *
                q ^ ((N : ℤ) + 2 - k).toNat by
                rw [← pow_add, e4]]
        ring_nf at hcombo
        rw [show q * q ^ k.toNat = q ^ (k + 1).toNat by
                rw [show (k + 1).toNat = k.toNat + 1 by omega, pow_succ]
                ring,
          show q ^ (2 - k + (N : ℤ)).toNat * q ^ (-1 + k).toNat =
              q ^ (N + 1) by
                rw [← pow_add]
                congr 1
                omega] at hcombo
        have hi1 : 1 + k = k + 1 := by ring
        have him1 : -1 + k = k - 1 := by ring
        have him2 : -2 + k = k - 2 := by ring
        have hNk : -k + (N : ℤ) = (N : ℤ) - k := by ring
        have hN1k : 1 - k + (N : ℤ) = (N : ℤ) + 1 - k := by ring
        have hN2k : 2 - k + (N : ℤ) = (N : ℤ) + 2 - k := by ring
        have esucc : ((N : ℤ) + 1 - k).toNat + 1 =
            ((N : ℤ) + 2 - k).toNat := by omega
        have hsucc : q * q ^ ((N : ℤ) + 1 - k).toNat =
            q ^ ((N : ℤ) + 2 - k).toNat := by
          rw [← esucc, pow_succ]
          ring
        ring_nf
        simp only [hi1, him1, him2, hNk, hN1k, hN2k] at hcombo ⊢
        rw [hsucc] at hcombo
        rw [show q ^ (N + 1) =
              q ^ (k + 1).toNat * q ^ ((N : ℤ) - k).toNat by
                rw [← pow_add, e1]] at hcombo
        linear_combination hcombo
      · have hkGt : (N : ℤ) < k := by omega
        by_cases hkN1 : k = (N : ℤ) + 1
        · subst k
          have htop : gaussianZ q N (N : ℤ) = 1 := by
            change RNotesQseries.PartII.Ch07.gBz q N (N : ℤ) = 1
            rw [RNotesQseries.PartII.Ch07.gBz_natCast,
              RNotesQseries.PartI.Ch03.gaussianBinom_self]
          simp only [gaussianZ] at htop
          have hz1 : RNotesQseries.PartII.Ch07.gBz q N
              ((N : ℤ) + 1) = 0 :=
            RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)
          have hz2 : RNotesQseries.PartII.Ch07.gBz q N
              ((N : ℤ) + 2) = 0 :=
            RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)
          norm_num at h3 ⊢
          simp only [hz1, hz2, htop] at h3 ⊢
          norm_num at h3 ⊢
          have htwo : (2 : ℤ).toNat = 2 := rfl
          rw [htwo]
          have hpow : q * q ^ N = q ^ (N + 1) := by rw [pow_succ]; ring
          linear_combination q * h3
        · by_cases hkN2 : k = (N : ℤ) + 2
          · subst k
            have hz1 : RNotesQseries.PartII.Ch07.gBz q N
                ((N : ℤ) + 1) = 0 :=
              RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)
            have hz2 : RNotesQseries.PartII.Ch07.gBz q N
                ((N : ℤ) + 2) = 0 :=
              RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)
            have hz3 : RNotesQseries.PartII.Ch07.gBz q N
                ((N : ℤ) + 3) = 0 :=
              RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)
            have htop : RNotesQseries.PartII.Ch07.gBz q N (N : ℤ) = 1 := by
              rw [RNotesQseries.PartII.Ch07.gBz_natCast,
                RNotesQseries.PartI.Ch03.gaussianBinom_self]
            ring_nf
            rw [RNotesQseries.PartII.Ch07.gBz_gt q N
                (1 + (N : ℤ)) (by omega),
              RNotesQseries.PartII.Ch07.gBz_gt q N
                (2 + (N : ℤ)) (by omega),
              RNotesQseries.PartII.Ch07.gBz_gt q N
                (3 + (N : ℤ)) (by omega), htop]
            norm_num
          · have hkSub1Gt : (N : ℤ) < k - 1 := by omega
            have hkSub2Gt : (N : ℤ) < k - 2 := by omega
            rw [RNotesQseries.PartII.Ch07.gBz_gt q N k hkGt,
              RNotesQseries.PartII.Ch07.gBz_gt q N (k + 1) (by omega),
              RNotesQseries.PartII.Ch07.gBz_gt q N (k - 1) hkSub1Gt,
              RNotesQseries.PartII.Ch07.gBz_gt q N (k - 2) hkSub2Gt]
            ring

/-- Two q-Pascal steps followed by the adjacent-factor correction.  Besides
proving the A(3) polynomial below, this zero-extended q-Gosper certificate is
the recurrence engine for the odd-top A(4) polynomial in Entry 3.5.6. -/
theorem gaussianZ_difference_two_step
    (q : ℂ) (hq : chapterDomain q) (N : ℕ) (k : ℤ) :
    (gaussianZ q (N + 2) (k + 1) - gaussianZ q (N + 2) k) -
        q * (gaussianZ q N k - gaussianZ q N (k - 1)) =
      q ^ (2 * k + 2).toNat * gaussianZ q N (k + 1) -
        q ^ (2 * ((N : ℤ) - k + 2)).toNat * gaussianZ q N (k - 2) := by
  have heven := RNotesQseries.PartII.Ch07.gBz_even_residual q N k
  have hodd := RNotesQseries.PartII.Ch07.gBz_odd_residual q N (k - 1)
  have hexp : ((N : ℤ) + 1 - (k - 1)).toNat =
      ((N : ℤ) + 2 - k).toNat := by congr 1; ring
  rw [hexp, show k - 1 - 1 = k - 2 by ring] at hodd
  simp only [sub_add_cancel] at hodd
  have hnatural :
      (gaussianZ q (N + 2) (k + 1) - gaussianZ q (N + 2) k) -
          q ^ (N + 1) * (gaussianZ q N k - gaussianZ q N (k - 1)) =
        q ^ (k + 1).toNat * gaussianZ q N (k + 1) -
          q ^ ((N : ℤ) + 2 - k).toNat * gaussianZ q N (k - 2) := by
    simp only [gaussianZ]
    linear_combination heven - hodd
  have hadjust := gaussianZ_difference_adjustment q hq N k
  linear_combination hnatural + hadjust

/-- The nonnegative quadratic exponent in Slater's A(3) polynomial. -/
private noncomputable def a3Exponent (j : ℤ) : ℕ :=
  (6 * j ^ 2 + 2 * j).toNat

private theorem a3Exponent_nonneg (j : ℤ) :
    0 ≤ 6 * j ^ 2 + 2 * j := by
  nlinarith [sq_nonneg (3 * j + 1)]

/-- The finite A(3) summand, with Gaussian coefficients zero-extended to
integer lower indices. -/
private noncomputable def a3Term (q : ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  q ^ a3Exponent j *
    (gaussianZ q (2 * n) ((n : ℤ) - 3 * j) -
      gaussianZ q (2 * n) ((n : ℤ) - 3 * j - 1))

/-- The q-Gosper carry for the first-order recurrence of the finite A(3)
sum. -/
private noncomputable def a3Carry (q : ℂ) (n : ℕ) (j : ℤ) : ℂ :=
  -q ^ (6 * j ^ 2 + 8 * j + 2 * (n : ℤ) + 4).toNat *
    gaussianZ q (2 * n) ((n : ℤ) - 3 * j - 2)

private theorem a3CarryExponent_nonneg (n : ℕ) (j : ℤ) :
    0 ≤ 6 * j ^ 2 + 8 * j + 2 * (n : ℤ) + 4 := by
  nlinarith [sq_nonneg (3 * j + 2)]

/-- Per-index recurrence certificate: the residual is a neighboring carry
difference. -/
private theorem a3Term_succ_sub (q : ℂ) (hq : chapterDomain q)
    (n : ℕ) (j : ℤ) :
    a3Term q (n + 1) j - q * a3Term q n j =
      a3Carry q n j - a3Carry q n (j - 1) := by
  let k : ℤ := (n : ℤ) - 3 * j
  have hstep := gaussianZ_difference_two_step q hq (2 * n) k
  have he0 := a3Exponent_nonneg j
  have heCarry := a3CarryExponent_nonneg n j
  have heCarryPrev := a3CarryExponent_nonneg n (j - 1)
  have hfirstProduct :
      q ^ a3Exponent j *
          (q ^ (2 * k + 2).toNat * gaussianZ q (2 * n) (k + 1)) =
        q ^ (6 * (j - 1) ^ 2 + 8 * (j - 1) +
          2 * (n : ℤ) + 4).toNat * gaussianZ q (2 * n) (k + 1) := by
    by_cases hz : gaussianZ q (2 * n) (k + 1) = 0
    · rw [hz]
      ring
    · have hkLow : 0 ≤ k + 1 := by
        by_contra hc
        apply hz
        unfold gaussianZ
        exact RNotesQseries.PartII.Ch07.gBz_neg q (2 * n)
          (k + 1) (by omega)
      have hkHigh : k + 1 ≤ ((2 * n : ℕ) : ℤ) := by
        by_contra hc
        apply hz
        unfold gaussianZ
        exact RNotesQseries.PartII.Ch07.gBz_gt q (2 * n)
          (k + 1) (by omega)
      have hexp :
          a3Exponent j + (2 * k + 2).toNat =
            (6 * (j - 1) ^ 2 + 8 * (j - 1) +
              2 * (n : ℤ) + 4).toNat := by
        unfold a3Exponent
        have hring :
            (6 * j ^ 2 + 2 * j) + (2 * k + 2) =
              6 * (j - 1) ^ 2 + 8 * (j - 1) +
                2 * (n : ℤ) + 4 := by
          unfold k
          ring
        omega
      rw [← mul_assoc, ← pow_add, hexp]
  have hsecondProduct :
      q ^ a3Exponent j *
          (q ^ (2 * (((2 * n : ℕ) : ℤ) - k + 2)).toNat *
            gaussianZ q (2 * n) (k - 2)) =
        q ^ (6 * j ^ 2 + 8 * j + 2 * (n : ℤ) + 4).toNat *
          gaussianZ q (2 * n) (k - 2) := by
    by_cases hz : gaussianZ q (2 * n) (k - 2) = 0
    · rw [hz]
      ring
    · have hkLow : 0 ≤ k - 2 := by
        by_contra hc
        apply hz
        unfold gaussianZ
        exact RNotesQseries.PartII.Ch07.gBz_neg q (2 * n)
          (k - 2) (by omega)
      have hkHigh : k - 2 ≤ ((2 * n : ℕ) : ℤ) := by
        by_contra hc
        apply hz
        unfold gaussianZ
        exact RNotesQseries.PartII.Ch07.gBz_gt q (2 * n)
          (k - 2) (by omega)
      have hexp :
          a3Exponent j +
              (2 * (((2 * n : ℕ) : ℤ) - k + 2)).toNat =
            (6 * j ^ 2 + 8 * j + 2 * (n : ℤ) + 4).toNat := by
        unfold a3Exponent
        have hring :
            (6 * j ^ 2 + 2 * j) +
                2 * (((2 * n : ℕ) : ℤ) - k + 2) =
              6 * j ^ 2 + 8 * j + 2 * (n : ℤ) + 4 := by
          unfold k
          push_cast
          ring
        omega
      rw [← mul_assoc, ← pow_add, hexp]
  have hscaled :
      q ^ a3Exponent j *
          (gaussianZ q (2 * n + 2) (k + 1) -
            gaussianZ q (2 * n + 2) k) -
        q * (q ^ a3Exponent j *
          (gaussianZ q (2 * n) k - gaussianZ q (2 * n) (k - 1))) =
      q ^ (6 * (j - 1) ^ 2 + 8 * (j - 1) +
          2 * (n : ℤ) + 4).toNat * gaussianZ q (2 * n) (k + 1) -
        q ^ (6 * j ^ 2 + 8 * j + 2 * (n : ℤ) + 4).toNat *
          gaussianZ q (2 * n) (k - 2) := by
    calc
      _ = q ^ a3Exponent j *
          ((gaussianZ q (2 * n + 2) (k + 1) -
              gaussianZ q (2 * n + 2) k) -
            q * (gaussianZ q (2 * n) k -
              gaussianZ q (2 * n) (k - 1))) := by ring
      _ = q ^ a3Exponent j *
          (q ^ (2 * k + 2).toNat * gaussianZ q (2 * n) (k + 1) -
            q ^ (2 * (((2 * n : ℕ) : ℤ) - k + 2)).toNat *
              gaussianZ q (2 * n) (k - 2)) := by rw [hstep]
      _ = _ := by rw [mul_sub, hfirstProduct, hsecondProduct]
  unfold a3Term a3Carry
  dsimp [k] at hscaled
  convert hscaled using 1 <;> (try rfl) <;> push_cast <;> ring

private noncomputable def a3Range (n : ℕ) : Finset ℤ :=
  Finset.Icc (-(n : ℤ) - 2) ((n : ℤ) + 2)

/-- A finite support realization of the bilateral A(3) polynomial. -/
private noncomputable def a3FiniteSum (q : ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ a3Range n, a3Term q n j

private theorem a3Term_left_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : j < -(n : ℤ) - 2) : a3Term q n j = 0 := by
  unfold a3Term gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_gt q (2 * n)
      ((n : ℤ) - 3 * j) (by omega),
    RNotesQseries.PartII.Ch07.gBz_gt q (2 * n)
      ((n : ℤ) - 3 * j - 1) (by omega)]
  ring

private theorem a3Term_right_zero (q : ℂ) (n : ℕ) (j : ℤ)
    (hj : (n : ℤ) + 2 < j) : a3Term q n j = 0 := by
  unfold a3Term gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_neg q (2 * n)
      ((n : ℤ) - 3 * j) (by omega),
    RNotesQseries.PartII.Ch07.gBz_neg q (2 * n)
      ((n : ℤ) - 3 * j - 1) (by omega)]
  ring

/-- The old finite sum may be evaluated on the next, two-points-wider
support interval. -/
private theorem a3FiniteSum_extend_succ (q : ℂ) (n : ℕ) :
    a3FiniteSum q n = ∑ j ∈ a3Range (n + 1), a3Term q n j := by
  unfold a3FiniteSum
  refine Finset.sum_subset ?_ ?_
  · intro j hj
    simp only [a3Range, Finset.mem_Icc] at hj ⊢
    push_cast
    omega
  · intro j hjWide hjNarrow
    simp only [a3Range, Finset.mem_Icc] at hjWide
    simp only [a3Range, Finset.mem_Icc, not_and, not_le] at hjNarrow
    by_cases hleft : -(n : ℤ) - 2 ≤ j
    · exact a3Term_right_zero q n j (by have := hjNarrow hleft; omega)
    · exact a3Term_left_zero q n j (by omega)

private lemma sumIcc_sub_prev_telescope (F : ℤ → ℂ) (a : ℤ) (n : ℕ) :
    ∑ j ∈ Finset.Icc a (a + (n : ℤ) - 1), (F j - F (j - 1)) =
      F (a + (n : ℤ) - 1) - F (a - 1) := by
  induction n with
  | zero =>
      simp [Finset.Icc_eq_empty (by omega : ¬ a ≤ a + ((0 : ℕ) : ℤ) - 1)]
  | succ k ih =>
      have hsplit :
          Finset.Icc a (a + ((k + 1 : ℕ) : ℤ) - 1) =
            insert (a + (k : ℤ)) (Finset.Icc a (a + (k : ℤ) - 1)) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        push_cast
        omega
      rw [hsplit,
        Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih]
      push_cast
      ring

private theorem a3Carry_right_zero (q : ℂ) (n : ℕ) :
    a3Carry q n ((n : ℤ) + 3) = 0 := by
  unfold a3Carry gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_neg q (2 * n)
    ((n : ℤ) - 3 * ((n : ℤ) + 3) - 2) (by omega)]
  ring

private theorem a3Carry_left_zero (q : ℂ) (n : ℕ) :
    a3Carry q n (-(n : ℤ) - 4) = 0 := by
  unfold a3Carry gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_gt q (2 * n)
    ((n : ℤ) - 3 * (-(n : ℤ) - 4) - 2) (by omega)]
  ring

/-- The finite A(3) polynomial has the first-order recurrence
`S_(n+1)=q*S_n`. -/
private theorem a3FiniteSum_succ (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a3FiniteSum q (n + 1) = q * a3FiniteSum q n := by
  have hextend := a3FiniteSum_extend_succ q n
  have hresidual :
      a3FiniteSum q (n + 1) - q * a3FiniteSum q n =
        ∑ j ∈ a3Range (n + 1),
          (a3Carry q n j - a3Carry q n (j - 1)) := by
    rw [a3FiniteSum, hextend, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => a3Term_succ_sub q hq n j
  have hrange :
      a3Range (n + 1) =
        Finset.Icc (-(n : ℤ) - 3)
          ((-(n : ℤ) - 3) + ((2 * n + 7 : ℕ) : ℤ) - 1) := by
    unfold a3Range
    ext j
    simp only [Finset.mem_Icc]
    push_cast
    omega
  have htel := sumIcc_sub_prev_telescope (a3Carry q n)
    (-(n : ℤ) - 3) (2 * n + 7)
  have hright :
      (-(n : ℤ) - 3) + ((2 * n + 7 : ℕ) : ℤ) - 1 =
        (n : ℤ) + 3 := by
    push_cast
    ring
  have hleft : -(n : ℤ) - 3 - 1 = -(n : ℤ) - 4 := by ring
  rw [hright, hleft,
    a3Carry_right_zero, a3Carry_left_zero, sub_self] at htel
  apply sub_eq_zero.mp
  rw [hresidual, hrange, hright, htel]

private theorem a3FiniteSum_zero (q : ℂ) : a3FiniteSum q 0 = 1 := by
  have hset : a3Range 0 = ({-2, -1, 0, 1, 2} : Finset ℤ) := by
    ext j
    simp [a3Range]
    omega
  rw [a3FiniteSum, hset]
  norm_num [Finset.sum_insert, Finset.mem_insert, a3Term, a3Exponent,
    gaussianZ, RNotesQseries.PartII.Ch07.gBz,
    RNotesQseries.gaussianBinom]

/-- Warnaar's finite polynomial form of Slater's A(3) Bailey pair. -/
private theorem a3FiniteSum_eq_pow (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a3FiniteSum q n = q ^ n := by
  induction n with
  | zero => simpa using a3FiniteSum_zero q
  | succ n ih =>
      rw [a3FiniteSum_succ q hq n, ih, pow_succ']

/-! ## Slater's A(3) Bailey pair -/

/-- The alpha sequence in Slater's A(3) Bailey pair, grouped by residue
class modulo three. -/
private noncomputable def a3Alpha (q : ℂ) (k : ℕ) : ℂ :=
  match k % 3 with
  | 0 =>
      if k = 0 then 1
      else
        q ^ (6 * (k / 3) ^ 2 + 2 * (k / 3)) +
          q ^ (6 * (k / 3) ^ 2 - 2 * (k / 3))
  | 1 =>
      -q ^ (6 * (k / 3) ^ 2 + 2 * (k / 3))
  | _ =>
      -q ^ (6 * (k / 3 + 1) ^ 2 - 2 * (k / 3 + 1))

@[simp] private theorem a3Alpha_zero (q : ℂ) : a3Alpha q 0 = 1 := by
  simp [a3Alpha]

@[simp] private theorem a3Alpha_three_mul_succ (q : ℂ) (r : ℕ) :
    a3Alpha q (3 * (r + 1)) =
      q ^ (6 * (r + 1) ^ 2 + 2 * (r + 1)) +
        q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1)) := by
  simp [a3Alpha, Nat.mul_mod, Nat.mul_div_left]

@[simp] private theorem a3Alpha_three_mul_add_one (q : ℂ) (r : ℕ) :
    a3Alpha q (3 * r + 1) = -q ^ (6 * r ^ 2 + 2 * r) := by
  simp [a3Alpha, Nat.add_mod, Nat.add_div]

@[simp] private theorem a3Alpha_three_mul_add_two (q : ℂ) (r : ℕ) :
    a3Alpha q (3 * r + 2) =
      -q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1)) := by
  simp [a3Alpha, Nat.add_mod, Nat.add_div]

/-- The centered, zero-extended Gaussian coefficient used in the Bailey
relation. -/
private noncomputable def centeredGaussian
    (q : ℂ) (n k : ℕ) : ℂ :=
  gaussianZ q (2 * n) ((n : ℤ) - (k : ℤ))

private theorem gaussianZ_center_symm (q : ℂ) (n r : ℕ) :
    gaussianZ q (2 * n) ((n : ℤ) + (r : ℤ)) =
      centeredGaussian q n r := by
  unfold centeredGaussian gaussianZ
  by_cases hr : r ≤ n
  · rw [RNotesQseries.PartII.Ch07.gBz_eq q (2 * n)
        ((n : ℤ) + (r : ℤ)) (by positivity) (by omega),
      RNotesQseries.PartII.Ch07.gBz_eq q (2 * n)
        ((n : ℤ) - (r : ℤ)) (by omega) (by omega)]
    have hsymm := Upstream.gaussianBinomial_symm q (2 * n) (n - r)
      (by omega)
    have hleft : ((n : ℤ) + (r : ℤ)).toNat = n + r := by omega
    have hright : ((n : ℤ) - (r : ℤ)).toNat = n - r := by omega
    rw [hleft, hright]
    rw [show 2 * n - (n - r) = n + r by omega] at hsymm
    exact hsymm.symm
  · have hrn : n < r := by omega
    rw [RNotesQseries.PartII.Ch07.gBz_gt q (2 * n)
        ((n : ℤ) + (r : ℤ)) (by omega),
      RNotesQseries.PartII.Ch07.gBz_neg q (2 * n)
        ((n : ℤ) - (r : ℤ)) (by omega)]

private theorem a3Term_natCast (q : ℂ) (n r : ℕ) :
    a3Term q n (r : ℤ) =
      q ^ (6 * r ^ 2 + 2 * r) *
        (centeredGaussian q n (3 * r) -
          centeredGaussian q n (3 * r + 1)) := by
  unfold a3Term a3Exponent centeredGaussian
  have hnonneg : 0 ≤ 6 * (r : ℤ) ^ 2 + 2 * (r : ℤ) := by positivity
  have hexp : (6 * (r : ℤ) ^ 2 + 2 * (r : ℤ)).toNat =
      6 * r ^ 2 + 2 * r := by
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg hnonneg]
    push_cast
    ring
  rw [hexp]
  push_cast
  ring_nf

private theorem a3Term_negSucc (q : ℂ) (n r : ℕ) :
    a3Term q n (-((r + 1 : ℕ) : ℤ)) =
      q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1)) *
        (centeredGaussian q n (3 * (r + 1)) -
          centeredGaussian q n (3 * r + 2)) := by
  let s := r + 1
  have hs : 1 ≤ s := by omega
  have hexp :
      (6 * (-((s : ℕ) : ℤ)) ^ 2 + 2 * (-((s : ℕ) : ℤ))).toNat =
        6 * s ^ 2 - 2 * s := by
    have hnonneg : 0 ≤ 6 * (s : ℤ) ^ 2 - 2 * (s : ℤ) := by
      nlinarith [sq_nonneg (3 * (s : ℤ) - 1)]
    have hsub : 2 * s ≤ 6 * s ^ 2 := by
      nlinarith [sq_nonneg (s : ℤ), hs]
    apply Int.ofNat_inj.mp
    rw [Int.toNat_of_nonneg (by simpa using hnonneg)]
    rw [Nat.cast_sub hsub]
    push_cast
    ring
  rw [a3Term, a3Exponent, hexp]
  have hfirst :
      (n : ℤ) - 3 * (-((s : ℕ) : ℤ)) =
        (n : ℤ) + (3 * s : ℕ) := by
    dsimp [s]
    push_cast
    ring
  have hsecond :
      (n : ℤ) - 3 * (-((s : ℕ) : ℤ)) - 1 =
        (n : ℤ) + (3 * r + 2 : ℕ) := by
    dsimp [s]
    push_cast
    ring
  rw [hsecond, hfirst, gaussianZ_center_symm, gaussianZ_center_symm]

private theorem centeredGaussian_eq_zero_of_lt
    (q : ℂ) (n k : ℕ) (hk : n < k) :
    centeredGaussian q n k = 0 := by
  unfold centeredGaussian gaussianZ
  exact RNotesQseries.PartII.Ch07.gBz_neg q (2 * n)
    ((n : ℤ) - (k : ℤ)) (by omega)

private lemma sum_range_three_mul (f : ℕ → ℂ) (M : ℕ) :
    ∑ k ∈ Finset.range (3 * M), f k =
      ∑ r ∈ Finset.range M, (f (3 * r) + f (3 * r + 1) + f (3 * r + 2)) := by
  induction M with
  | zero => simp
  | succ M ih =>
      rw [show 3 * (M + 1) = 3 * M + 3 by ring,
        Finset.sum_range_add, ih, Finset.sum_range_succ]
      simp only [Finset.sum_range_succ, Finset.sum_range_zero]
      ring

private lemma sum_Icc_symmetric (f : ℤ → ℂ) (M : ℕ) :
    ∑ j ∈ Finset.Icc (-((M : ℕ) : ℤ)) (M : ℤ), f j =
      f 0 + ∑ r ∈ Finset.range M,
        (f ((r + 1 : ℕ) : ℤ) + f (-((r + 1 : ℕ) : ℤ))) := by
  induction M with
  | zero => simp
  | succ M ih =>
      have hset :
          Finset.Icc (-(((M + 1 : ℕ) : ℕ) : ℤ)) ((M + 1 : ℕ) : ℤ) =
            insert (-((M + 1 : ℕ) : ℤ))
              (insert ((M + 1 : ℕ) : ℤ)
                (Finset.Icc (-(M : ℤ)) (M : ℤ))) := by
        ext j
        simp only [Finset.mem_Icc, Finset.mem_insert]
        constructor
        · intro hj
          by_cases hleft : j = -((M + 1 : ℕ) : ℤ)
          · exact Or.inl hleft
          · right
            by_cases hright : j = ((M + 1 : ℕ) : ℤ)
            · exact Or.inl hright
            · exact Or.inr (by omega)
        · rintro (rfl | rfl | hj) <;> omega
      rw [hset, Finset.sum_insert, Finset.sum_insert, ih,
        Finset.sum_range_succ]
      · ring
      · simp only [Finset.mem_Icc]
        omega
      · simp only [Finset.mem_insert, Finset.mem_Icc, not_or]
        constructor <;> omega

private noncomputable def a3AlphaCarry
    (q : ℂ) (n r : ℕ) : ℂ :=
  if r = 0 then 0
  else q ^ (6 * r ^ 2 - 2 * r) * centeredGaussian q n (3 * r)

private theorem a3Alpha_block (q : ℂ) (n r : ℕ) :
    a3Alpha q (3 * r) * centeredGaussian q n (3 * r) +
        a3Alpha q (3 * r + 1) * centeredGaussian q n (3 * r + 1) +
        a3Alpha q (3 * r + 2) * centeredGaussian q n (3 * r + 2) =
      a3Term q n (r : ℤ) + a3Term q n (-((r + 1 : ℕ) : ℤ)) +
        a3AlphaCarry q n r - a3AlphaCarry q n (r + 1) := by
  cases r with
  | zero =>
      rw [a3Term_natCast, a3Term_negSucc]
      norm_num [a3Alpha, a3AlphaCarry]
      ring
  | succ r =>
      rw [a3Alpha_three_mul_succ, a3Alpha_three_mul_add_one,
        a3Alpha_three_mul_add_two,
        a3Term_natCast, a3Term_negSucc]
      simp only [a3AlphaCarry]
      rw [if_neg (by omega : r + 1 ≠ 0),
        if_neg (by omega : r + 1 + 1 ≠ 0)]
      ring

private lemma sum_range_int_pair_shift (f : ℤ → ℂ) (M : ℕ) :
    ∑ r ∈ Finset.range (M + 1),
        (f (r : ℤ) + f (-((r + 1 : ℕ) : ℤ))) =
      f 0 + ∑ r ∈ Finset.range M,
        (f ((r + 1 : ℕ) : ℤ) + f (-((r + 1 : ℕ) : ℤ))) +
          f (-((M + 1 : ℕ) : ℤ)) := by
  rw [Finset.sum_add_distrib, Finset.sum_range_succ',
    Finset.sum_range_succ, Finset.sum_add_distrib]
  ring

private theorem a3Term_blocks_eq_finite (q : ℂ) (n : ℕ) :
    ∑ r ∈ Finset.range (n + 3),
        (a3Term q n (r : ℤ) + a3Term q n (-((r + 1 : ℕ) : ℤ))) =
      a3FiniteSum q n := by
  rw [show n + 3 = (n + 2) + 1 by omega,
    sum_range_int_pair_shift]
  have hsymmetric := sum_Icc_symmetric (a3Term q n) (n + 2)
  have hfinite :
      a3FiniteSum q n =
        a3Term q n 0 + ∑ r ∈ Finset.range (n + 2),
          (a3Term q n ((r + 1 : ℕ) : ℤ) +
            a3Term q n (-((r + 1 : ℕ) : ℤ))) := by
    unfold a3FiniteSum a3Range
    convert hsymmetric using 1 <;> (try rfl) <;> push_cast <;> ring
  rw [← hfinite]
  rw [a3Term_left_zero q n (-((n + 2 + 1 : ℕ) : ℤ)) (by omega)]
  ring

private theorem a3AlphaCarry_zero (q : ℂ) (n : ℕ) :
    a3AlphaCarry q n 0 = 0 := by
  simp [a3AlphaCarry]

private theorem a3AlphaCarry_far (q : ℂ) (n : ℕ) :
    a3AlphaCarry q n (n + 3) = 0 := by
  rw [a3AlphaCarry, if_neg (by omega : n + 3 ≠ 0),
    centeredGaussian_eq_zero_of_lt q n (3 * (n + 3)) (by omega), mul_zero]

/-- The finite Bailey alpha polynomial before division by `(q;q)_{2n}`. -/
private noncomputable def a3AlphaPolynomial (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    a3Alpha q k * centeredGaussian q n k

private theorem a3AlphaPolynomial_eq_pow
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a3AlphaPolynomial q n = q ^ n := by
  have hsubset : Finset.range (n + 1) ⊆ Finset.range (3 * (n + 3)) := by
    intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  have hextend :
      (∑ k ∈ Finset.range (n + 1),
          a3Alpha q k * centeredGaussian q n k) =
        ∑ k ∈ Finset.range (3 * (n + 3)),
          a3Alpha q k * centeredGaussian q n k := by
    apply Finset.sum_subset hsubset
    intro k hkWide hkNarrow
    simp only [Finset.mem_range, not_lt] at hkNarrow
    rw [centeredGaussian_eq_zero_of_lt q n k (by omega), mul_zero]
  rw [a3AlphaPolynomial, hextend, sum_range_three_mul]
  calc
    _ = ∑ r ∈ Finset.range (n + 3),
          ((a3Term q n (r : ℤ) +
              a3Term q n (-((r + 1 : ℕ) : ℤ))) +
            (a3AlphaCarry q n r - a3AlphaCarry q n (r + 1))) := by
        apply Finset.sum_congr rfl
        intro r hr
        rw [a3Alpha_block]
        ring
    _ = (∑ r ∈ Finset.range (n + 3),
          (a3Term q n (r : ℤ) +
            a3Term q n (-((r + 1 : ℕ) : ℤ)))) +
          ∑ r ∈ Finset.range (n + 3),
            (a3AlphaCarry q n r - a3AlphaCarry q n (r + 1)) := by
        rw [Finset.sum_add_distrib]
    _ = a3FiniteSum q n := by
        rw [a3Term_blocks_eq_finite, Finset.sum_range_sub',
          a3AlphaCarry_zero, a3AlphaCarry_far]
        ring
    _ = q ^ n := a3FiniteSum_eq_pow q hq n

private theorem centeredGaussian_eq_gaussianBinomial
    (q : ℂ) (n k : ℕ) (hk : k ≤ n) :
    centeredGaussian q n k =
      Upstream.gaussianBinomial q (2 * n) (n - k) := by
  unfold centeredGaussian gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_eq q (2 * n)
      ((n : ℤ) - (k : ℤ)) (by omega) (by omega)]
  congr 1
  omega

/-- The beta side of Slater's A(3) Bailey pair, written without hiding its
finite kernel. -/
private noncomputable def a3BetaSum (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    a3Alpha q k /
      (Upstream.finiteQPoch q q (n - k) *
        Upstream.finiteQPoch q q (n + k))

private theorem a3Beta_kernel_mul (q : ℂ) (hq : chapterDomain q)
    (n k : ℕ) (hk : k ≤ n) :
    Upstream.finiteQPoch q q (2 * n) *
        (a3Alpha q k /
          (Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch q q (n + k))) =
      a3Alpha q k * centeredGaussian q n k := by
  have hleft := finiteEulerPochhammer_ne_zero q hq (n - k)
  have hright := finiteEulerPochhammer_ne_zero q hq (n + k)
  have hgauss :
      Upstream.gaussianBinomial q (2 * n) (n - k) *
          Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch q q (n + k) =
        Upstream.finiteQPoch q q (2 * n) := by
    have h := Upstream.gaussianBinomial_mul_finiteQPochhammer
      q (2 * n) (n - k) (by omega)
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer,
      show 2 * n - (n - k) = n + k by omega] using h
  rw [centeredGaussian_eq_gaussianBinomial q n k hk]
  rw [← hgauss]
  field_simp [hleft, hright]

private theorem a3BetaSum_mul (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Upstream.finiteQPoch q q (2 * n) * a3BetaSum q n = q ^ n := by
  rw [a3BetaSum, Finset.mul_sum]
  calc
    _ = a3AlphaPolynomial q n := by
      unfold a3AlphaPolynomial
      apply Finset.sum_congr rfl
      intro k hk
      exact a3Beta_kernel_mul q hq n k (by simpa using hk)
    _ = q ^ n := a3AlphaPolynomial_eq_pow q hq n

private theorem a3BetaSum_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a3BetaSum q n = q ^ n / Upstream.finiteQPoch q q (2 * n) := by
  apply (eq_div_iff (finiteEulerPochhammer_ne_zero q hq (2 * n))).2
  rw [mul_comm]
  exact a3BetaSum_mul q hq n

/-! ## The limiting Bailey sum -/

private theorem backwardTriangular_add_two (j k : ℕ) :
    Chapter01.Entry_1_6_1.backwardTriangular (j + k) =
      Chapter01.Entry_1_6_1.backwardTriangular j +
        Chapter01.Entry_1_6_1.backwardTriangular k + j * k := by
  have hjForward := RNotesQseries.two_mul_triangular j
  have hkForward := RNotesQseries.two_mul_triangular k
  have hjkForward := RNotesQseries.two_mul_triangular (j + k)
  have hjShift := Chapter01.Entry_1_6_1.backwardTriangular_add j
  have hkShift := Chapter01.Entry_1_6_1.backwardTriangular_add k
  have hjkShift := Chapter01.Entry_1_6_1.backwardTriangular_add (j + k)
  nlinarith

private theorem summable_norm_pow_backwardTriangular
    (q : ℂ) (hq : chapterDomain q) :
    Summable (fun n : ℕ =>
      ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular n‖) := by
  have htheta := (summable_thetaNatTerm 1 q hq).norm
  simpa [thetaNatTerm, Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right] using htheta

private theorem norm_a3Alpha_le_two
    (q : ℂ) (hq : chapterDomain q) (k : ℕ) :
    ‖a3Alpha q k‖ ≤ 2 := by
  have hpow (m : ℕ) : ‖q ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  unfold a3Alpha
  split
  · split
    · simp
    · calc
        ‖q ^ (6 * (k / 3) ^ 2 + 2 * (k / 3)) +
            q ^ (6 * (k / 3) ^ 2 - 2 * (k / 3))‖ ≤
            ‖q ^ (6 * (k / 3) ^ 2 + 2 * (k / 3))‖ +
              ‖q ^ (6 * (k / 3) ^ 2 - 2 * (k / 3))‖ := norm_add_le _ _
        _ ≤ 1 + 1 := add_le_add (hpow _) (hpow _)
        _ = 2 := by norm_num
  · simp only [norm_neg]
    exact (hpow _).trans (by norm_num)
  · simp only [norm_neg]
    exact (hpow _).trans (by norm_num)

/-- The absolutely convergent double kernel obtained by inserting the A(3)
Bailey relation into Slater's limiting sum. -/
private noncomputable def a3DoubleTerm (q : ℂ) (k s : ℕ) : ℂ :=
  a3Alpha q k * Upstream.finiteQPoch (-q) q (k + s) *
      q ^ Chapter01.Entry_1_6_1.backwardTriangular (k + s) /
    (Upstream.finiteQPoch q q s *
      Upstream.finiteQPoch q q (2 * k + s))

private theorem a3DoubleTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (a3DoubleTerm q)) := by
  obtain ⟨Cneg, hCneg⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  have heulerInf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv, hCinv⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq heulerInf
  have hCneg0 : 0 ≤ Cneg :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans (hCneg 0)
  have hCinv0 : 0 ≤ Cinv :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv 0)
  have hback := summable_norm_pow_backwardTriangular q hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (2 * Cneg * Cinv * Cinv) *
        (‖q ^ Chapter01.Entry_1_6_1.backwardTriangular p.1‖ *
          ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular p.2‖)) :=
    (hback.mul_of_nonneg hback (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).mul_left (2 * Cneg * Cinv * Cinv)
  apply hmajor.of_norm_bounded
  rintro ⟨k, s⟩
  have hqpow :
      ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular (k + s)‖ ≤
        ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular k‖ *
          ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular s‖ := by
    simp only [norm_pow, ← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    rw [backwardTriangular_add_two]
    omega
  rw [Function.uncurry_apply_pair, a3DoubleTerm, div_eq_mul_inv, mul_inv]
  simp only [norm_mul]
  calc
    ‖a3Alpha q k‖ * ‖Upstream.finiteQPoch (-q) q (k + s)‖ *
          ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular (k + s)‖ *
        (‖(Upstream.finiteQPoch q q s)⁻¹‖ *
          ‖(Upstream.finiteQPoch q q (2 * k + s))⁻¹‖) ≤
        2 * Cneg *
          (‖q ^ Chapter01.Entry_1_6_1.backwardTriangular k‖ *
            ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular s‖) *
          (Cinv * Cinv) := by
      gcongr
      · exact norm_a3Alpha_le_two q hq k
      · exact hCneg (k + s)
      · exact hCinv s
      · exact hCinv (2 * k + s)
    _ = (2 * Cneg * Cinv * Cinv) *
          (‖q ^ Chapter01.Entry_1_6_1.backwardTriangular k‖ *
            ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular s‖) := by ring

private theorem a3Antidiagonal_eq_slaterTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a3DoubleTerm q p.1 p.2) =
      slaterTerm q n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    (∑ k ∈ Finset.range n.succ,
        a3DoubleTerm q (k, n - k).1 (k, n - k).2) =
        Upstream.finiteQPoch (-q) q n *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular n *
            a3BetaSum q n := by
      rw [a3BetaSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using hk
      unfold a3DoubleTerm
      rw [show k + (n - k) = n by omega,
        show 2 * k + (n - k) = n + k by omega]
      ring
    _ = slaterTerm q n := by
      rw [a3BetaSum_eq q hq n, slaterTerm]
      have hpower :
          q ^ Chapter01.Entry_1_6_1.backwardTriangular n * q ^ n =
            q ^ RNotesQseries.triangular n := by
        rw [← pow_add, Chapter01.Entry_1_6_1.backwardTriangular_add]
      simp only [div_eq_mul_inv]
      calc
        Upstream.finiteQPoch (-q) q n *
              q ^ Chapter01.Entry_1_6_1.backwardTriangular n *
              (q ^ n * (Upstream.finiteQPoch q q (2 * n))⁻¹) =
            Upstream.finiteQPoch (-q) q n *
              (q ^ Chapter01.Entry_1_6_1.backwardTriangular n * q ^ n) *
              (Upstream.finiteQPoch q q (2 * n))⁻¹ := by ring
        _ = _ := by rw [hpower]

private theorem a3DoubleSeries_eq_slaterSeries
    (q : ℂ) (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, a3DoubleTerm q p.1 p.2) = slaterSeries q := by
  have hdouble : Summable (fun p : ℕ × ℕ =>
      a3DoubleTerm q p.1 p.2) := by
    first | exact a3DoubleTerm_summable q hq | (have hsimpa_aux := a3DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := a3DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using a3DoubleTerm_summable q hq) | simpa [Function.uncurry_apply_pair] using a3DoubleTerm_summable q hq
  calc
    (∑' p : ℕ × ℕ, a3DoubleTerm q p.1 p.2) =
        ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          a3DoubleTerm q p.1 p.2 :=
      Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hdouble
    _ = ∑' n : ℕ, slaterTerm q n :=
      tsum_congr (a3Antidiagonal_eq_slaterTerm q hq)
    _ = slaterSeries q := rfl

private noncomputable def a3GaussA (q : ℂ) (k : ℕ) : ℂ :=
  q⁻¹ * q ^ k

private theorem a3GaussA_ne_zero (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    a3GaussA q k ≠ 0 :=
  mul_ne_zero (inv_ne_zero hq0) (pow_ne_zero k hq0)

private theorem a3GaussA_mul_q (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    a3GaussA q k * q = q ^ k := by
  unfold a3GaussA
  field_simp [hq0]

private theorem a3Gauss_ratio (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    -(q ^ (2 * k) / a3GaussA q k) = -q ^ (k + 1) := by
  unfold a3GaussA
  field_simp [hq0, pow_ne_zero k hq0]
  rw [pow_add, pow_mul]
  ring

private theorem a3Gauss_power (q : ℂ) (hq0 : q ≠ 0)
    (k s : ℕ) :
    a3GaussA q k ^ s * q ^ RNotesQseries.triangular s =
      q ^ (Chapter01.Entry_1_6_1.backwardTriangular s + k * s) := by
  have hqs : q ^ s ≠ 0 := pow_ne_zero s hq0
  unfold a3GaussA
  rw [mul_pow, inv_pow, ← pow_mul]
  have htri : q ^ RNotesQseries.triangular s =
      q ^ Chapter01.Entry_1_6_1.backwardTriangular s * q ^ s := by
    rw [← pow_add, Chapter01.Entry_1_6_1.backwardTriangular_add]
  rw [htri, pow_add]
  field_simp [hqs]

private theorem a3Gauss_denominatorAdmissible
    (q : ℂ) (hq : chapterDomain q) (k : ℕ) :
    Chapter01.Entry_1_3_2.DenominatorAdmissible (q ^ (2 * k)) q := by
  intro s
  have hparameter : ‖q ^ (2 * k) * q‖ < 1 := by
    rw [show q ^ (2 * k) * q = q ^ (2 * k + 1) by rw [pow_succ]]
    exact norm_q_pow_lt_one q hq (2 * k + 1) (by omega)
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ (2 * k) * q) q hparameter hq s

private noncomputable def a3RowPrefactor (q : ℂ) (k : ℕ) : ℂ :=
  a3Alpha q k * Upstream.finiteQPoch (-q) q k *
      q ^ Chapter01.Entry_1_6_1.backwardTriangular k /
    Upstream.finiteQPoch q q (2 * k)

private theorem a3DoubleTerm_eq_rowTerm
    (q : ℂ) (hq0 : q ≠ 0) (k s : ℕ) :
    a3DoubleTerm q k s =
      a3RowPrefactor q k *
        Chapter01.Entry_1_3_2.literalTerm
          (a3GaussA q k) (q ^ (2 * k)) q s := by
  have hnegSplit := finiteQPoch_add (-q) q k s
  have hposSplit := finiteQPoch_add q q (2 * k) s
  have hpower := a3Gauss_power q hq0 k s
  rw [a3DoubleTerm, a3RowPrefactor,
    Chapter01.Entry_1_3_2.literalTerm]
  rw [show -q ^ (2 * k) / a3GaussA q k =
      -(q ^ (2 * k) / a3GaussA q k) by ring,
    a3Gauss_ratio q hq0 k, backwardTriangular_add_two]
  rw [show Upstream.finiteQPoch (-q ^ (k + 1)) q s *
          a3GaussA q k ^ s * q ^ RNotesQseries.triangular s =
        Upstream.finiteQPoch (-q ^ (k + 1)) q s *
          (a3GaussA q k ^ s * q ^ RNotesQseries.triangular s) by ring,
    hpower]
  rw [hnegSplit, hposSplit]
  simp only [show -q * q ^ k = -q ^ (k + 1) by rw [pow_succ']; ring,
    show q * q ^ (2 * k) = q ^ (2 * k + 1) by rw [pow_succ']]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem a3Row_eq_qGaussSeries
    (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' s : ℕ, a3DoubleTerm q k s) =
      a3RowPrefactor q k *
        Chapter01.Entry_1_3_2.series
          (a3GaussA q k) (q ^ (2 * k)) q := by
  calc
    (∑' s : ℕ, a3DoubleTerm q k s) =
        ∑' s : ℕ, a3RowPrefactor q k *
          Chapter01.Entry_1_3_2.literalTerm
            (a3GaussA q k) (q ^ (2 * k)) q s :=
      tsum_congr (a3DoubleTerm_eq_rowTerm q hq0 k)
    _ = a3RowPrefactor q k *
        (∑' s : ℕ, Chapter01.Entry_1_3_2.literalTerm
          (a3GaussA q k) (q ^ (2 * k)) q s) := by
      rw [tsum_mul_left]
    _ = _ := by
      rw [Chapter01.Entry_1_3_2.tsum_literalTerm_eq_series
        (a3GaussA q k) (q ^ (2 * k)) q (a3GaussA_ne_zero q hq0 k)]

private theorem a3Row_eq_closed
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' s : ℕ, a3DoubleTerm q k s) =
      qPochhammerInfinity (-q) q / qPochhammerInfinity q q *
        (a3Alpha q k *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular k * (1 + q ^ k)) := by
  have hcross := Chapter01.Entry_1_3_2.crossMultiplied
    (a3GaussA q k) (q ^ (2 * k)) q hq
    (a3GaussA_ne_zero q hq0 k)
    (a3Gauss_denominatorAdmissible q hq k)
  rw [Chapter01.Entry_1_3_2.crossMultipliedStatement] at hcross
  have hnegA : -a3GaussA q k * q = -q ^ k := by
    rw [neg_mul, a3GaussA_mul_q q hq0 k]
  rw [hnegA,
    show q ^ (2 * k) * q = q ^ (2 * k + 1) by rw [pow_succ]] at hcross
  have hposSplit := qPochhammerInfinity_eq_finite_mul_shift q q hq (2 * k)
  have hposSplit' :
      qPochhammerInfinity q q =
        Upstream.finiteQPoch q q (2 * k) *
          qPochhammerInfinity (q ^ (2 * k + 1)) q := by
    simpa only [show q * q ^ (2 * k) = q ^ (2 * k + 1) by rw [pow_succ']]
      using hposSplit
  have hnegSplit := qPochhammerInfinity_eq_finite_mul_shift (-q) q hq k
  have hnegSplit' :
      qPochhammerInfinity (-q) q =
        Upstream.finiteQPoch (-q) q k *
          qPochhammerInfinity (-q ^ (k + 1)) q := by
    simpa only [show -q * q ^ k = -q ^ (k + 1) by rw [pow_succ']; ring]
      using hnegSplit
  have htailSplit :=
    qPochhammerInfinity_eq_finite_mul_shift (-q ^ k) q hq 1
  have htailSplit' :
      qPochhammerInfinity (-q ^ k) q =
        (1 + q ^ k) * qPochhammerInfinity (-q ^ (k + 1)) q := by
    simpa [Upstream.finiteQPoch, pow_succ] using htailSplit
  have hnegRelation :
      Upstream.finiteQPoch (-q) q k *
          qPochhammerInfinity (-q ^ k) q =
        qPochhammerInfinity (-q) q * (1 + q ^ k) := by
    rw [htailSplit', hnegSplit']
    ring
  have hfinite := finiteEulerPochhammer_ne_zero q hq (2 * k)
  have heuler := eulerPochhammerInfinity_ne_zero q hq
  have hratio :
      Upstream.finiteQPoch (-q) q k /
          Upstream.finiteQPoch q q (2 * k) *
            Chapter01.Entry_1_3_2.series
              (a3GaussA q k) (q ^ (2 * k)) q =
        (qPochhammerInfinity (-q) q * (1 + q ^ k)) /
          qPochhammerInfinity q q := by
    apply (eq_div_iff heuler).2
    rw [hposSplit']
    field_simp [hfinite]
    calc
      Upstream.finiteQPoch (-q) q k *
            Chapter01.Entry_1_3_2.series
              (a3GaussA q k) (q ^ (2 * k)) q *
            qPochhammerInfinity (q ^ (2 * k + 1)) q =
          Upstream.finiteQPoch (-q) q k *
            (qPochhammerInfinity (q ^ (2 * k + 1)) q *
              Chapter01.Entry_1_3_2.series
                (a3GaussA q k) (q ^ (2 * k)) q) := by ring
      _ = Upstream.finiteQPoch (-q) q k *
            qPochhammerInfinity (-q ^ k) q := by rw [hcross]
      _ = qPochhammerInfinity (-q) q * (1 + q ^ k) := hnegRelation
  rw [a3Row_eq_qGaussSeries q hq0 k, a3RowPrefactor]
  simp only [div_eq_mul_inv]
  rw [show a3Alpha q k * Upstream.finiteQPoch (-q) q k *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular k *
          (Upstream.finiteQPoch q q (2 * k))⁻¹ *
          Chapter01.Entry_1_3_2.series
            (a3GaussA q k) (q ^ (2 * k)) q =
        (a3Alpha q k *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular k) *
          (Upstream.finiteQPoch (-q) q k /
            Upstream.finiteQPoch q q (2 * k) *
              Chapter01.Entry_1_3_2.series
                (a3GaussA q k) (q ^ (2 * k)) q) by
      simp only [div_eq_mul_inv]; ring,
    hratio]
  ring

private noncomputable def a3Weight (q : ℂ) (k : ℕ) : ℂ :=
  q ^ Chapter01.Entry_1_6_1.backwardTriangular k * (1 + q ^ k)

private noncomputable def a3WeightedAlphaTerm (q : ℂ) (k : ℕ) : ℂ :=
  a3Alpha q k * a3Weight q k

private noncomputable def a3PositiveTerm (q : ℂ) (r : ℕ) : ℂ :=
  q ^ (6 * r ^ 2 + 2 * r) *
    (a3Weight q (3 * r) - a3Weight q (3 * r + 1))

private noncomputable def a3NegativeTerm (q : ℂ) (r : ℕ) : ℂ :=
  q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1)) *
    (a3Weight q (3 * (r + 1)) - a3Weight q (3 * r + 2))

private noncomputable def a3ThetaCarry (q : ℂ) (r : ℕ) : ℂ :=
  if r = 0 then 0
  else q ^ (6 * r ^ 2 - 2 * r) * a3Weight q (3 * r)

private theorem a3WeightedAlpha_block (q : ℂ) (r : ℕ) :
    a3WeightedAlphaTerm q (3 * r) +
        a3WeightedAlphaTerm q (3 * r + 1) +
        a3WeightedAlphaTerm q (3 * r + 2) =
      a3PositiveTerm q r + a3NegativeTerm q r +
        a3ThetaCarry q r - a3ThetaCarry q (r + 1) := by
  cases r with
  | zero =>
      norm_num [a3WeightedAlphaTerm, a3PositiveTerm, a3NegativeTerm,
        a3ThetaCarry, a3Alpha]
      ring
  | succ r =>
      rw [a3WeightedAlphaTerm, a3WeightedAlphaTerm,
        a3WeightedAlphaTerm,
        a3Alpha_three_mul_succ, a3Alpha_three_mul_add_one,
        a3Alpha_three_mul_add_two]
      simp only [a3PositiveTerm, a3NegativeTerm, a3ThetaCarry,
        if_neg (by omega : r + 1 ≠ 0),
        if_neg (by omega : r + 1 + 1 ≠ 0)]
      ring

private theorem a3WeightedAlphaTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (a3WeightedAlphaTerm q) := by
  by_cases hq0 : q = 0
  · subst q
    apply summable_of_ne_finset_zero (s := Finset.range 2)
    intro k hk
    have hk2 : 2 ≤ k := by simpa only [Finset.mem_range, not_lt] using hk
    have hback : 0 < Chapter01.Entry_1_6_1.backwardTriangular k := by
      rw [Chapter01.Entry_1_6_1.backwardTriangular,
        ← Nat.choose_two_right]
      exact Nat.choose_pos hk2
    rw [a3WeightedAlphaTerm, a3Weight, zero_pow (ne_of_gt hback),
      zero_mul, mul_zero]
  have hdouble : Summable (fun p : ℕ × ℕ =>
      a3DoubleTerm q p.1 p.2) := by
    first | exact a3DoubleTerm_summable q hq | (have hsimpa_aux := a3DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := a3DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using a3DoubleTerm_summable q hq) | simpa [Function.uncurry_apply_pair] using a3DoubleTerm_summable q hq
  have hrows : Summable (fun k : ℕ => ∑' s : ℕ, a3DoubleTerm q k s) :=
    hdouble.prod
  have hneg := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
  have heuler := eulerPochhammerInfinity_ne_zero q hq
  have hfactor : qPochhammerInfinity (-q) q /
      qPochhammerInfinity q q ≠ 0 := div_ne_zero hneg heuler
  have hscaled : Summable (fun k : ℕ =>
      (qPochhammerInfinity (-q) q / qPochhammerInfinity q q) *
        a3WeightedAlphaTerm q k) := by
    apply hrows.congr
    intro k
    rw [a3Row_eq_closed q hq hq0 k]
    simp only [a3WeightedAlphaTerm, a3Weight]
    ring
  exact (summable_mul_left_iff hfactor).mp hscaled

private theorem a3WeightedAlpha_tsum_blocks
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, a3WeightedAlphaTerm q k) =
      ∑' r : ℕ,
        (a3WeightedAlphaTerm q (3 * r) +
          a3WeightedAlphaTerm q (3 * r + 1) +
          a3WeightedAlphaTerm q (3 * r + 2)) := by
  let e : (ℕ × Fin 3) ≃ ℕ := (Nat.divModEquiv 3).symm
  have hw := a3WeightedAlphaTerm_summable q hq
  have hprod : Summable (fun p : ℕ × Fin 3 =>
      a3WeightedAlphaTerm q (p.1 * 3 + p.2)) := by
    simpa [e, Function.comp_def] using
      (e.summable_iff (f := a3WeightedAlphaTerm q)).mpr hw
  calc
    (∑' k : ℕ, a3WeightedAlphaTerm q k) =
        ∑' p : ℕ × Fin 3,
          a3WeightedAlphaTerm q (p.1 * 3 + p.2) := by
      simpa [e] using (e.tsum_eq (a3WeightedAlphaTerm q)).symm
    _ = ∑' r : ℕ, ∑' i : Fin 3,
          a3WeightedAlphaTerm q (r * 3 + i) := hprod.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro r
      rw [tsum_fintype, Fin.sum_univ_three]
      norm_num
      ring

private theorem a3PositiveTerm_formula (q : ℂ) (r : ℕ) :
    a3PositiveTerm q r =
      q ^ (6 * r ^ 2 + 2 * r +
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r)) *
        (1 - q ^ (6 * r + 1)) := by
  have hback :
      Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 1) =
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r) + 3 * r := by
    first | exact backwardTriangular_add_two (3 * r) 1 | (have hsimpa_aux := backwardTriangular_add_two (3 * r) 1; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := backwardTriangular_add_two (3 * r) 1; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using backwardTriangular_add_two (3 * r) 1
  have hcross : q ^ (3 * r) * q ^ (3 * r + 1) = q ^ (6 * r + 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hout :
      q ^ (6 * r ^ 2 + 2 * r) *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r) =
        q ^ (6 * r ^ 2 + 2 * r +
          Chapter01.Entry_1_6_1.backwardTriangular (3 * r)) := by
    rw [← pow_add]
  have hcurrent : a3Weight q (3 * r) =
      q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r) *
        (1 + q ^ (3 * r)) := rfl
  have hnext : a3Weight q (3 * r + 1) =
      q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r) *
        q ^ (3 * r) * (1 + q ^ (3 * r + 1)) := by
    rw [a3Weight, hback, pow_add]
  rw [a3PositiveTerm, hcurrent, hnext]
  calc
    q ^ (6 * r ^ 2 + 2 * r) *
        (q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r) *
              (1 + q ^ (3 * r)) -
          q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r) *
              q ^ (3 * r) * (1 + q ^ (3 * r + 1))) =
      (q ^ (6 * r ^ 2 + 2 * r) *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r)) *
        (1 - q ^ (3 * r) * q ^ (3 * r + 1)) := by ring
    _ = _ := by rw [hcross, hout]

private theorem a3NegativeTerm_formula (q : ℂ) (r : ℕ) :
    a3NegativeTerm q r =
      -q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1) +
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2)) *
        (1 - q ^ (6 * (r + 1) - 1)) := by
  have hindex : 3 * (r + 1) = 3 * r + 2 + 1 := by omega
  have hback :
      Chapter01.Entry_1_6_1.backwardTriangular (3 * (r + 1)) =
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2) +
          (3 * r + 2) := by
    rw [hindex]
    first | exact backwardTriangular_add_two (3 * r + 2) 1 | (have hsimpa_aux := backwardTriangular_add_two (3 * r + 2) 1; simp at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := backwardTriangular_add_two (3 * r + 2) 1; simp at hsimpa_aux ⊢; exact hsimpa_aux) | simpa using backwardTriangular_add_two (3 * r + 2) 1
  have hcross :
      q ^ (3 * r + 2) * q ^ (3 * (r + 1)) =
        q ^ (6 * (r + 1) - 1) := by
    rw [← pow_add]
    congr 1
    omega
  have hout :
      q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1)) *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2) =
        q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1) +
          Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2)) := by
    rw [← pow_add]
  have hnext : a3Weight q (3 * (r + 1)) =
      q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2) *
        q ^ (3 * r + 2) * (1 + q ^ (3 * (r + 1))) := by
    rw [a3Weight, hback, pow_add]
  have hprevious : a3Weight q (3 * r + 2) =
      q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2) *
        (1 + q ^ (3 * r + 2)) := rfl
  rw [a3NegativeTerm, hnext, hprevious]
  calc
    q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1)) *
        (q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2) *
              q ^ (3 * r + 2) * (1 + q ^ (3 * (r + 1))) -
          q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2) *
              (1 + q ^ (3 * r + 2))) =
      -(q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1)) *
          q ^ Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2)) *
        (1 - q ^ (3 * r + 2) * q ^ (3 * (r + 1))) := by ring
    _ = _ := by rw [hcross, hout]

private theorem quintupleIndex_natCast (r : ℕ) :
    Upstream.quintupleTheoremSeriesExponentIndex (r : ℤ) =
      3 * Chapter01.Entry_1_6_1.backwardTriangular r + 2 * r := by
  cases r with
  | zero =>
      norm_num [Upstream.quintupleTheoremSeriesExponentIndex,
        RNotesQseries.PartI.Ch04.theorem44SeriesExponentIndex,
        Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      apply Int.ofNat_inj.mp
      rw [Upstream.quintupleTheoremSeriesExponentIndex_cast]
      push_cast
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have hbZ :
          2 * (Chapter01.Entry_1_6_1.backwardTriangular (r + 1) : ℤ) =
            (((r + 1 : ℕ) : ℤ)) * ((((r + 1 : ℕ) : ℤ)) - 1) := by
        simp at hb ⊢
        exact_mod_cast hb
      apply Int.ediv_eq_of_eq_mul_left (by norm_num)
      norm_num at hbZ ⊢
      linear_combination -3 * hbZ

private theorem quintupleIndex_negNatCast (s : ℕ) :
    Upstream.quintupleTheoremSeriesExponentIndex (-((s : ℕ) : ℤ)) =
      3 * Chapter01.Entry_1_6_1.backwardTriangular s + s := by
  cases s with
  | zero =>
      norm_num [Upstream.quintupleTheoremSeriesExponentIndex,
        RNotesQseries.PartI.Ch04.theorem44SeriesExponentIndex,
        Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      apply Int.ofNat_inj.mp
      rw [Upstream.quintupleTheoremSeriesExponentIndex_cast]
      push_cast
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have hbZ :
          2 * (Chapter01.Entry_1_6_1.backwardTriangular (r + 1) : ℤ) =
            (((r + 1 : ℕ) : ℤ)) * ((((r + 1 : ℕ) : ℤ)) - 1) := by
        simp at hb ⊢
        exact_mod_cast hb
      apply Int.ediv_eq_of_eq_mul_left (by norm_num)
      norm_num at hbZ ⊢
      linear_combination -3 * hbZ

private theorem quintuplePositiveExponent (r : ℕ) :
    7 * Upstream.quintupleTheoremSeriesExponentIndex (r : ℤ) =
      (6 * r ^ 2 + 2 * r +
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r)) + 3 * r := by
  rw [quintupleIndex_natCast]
  cases r with
  | zero => norm_num [Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have hb3 := Entry_3_5_3.two_mul_backwardTriangular (3 * (r + 1))
      simp at hb hb3
      rw [show 3 * (r + 1) - 1 = 3 * r + 2 by omega] at hb3
      nlinarith

private theorem quintupleNegativeExponent (r : ℕ) :
    7 * Upstream.quintupleTheoremSeriesExponentIndex
        (-(((r + 1 : ℕ) : ℤ))) =
      (6 * (r + 1) ^ 2 - 2 * (r + 1) +
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2)) +
          (3 * (r + 1) - 1) := by
  rw [quintupleIndex_negNatCast]
  have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
  have hb3 := Entry_3_5_3.two_mul_backwardTriangular (3 * r + 2)
  simp at hb
  rw [show 3 * r + 2 - 1 = 3 * r + 1 by omega] at hb3
  have hle : 2 * (r + 1) ≤ 6 * (r + 1) ^ 2 := by nlinarith
  have hsub := Nat.sub_add_cancel hle
  have hle' : 1 ≤ 3 * (r + 1) := by omega
  have hsub' := Nat.sub_add_cancel hle'
  nlinarith

private theorem quintupleTerm_natCast_eq_a3Positive
    (q : ℂ) (hq0 : q ≠ 0) (r : ℕ) :
    Upstream.quintupleTheoremSeriesTerm (q ^ 7) q⁻¹ (r : ℤ) =
      a3PositiveTerm q r := by
  rw [a3PositiveTerm_formula,
    Upstream.quintupleTheoremSeriesTerm_formula]
  have hz1 : (q⁻¹ : ℂ) ^ (3 * (r : ℤ)) = (q ^ (3 * r))⁻¹ := by
    rw [show 3 * (r : ℤ) = ((3 * r : ℕ) : ℤ) by push_cast; ring]
    simp only [zpow_natCast, inv_pow]
  have hz2 : (q⁻¹ : ℂ) ^ (-(3 * (r : ℤ)) - 1) =
      q ^ (3 * r + 1) := by
    rw [show -(3 * (r : ℤ)) - 1 = -(((3 * r + 1 : ℕ) : ℤ)) by
      push_cast; ring]
    simp only [zpow_neg, zpow_natCast, ← inv_pow, inv_inv]
  rw [hz1, hz2, ← pow_mul, quintuplePositiveExponent]
  rw [pow_add]
  field_simp [pow_ne_zero (3 * r) hq0]
  rw [← pow_add]
  congr 2
  omega

private theorem quintupleTerm_negSucc_eq_a3Negative
    (q : ℂ) (hq0 : q ≠ 0) (r : ℕ) :
    Upstream.quintupleTheoremSeriesTerm (q ^ 7) q⁻¹
        (-(((r + 1 : ℕ) : ℤ))) = a3NegativeTerm q r := by
  rw [a3NegativeTerm_formula,
    Upstream.quintupleTheoremSeriesTerm_formula]
  let s := r + 1
  have hz1 : (q⁻¹ : ℂ) ^ (3 * (-((s : ℕ) : ℤ))) = q ^ (3 * s) := by
    rw [show 3 * (-((s : ℕ) : ℤ)) = -(((3 * s : ℕ) : ℤ)) by
      push_cast; ring]
    simp only [zpow_neg, zpow_natCast, ← inv_pow, inv_inv]
  have hz2 : (q⁻¹ : ℂ) ^ (-(3 * (-((s : ℕ) : ℤ))) - 1) =
      (q ^ (3 * s - 1))⁻¹ := by
    rw [show -(3 * (-((s : ℕ) : ℤ))) - 1 = (((3 * s - 1 : ℕ) : ℤ)) by
      dsimp [s]; push_cast; omega]
    simp only [zpow_natCast, inv_pow]
  rw [show -(((r + 1 : ℕ) : ℤ)) = -((s : ℕ) : ℤ) by rfl,
    hz1, hz2, ← pow_mul, quintupleNegativeExponent]
  dsimp [s]
  rw [pow_add]
  field_simp [pow_ne_zero (3 * (r + 1) - 1) hq0]
  rw [← pow_add]
  ring_nf
  congr 2
  rw [← pow_add, ← pow_add]
  congr 1
  omega

private theorem backward_le_positiveExponent (r : ℕ) :
    Chapter01.Entry_1_6_1.backwardTriangular r ≤
      6 * r ^ 2 + 2 * r +
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r) := by
  cases r with
  | zero => simp [Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      simp at hb
      nlinarith

private theorem backward_le_negativeExponent (r : ℕ) :
    Chapter01.Entry_1_6_1.backwardTriangular r ≤
      6 * (r + 1) ^ 2 - 2 * (r + 1) +
        Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2) := by
  apply le_trans ?_ (Nat.le_add_right _ _)
  cases r with
  | zero => simp [Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      simp at hb
      have hle : 2 * (r + 2) ≤ 6 * (r + 2) ^ 2 := by nlinarith
      have hsub := Nat.sub_add_cancel hle
      nlinarith

private theorem summable_qpow_one_sub_of_backward_le
    (q : ℂ) (hq : chapterDomain q) (e m : ℕ → ℕ)
    (he : ∀ r, Chapter01.Entry_1_6_1.backwardTriangular r ≤ e r) :
    Summable (fun r : ℕ => q ^ e r * (1 - q ^ m r)) := by
  have hback := summable_norm_pow_backwardTriangular q hq
  have hmajor : Summable (fun r : ℕ =>
      2 * ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular r‖) :=
    hback.mul_left 2
  apply hmajor.of_norm_bounded
  intro r
  have hfactor : ‖1 - q ^ m r‖ ≤ 2 := by
    calc
      ‖1 - q ^ m r‖ ≤ ‖(1 : ℂ)‖ + ‖q ^ m r‖ := norm_sub_le _ _
      _ ≤ 1 + 1 := by
        rw [norm_one, norm_pow]
        gcongr
        exact pow_le_one₀ (norm_nonneg q) hq.le
      _ = 2 := by norm_num
  have hpower : ‖q ^ e r‖ ≤
      ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular r‖ := by
    simp only [norm_pow]
    exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he r)
  rw [norm_mul]
  nlinarith [norm_nonneg (q ^ e r),
    norm_nonneg (q ^ Chapter01.Entry_1_6_1.backwardTriangular r)]

private theorem a3PositiveTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (a3PositiveTerm q) := by
  apply (summable_qpow_one_sub_of_backward_le q hq
    (fun r => 6 * r ^ 2 + 2 * r +
      Chapter01.Entry_1_6_1.backwardTriangular (3 * r))
    (fun r => 6 * r + 1) backward_le_positiveExponent).congr
  intro r
  exact (a3PositiveTerm_formula q r).symm

private theorem a3NegativeTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (a3NegativeTerm q) := by
  have h := summable_qpow_one_sub_of_backward_le q hq
    (fun r => 6 * (r + 1) ^ 2 - 2 * (r + 1) +
      Chapter01.Entry_1_6_1.backwardTriangular (3 * r + 2))
    (fun r => 6 * (r + 1) - 1) backward_le_negativeExponent
  apply h.neg.congr
  intro r
  rw [a3NegativeTerm_formula]
  ring

private theorem a3ThetaCarry_tendsto_zero
    (q : ℂ) (hq : chapterDomain q) :
    Tendsto (a3ThetaCarry q) atTop (nhds 0) := by
  have hback := summable_norm_pow_backwardTriangular q hq
  apply squeeze_zero_norm (a := fun r : ℕ =>
    2 * ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular r‖)
  · intro r
    cases r with
    | zero => simp [a3ThetaCarry]
    | succ r =>
        have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
        simp at hb
        have hle : 2 * (r + 1) ≤ 6 * (r + 1) ^ 2 := by nlinarith
        have hsub := Nat.sub_add_cancel hle
        have hexponent :
            Chapter01.Entry_1_6_1.backwardTriangular (r + 1) ≤
              6 * (r + 1) ^ 2 - 2 * (r + 1) := by
          nlinarith
        have hpower :
            ‖q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1) +
              Chapter01.Entry_1_6_1.backwardTriangular (3 * (r + 1)))‖ ≤
              ‖q ^ Chapter01.Entry_1_6_1.backwardTriangular (r + 1)‖ := by
          simp only [norm_pow]
          apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
          exact hexponent.trans (Nat.le_add_right _ _)
        have hfactor : ‖1 + q ^ (3 * (r + 1))‖ ≤ 2 := by
          calc
            _ ≤ ‖(1 : ℂ)‖ + ‖q ^ (3 * (r + 1))‖ := norm_add_le _ _
            _ ≤ 1 + 1 := by
              rw [norm_one, norm_pow]
              gcongr
              exact pow_le_one₀ (norm_nonneg q) hq.le
            _ = 2 := by norm_num
        rw [a3ThetaCarry, if_neg (by omega : r + 1 ≠ 0),
          a3Weight, ← mul_assoc, ← pow_add, norm_mul]
        nlinarith [norm_nonneg
          (q ^ (6 * (r + 1) ^ 2 - 2 * (r + 1) +
            Chapter01.Entry_1_6_1.backwardTriangular (3 * (r + 1))))]
  · simpa using hback.tendsto_atTop_zero.const_mul 2

private theorem a3WeightedAlphaBlocks_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (fun r : ℕ =>
      a3WeightedAlphaTerm q (3 * r) +
        a3WeightedAlphaTerm q (3 * r + 1) +
        a3WeightedAlphaTerm q (3 * r + 2)) := by
  let e : (ℕ × Fin 3) ≃ ℕ := (Nat.divModEquiv 3).symm
  have hw := a3WeightedAlphaTerm_summable q hq
  have hprod : Summable (fun p : ℕ × Fin 3 =>
      a3WeightedAlphaTerm q (p.1 * 3 + p.2)) := by
    simpa [e, Function.comp_def] using
      (e.summable_iff (f := a3WeightedAlphaTerm q)).mpr hw
  apply hprod.prod.congr
  intro r
  rw [tsum_fintype, Fin.sum_univ_three]
  norm_num
  ring

private theorem a3ThetaCarry_diff_tsum_zero
    (q : ℂ) (hq : chapterDomain q) :
    (∑' r : ℕ, (a3ThetaCarry q r - a3ThetaCarry q (r + 1))) = 0 := by
  have hblocks := a3WeightedAlphaBlocks_summable q hq
  have hpair := (a3PositiveTerm_summable q hq).add
    (a3NegativeTerm_summable q hq)
  have hdiff : Summable (fun r : ℕ =>
      a3ThetaCarry q r - a3ThetaCarry q (r + 1)) := by
    apply hblocks.sub hpair |>.congr
    intro r
    rw [a3WeightedAlpha_block]
    ring
  have hpartial := hdiff.hasSum.tendsto_sum_nat
  have hlimit : Tendsto (fun N : ℕ =>
      ∑ r ∈ Finset.range N,
        (a3ThetaCarry q r - a3ThetaCarry q (r + 1)))
      atTop (nhds 0) := by
    have hneg : Tendsto (fun N : ℕ => -a3ThetaCarry q N)
        atTop (nhds 0) := by
      simpa using (a3ThetaCarry_tendsto_zero q hq).neg
    convert hneg using 1 <;> (try rfl)
    ext N
    rw [Finset.sum_range_sub']
    simp [a3ThetaCarry]
  exact tendsto_nhds_unique hpartial hlimit

private theorem a3WeightedAlpha_tsum_eq_pair
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, a3WeightedAlphaTerm q k) =
      (∑' r : ℕ, a3PositiveTerm q r) +
        ∑' r : ℕ, a3NegativeTerm q r := by
  have hpair := (a3PositiveTerm_summable q hq).add
    (a3NegativeTerm_summable q hq)
  have hdiff : Summable (fun r : ℕ =>
      a3ThetaCarry q r - a3ThetaCarry q (r + 1)) := by
    have hblocks := a3WeightedAlphaBlocks_summable q hq
    apply hblocks.sub hpair |>.congr
    intro r
    rw [a3WeightedAlpha_block]
    ring
  rw [a3WeightedAlpha_tsum_blocks q hq]
  calc
    _ = ∑' r : ℕ,
          ((a3PositiveTerm q r + a3NegativeTerm q r) +
            (a3ThetaCarry q r - a3ThetaCarry q (r + 1))) := by
      apply tsum_congr
      intro r
      rw [a3WeightedAlpha_block]
      ring
    _ = (∑' r : ℕ, (a3PositiveTerm q r + a3NegativeTerm q r)) +
          ∑' r : ℕ,
            (a3ThetaCarry q r - a3ThetaCarry q (r + 1)) :=
      hpair.tsum_add hdiff
    _ = _ := by
      rw [a3ThetaCarry_diff_tsum_zero q hq, add_zero,
        (a3PositiveTerm_summable q hq).tsum_add
          (a3NegativeTerm_summable q hq)]

private theorem a3Pair_tsum_eq_quintupleSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' r : ℕ, a3PositiveTerm q r) +
        (∑' r : ℕ, a3NegativeTerm q r) =
      Upstream.quintupleTheoremSeries (q ^ 7) q⁻¹ := by
  have hpos := a3PositiveTerm_summable q hq
  have hneg := a3NegativeTerm_summable q hq
  rw [Upstream.quintupleTheoremSeries_eq_tsum]
  calc
    (∑' r : ℕ, a3PositiveTerm q r) +
          (∑' r : ℕ, a3NegativeTerm q r) =
        ∑' j : ℤ, Int.rec (a3PositiveTerm q) (a3NegativeTerm q) j :=
      (tsum_int_rec hpos hneg).symm
    _ = ∑' j : ℤ,
          Upstream.quintupleTheoremSeriesTerm (q ^ 7) q⁻¹ j := by
      apply tsum_congr
      intro j
      cases j with
      | ofNat r => exact (quintupleTerm_natCast_eq_a3Positive q hq0 r).symm
      | negSucc r =>
          exact (quintupleTerm_negSucc_eq_a3Negative q hq0 r).symm

private theorem a3WeightedAlpha_tsum_eq_quintupleSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    (∑' k : ℕ, a3WeightedAlphaTerm q k) =
      Upstream.quintupleTheoremSeries (q ^ 7) q⁻¹ := by
  rw [a3WeightedAlpha_tsum_eq_pair q hq,
    a3Pair_tsum_eq_quintupleSeries q hq hq0]

theorem thetaNumerator_eq_quintupleSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    thetaNumerator q =
      Upstream.quintupleTheoremSeries (q ^ 7) q⁻¹ := by
  have hlambda : (-(q ^ 4) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 4 hq0)
  have hx : (-q : ℂ) ≠ 0 := neg_ne_zero.mpr hq0
  have hsource :
      PartI.Chapter01.Entry_1_2_1.sourceDomain (-(q ^ 4)) (-q) := by
    change ‖-(q ^ 4) * (-q) ^ 3‖ < 1
    rw [show -(q ^ 4) * (-q) ^ 3 = q ^ 7 by ring]
    exact norm_q_pow_lt_one q hq 7 (by norm_num)
  have hseries :=
    PartI.Chapter01.Entry_1_2_1.quintupleTheoremSeries_substitution
      (-(q ^ 4)) (-q) hlambda hx hsource
  have hbase : -(q ^ 4) * (-q) ^ 3 = q ^ 7 := by ring
  have hz : -(-q : ℂ)⁻¹ = q⁻¹ := by
    field_simp [hq0]
  rw [hbase, hz] at hseries
  rw [thetaNumerator]
  rw [hseries]
  unfold PartI.Chapter01.Entry_1_2_1.lhs
  rw [show -((-(q ^ 4)) ^ 2 * (-q) ^ 3) = q ^ 11 by ring,
    show -(-(q ^ 4) * (-q) ^ 6) = q ^ 10 by ring,
    show -(-(q ^ 4)) = q ^ 4 by ring,
    show -((-(q ^ 4)) ^ 2 * (-q) ^ 9) = q ^ 17 by ring,
    PartII.Chapter02.Entry_2_3_4.ramanujanTheta_symm]
  ring

/-- Slater's series 81, obtained from the limiting form of the finite
`A(3)` Bailey pair proved above. -/
theorem slaterSeries_eq_thetaNumerator
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterSeries q =
      qPochhammerInfinity (-q) q / qPochhammerInfinity q q *
        thetaNumerator q := by
  have hdouble : Summable (fun p : ℕ × ℕ => a3DoubleTerm q p.1 p.2) := by
    first | exact a3DoubleTerm_summable q hq | (have hsimpa_aux := a3DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := a3DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using a3DoubleTerm_summable q hq) | simpa [Function.uncurry_apply_pair] using a3DoubleTerm_summable q hq
  rw [← a3DoubleSeries_eq_slaterSeries q hq]
  calc
    (∑' p : ℕ × ℕ, a3DoubleTerm q p.1 p.2) =
        ∑' k : ℕ, ∑' s : ℕ, a3DoubleTerm q k s := hdouble.tsum_prod
    _ = ∑' k : ℕ,
          (qPochhammerInfinity (-q) q / qPochhammerInfinity q q) *
            a3WeightedAlphaTerm q k := by
      apply tsum_congr
      intro k
      rw [a3Row_eq_closed q hq hq0 k]
      simp only [a3WeightedAlphaTerm, a3Weight]
      ring
    _ = (qPochhammerInfinity (-q) q / qPochhammerInfinity q q) *
          (∑' k : ℕ, a3WeightedAlphaTerm q k) := by
      rw [tsum_mul_left]
    _ = (qPochhammerInfinity (-q) q / qPochhammerInfinity q q) *
          thetaNumerator q := by
      rw [a3WeightedAlpha_tsum_eq_quintupleSeries q hq hq0,
        ← thetaNumerator_eq_quintupleSeries q hq hq0]

theorem thetaNumerator_eq_quintupleProduct
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    thetaNumerator q = quintupleProduct q := by
  rw [thetaNumerator_eq_quintupleSeries q hq hq0, quintupleProduct]
  exact (Upstream.quintupleTheorem_identity
    (q ^ 7) q⁻¹ (norm_q_pow_lt_one q hq 7 (by norm_num))
      (pow_ne_zero 7 hq0) (inv_ne_zero hq0)).symm

theorem quintupleProduct_formula
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        qPochhammerInfinity (q ^ 6) (q ^ 7) *
        qPochhammerInfinity q (q ^ 7) *
        qPochhammerInfinity (q ^ 5) (q ^ 14) *
        qPochhammerInfinity (q ^ 9) (q ^ 14) := by
  have hproduct := Upstream.quintupleTheoremProduct_eq_qPochhammer
    (q ^ 7) q⁻¹ (norm_q_pow_lt_one q hq 7 (by norm_num))
  have hzq : q⁻¹ * q ^ 7 = q ^ 6 := by field_simp [hq0]
  have hzinv : (q⁻¹ : ℂ)⁻¹ = q := inv_inv q
  have hzsq : (q⁻¹ : ℂ) ^ 2 * q ^ 7 = q ^ 5 := by
    field_simp [hq0]
  have hzinvsq : (q⁻¹ : ℂ)⁻¹ ^ 2 * q ^ 7 = q ^ 9 := by
    rw [hzinv]
    ring
  have hbase : (q ^ 7) ^ 2 = q ^ 14 := by ring
  rw [quintupleProduct, hproduct, hzq, hzinvsq, hzinv, hzsq, hbase]

theorem thetaProduct_q_q6
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta q (q ^ 6) =
      qPochhammerInfinity (-q) (q ^ 7) *
        qPochhammerInfinity (-(q ^ 6)) (q ^ 7) *
        qPochhammerInfinity (q ^ 7) (q ^ 7) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  rw [ramanujanTheta_eq_thetaProduct q (q ^ 6) hq0
    (pow_ne_zero 6 hq0) (by simpa [show q * q ^ 6 = q ^ 7 by ring] using hq7)]
  simp [ramanujanThetaProduct, show q * q ^ 6 = q ^ 7 by ring]

theorem thetaProduct_neg_q2_neg_q5
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-(q ^ 2)) (-(q ^ 5)) =
      qPochhammerInfinity (q ^ 2) (q ^ 7) *
        qPochhammerInfinity (q ^ 5) (q ^ 7) *
        qPochhammerInfinity (q ^ 7) (q ^ 7) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  rw [ramanujanTheta_eq_thetaProduct (-(q ^ 2)) (-(q ^ 5))
    (neg_ne_zero.mpr (pow_ne_zero 2 hq0))
    (neg_ne_zero.mpr (pow_ne_zero 5 hq0))
    (by simpa [show (-(q ^ 2)) * (-(q ^ 5)) = q ^ 7 by ring] using hq7)]
  simp [ramanujanThetaProduct,
    show (-(q ^ 2)) * (-(q ^ 5)) = q ^ 7 by ring]

theorem quintupleProduct_mul_theta
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q * ramanujanTheta q (q ^ 6) =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        ramanujanTheta (-(q ^ 2)) (-(q ^ 5)) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  have hq14 := norm_q_pow_lt_one q hq 14 (by norm_num)
  have hpair1 := qPochhammerInfinity_mul_neg q (q ^ 7) hq7
  have hpair6 := qPochhammerInfinity_mul_neg (q ^ 6) (q ^ 7) hq7
  have hsplit2 := qPochhammerInfinity_even_odd (q ^ 2) (q ^ 7) hq7
  have hsplit5 := qPochhammerInfinity_even_odd (q ^ 5) (q ^ 7) hq7
  have hbase : (q ^ 7) ^ 2 = q ^ 14 := by ring
  have hpair1' :
      qPochhammerInfinity q (q ^ 7) *
          qPochhammerInfinity (-q) (q ^ 7) =
        qPochhammerInfinity (q ^ 2) (q ^ 14) := by
    simpa [hbase] using hpair1
  have hpair6' :
      qPochhammerInfinity (q ^ 6) (q ^ 7) *
          qPochhammerInfinity (-(q ^ 6)) (q ^ 7) =
        qPochhammerInfinity (q ^ 12) (q ^ 14) := by
    simpa [hbase, show (q ^ 6) ^ 2 = q ^ 12 by ring] using hpair6
  have hsplit2' :
      qPochhammerInfinity (q ^ 2) (q ^ 7) =
        qPochhammerInfinity (q ^ 2) (q ^ 14) *
          qPochhammerInfinity (q ^ 9) (q ^ 14) := by
    simpa [hbase, show q ^ 2 * q ^ 7 = q ^ 9 by ring] using hsplit2
  have hsplit5' :
      qPochhammerInfinity (q ^ 5) (q ^ 7) =
        qPochhammerInfinity (q ^ 5) (q ^ 14) *
          qPochhammerInfinity (q ^ 12) (q ^ 14) := by
    simpa [hbase, show q ^ 5 * q ^ 7 = q ^ 12 by ring] using hsplit5
  rw [quintupleProduct_formula q hq hq0,
    thetaProduct_q_q6 q hq hq0,
    thetaProduct_neg_q2_neg_q5 q hq hq0]
  calc
    _ = qPochhammerInfinity (q ^ 7) (q ^ 7) ^ 2 *
          (qPochhammerInfinity q (q ^ 7) *
            qPochhammerInfinity (-q) (q ^ 7)) *
          (qPochhammerInfinity (q ^ 6) (q ^ 7) *
            qPochhammerInfinity (-(q ^ 6)) (q ^ 7)) *
          qPochhammerInfinity (q ^ 5) (q ^ 14) *
          qPochhammerInfinity (q ^ 9) (q ^ 14) := by ring
    _ = qPochhammerInfinity (q ^ 7) (q ^ 7) ^ 2 *
          qPochhammerInfinity (q ^ 2) (q ^ 14) *
          qPochhammerInfinity (q ^ 12) (q ^ 14) *
          qPochhammerInfinity (q ^ 5) (q ^ 14) *
          qPochhammerInfinity (q ^ 9) (q ^ 14) := by
      rw [hpair1', hpair6']
    _ = _ := by rw [hsplit2', hsplit5']; ring

theorem theta_q_q6_ne_zero (q : ℂ) (hq : chapterDomain q) :
    ramanujanTheta q (q ^ 6) ≠ 0 := by
  by_cases hq0 : q = 0
  · subst q
    rw [show (0 : ℂ) ^ 6 = 0 by norm_num,
      ramanujanTheta_right_zero]
    norm_num
  · rw [thetaProduct_q_q6 q hq hq0]
    exact mul_ne_zero
      (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-q) (q ^ 7) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq )
          (norm_q_pow_lt_one q hq 7 (by norm_num)))
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-(q ^ 6)) (q ^ 7)
          (by simpa using norm_q_pow_lt_one q hq 6 (by norm_num))
          (norm_q_pow_lt_one q hq 7 (by norm_num))))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 7) (q ^ 7)
        (norm_q_pow_lt_one q hq 7 (by norm_num))
        (norm_q_pow_lt_one q hq 7 (by norm_num)))

theorem thetaNumerator_mul_theta
    (q : ℂ) (hq : chapterDomain q) :
    thetaNumerator q * ramanujanTheta q (q ^ 6) =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        ramanujanTheta (-(q ^ 2)) (-(q ^ 5)) := by
  by_cases hq0 : q = 0
  · subst q
    simp [thetaNumerator, ramanujanTheta_right_zero,
      Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  · rw [thetaNumerator_eq_quintupleProduct q hq hq0]
    exact quintupleProduct_mul_theta q hq hq0

/-- At `q=0`, only the zeroth source summand survives. -/
theorem sourceSeries_zero : sourceSeries 0 = 1 := by
  rw [sourceSeries, tsum_eq_single 0]
  · simp [sourceTerm, Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hsquare : 0 < n ^ 2 := pow_pos hnpos 2
    simp [sourceTerm, zero_pow (Nat.ne_of_gt hsquare)]

/-- The two source transformations used to derive the first equality in
(3.5.13). -/
theorem firstSourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) * slaterSeries q =
        qPochhammerInfinity (-q) q * sourceSeries q ∧
      slaterSeries q =
        qPochhammerInfinity (-q) q / qPochhammerInfinity q q *
          thetaNumerator q := by
  exact ⟨sourceSeries_heine_bridge q hq hq0,
    slaterSeries_eq_thetaNumerator q hq hq0⟩

theorem firstStatement_proof (q : ℂ) (hq : chapterDomain q) :
    firstStatement q := by
  by_cases hq0 : q = 0
  · subst q
    rw [firstStatement, sourceSeries_zero, thetaQuotient]
    simp [thetaNumerator, ramanujanTheta_right_zero,
      Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  · have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
    have hheine := sourceSeries_heine_bridge q hq hq0
    have hslater := slaterSeries_eq_thetaNumerator q hq hq0
    have hsplit := qPochhammerInfinity_even_odd q q hq
    have hodd0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
      q (q ^ 2) hq hq2
    have hneg0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | simpa [chapterDomain] using hq ) hq
    have hratio :
        qPochhammerInfinity q (q ^ 2) /
            qPochhammerInfinity q q =
          1 / qPochhammerInfinity (q ^ 2) (q ^ 2) := by
      rw [hsplit]
      field_simp [hodd0]
    have hsource :
        sourceSeries q =
          qPochhammerInfinity q (q ^ 2) /
              qPochhammerInfinity q q * thetaNumerator q := by
      apply mul_left_cancel₀ hneg0
      calc
        qPochhammerInfinity (-q) q * sourceSeries q =
            qPochhammerInfinity q (q ^ 2) * slaterSeries q := hheine.symm
        _ = qPochhammerInfinity q (q ^ 2) *
              (qPochhammerInfinity (-q) q /
                qPochhammerInfinity q q * thetaNumerator q) := by
          rw [hslater]
        _ = qPochhammerInfinity (-q) q *
              (qPochhammerInfinity q (q ^ 2) /
                qPochhammerInfinity q q * thetaNumerator q) := by ring
    rw [firstStatement, thetaQuotient, hsource, hratio]
    ring

/-- The quintuple-product specialization and product cancellation underlying
the second equality in (3.5.13). -/
theorem secondSourceSpecializations
    (q : ℂ) (hq : chapterDomain q) :
    thetaNumerator q * ramanujanTheta q (q ^ 6) =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        ramanujanTheta (-(q ^ 2)) (-(q ^ 5)) :=
  thetaNumerator_mul_theta q hq

theorem secondStatement_proof (q : ℂ) (hq : chapterDomain q) :
    secondStatement q := by
  rw [secondStatement, thetaQuotient, productQuotient]
  have htheta := theta_q_q6_ne_zero q hq
  field_simp [htheta]
  rw [thetaNumerator_mul_theta q hq]

end RNotes.PartII.Chapter03.Entry_3_5_4


