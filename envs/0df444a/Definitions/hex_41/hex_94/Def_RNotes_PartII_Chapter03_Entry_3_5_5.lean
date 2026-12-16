-- Prove2me | Definitions.hex_41.hex_94.Def_RNotes_PartII_Chapter03_Entry_3_5_5
-- name    : RNotes_PartII_Chapter03_Entry_3_5_5
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-16T01:47:23.295981+00:00
-- url     : https://prove2.me/theorems/4194d176-2433-5959-8058-7d0803e10cf6
-- title:
--   Lost Notebook formalization support module PartII.Chapter03.Entry_3_5_5
-- statement:
--   Support module `RNotes.PartII.Chapter03.Entry_3_5_5` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 136 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartII.Chapter03.Entry_3_5_5 of the rnote repository at ff7e780a.

import Definitions.hex_9f.hex_b5.Def_RNotes_PartII_Chapter03_Entry_3_5_4

set_option autoImplicit true
set_option relaxedAutoImplicit true
set_option linter.all false
set_option linter.deprecated false

/-!
# Part II, Entry 3.5.5

Entry 3.5.5 (printed page 72), equation (3.5.15), evaluates one
unilateral series in two equivalent forms.  The first equality is Slater's
identity 80, reached in the source through the limiting Heine transformation.
For the second equality the source uses Slater 80's second product
representation and two Jacobi triple products.  The formal proof reproduces
that intermediate product through the equivalent quintuple identity at base
`q^7` and parameter `q⁻²`.
-/

namespace RNotes.PartII.Chapter03.Entry_3_5_5

open RNotes
open Filter

/-! ## Source statement -/

/-- The convergence disk used throughout Chapter 3. -/
def chapterDomain (q : ℂ) : Prop :=
  ‖q‖ < 1

/-- The summand on the far left of (3.5.15). -/
noncomputable def sourceTerm (q : ℂ) (n : ℕ) : ℂ :=
  (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n) /
    (Upstream.finiteQPoch (q ^ 4) (q ^ 4) n *
      Upstream.finiteQPoch (-q) (q ^ 2) n)

/-- The unilateral series on the far left of (3.5.15). -/
noncomputable def sourceSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, sourceTerm q n

/-- Slater's series number 80 before its theta evaluation. -/
noncomputable def slaterTerm (q : ℂ) (n : ℕ) : ℂ :=
  Upstream.finiteQPoch (-q) q n *
      q ^ RNotesQseries.triangular n /
    Upstream.finiteQPoch q q (2 * n + 1)

/-- The series denoted by `S` in (3.5.16), before its external product factor. -/
noncomputable def slaterSeries (q : ℂ) : ℂ :=
  ∑' n : ℕ, slaterTerm q n

/-- The difference of theta functions in the first printed evaluation. -/
noncomputable def thetaNumerator (q : ℂ) : ℂ :=
  ramanujanTheta (q ^ 8) (q ^ 13) -
    q ^ 2 * ramanujanTheta q (q ^ 20)

/-- The middle member of the equality chain (3.5.15). -/
noncomputable def thetaQuotient (q : ℂ) : ℂ :=
  thetaNumerator q / qPochhammerInfinity (q ^ 2) (q ^ 2)

/-- The first equality in (3.5.15). -/
noncomputable def firstStatement (q : ℂ) : Prop :=
  sourceSeries q = thetaQuotient q

/-- The final theta-product quotient in (3.5.15). -/
noncomputable def productQuotient (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 7) (q ^ 7) *
      ramanujanTheta (-(q ^ 3)) (-(q ^ 4)) /
    (qPochhammerInfinity (q ^ 2) (q ^ 2) *
      ramanujanTheta (q ^ 2) (q ^ 5))

/-- The second equality in (3.5.15). -/
noncomputable def secondStatement (q : ℂ) : Prop :=
  thetaQuotient q = productQuotient q

/-- Chan's quintuple product at base `q^7` and parameter `q⁻²`. -/
noncomputable def quintupleProduct (q : ℂ) : ℂ :=
  Upstream.quintupleTheoremProduct (q ^ 7) (q ^ 2)⁻¹

/-- The quantity denoted by `S` in the source equation (3.5.16). -/
noncomputable def slaterValue (q : ℂ) : ℂ :=
  slaterSeries q / qPochhammerInfinity (-q) q ^ 2

/-- Slater equation 80's second product representation, as printed in the
proof of Entry 3.5.5. -/
noncomputable def slaterSecondProduct (q : ℂ) : ℂ :=
  qPochhammerInfinity (q ^ 2) (q ^ 7) *
      qPochhammerInfinity (q ^ 5) (q ^ 7) *
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
      qPochhammerInfinity (q ^ 3) (q ^ 14) *
      qPochhammerInfinity (q ^ 11) (q ^ 14) /
    qPochhammerInfinity (q ^ 2) (q ^ 2)

theorem norm_q_pow_lt_one (q : ℂ) (hq : chapterDomain q)
    (k : ℕ) (hk : k ≠ 0) : ‖q ^ k‖ < 1 := by
  rw [norm_pow]
  exact pow_lt_one₀ (norm_nonneg q) hq hk

/-! ## The limiting Heine bridge -/

/-- The odd Euler progression begins with the factor `1-q`. -/
theorem finite_odd_shift (q : ℂ) (n : ℕ) :
    Upstream.finiteQPoch q (q ^ 2) (n + 1) =
      (1 - q) * Upstream.finiteQPoch (q ^ 3) (q ^ 2) n := by
  have h := finiteQPoch_add q (q ^ 2) 1 n
  have hfirst : Upstream.finiteQPoch q (q ^ 2) 1 = 1 - q := by
    simp [Upstream.finiteQPoch]
  have hparam : q * (q ^ 2) ^ 1 = q ^ 3 := by ring
  rw [show n + 1 = 1 + n by omega, h, hfirst, hparam]

/-- The three finite products in the intermediate summand recombine into
the length-`2n+1` Euler product. -/
theorem finite_slater_denominator (q : ℂ) (n : ℕ) :
    (1 - q) * Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) n *
        Upstream.finiteQPoch (-q) q n =
      Upstream.finiteQPoch q q (2 * n + 1) := by
  have heven := Entry_3_5_4.finite_slater_denominator q n
  have hoddSucc := Upstream.finiteQPoch_succ q (q ^ 2) n
  have hoddPower : q * (q ^ 2) ^ n = q ^ (2 * n + 1) := by
    rw [← pow_mul, pow_succ]
    ring
  rw [hoddPower] at hoddSucc
  calc
    (1 - q) * Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch (q ^ 3) (q ^ 2) n *
        Upstream.finiteQPoch (-q) q n =
        Upstream.finiteQPoch q q n *
          Upstream.finiteQPoch q (q ^ 2) (n + 1) *
        Upstream.finiteQPoch (-q) q n := by
          rw [finite_odd_shift]
          ring
    _ = Upstream.finiteQPoch q q n *
          (Upstream.finiteQPoch q (q ^ 2) n *
            (1 - q ^ (2 * n + 1))) *
        Upstream.finiteQPoch (-q) q n := by rw [hoddSucc]
    _ = Upstream.finiteQPoch q q (2 * n) *
          (1 - q ^ (2 * n + 1)) := by rw [heven]; ring
    _ = Upstream.finiteQPoch q q (2 * n + 1) := by
      rw [Upstream.finiteQPoch_succ]
      congr 1
      rw [pow_succ]
      ring

/-- The quadratic power in the right Heine summand. -/
theorem specialized_heine_power (q : ℂ) (n : ℕ) :
    (-q) ^ n * (q ^ 2) ^ RNotesQseries.triangular n =
      (-1 : ℂ) ^ n * q ^ (n ^ 2 + 2 * n) := by
  rw [neg_pow, ← pow_mul, RNotesQseries.two_mul_triangular]
  rw [mul_assoc, ← pow_add]
  congr 2
  ring

/-- The specialized left Heine summand is `(1-q)` times Slater's summand. -/
theorem specialized_heine_leftTerm (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Chapter01.Entry_1_4_12.leftTerm 1 (-q) q 2 n =
      (1 - q) * slaterTerm q n := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hqEuler := finiteEulerPochhammer_ne_zero q hq n
  have hqOdd := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ 3) (q ^ 2) (norm_q_pow_lt_one q hq 3 (by norm_num)) hq2 n
  have hqNeg := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq n
  have hqAll := finiteEulerPochhammer_ne_zero q hq (2 * n + 1)
  have hqOne : (1 - q : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  rw [Chapter01.Entry_1_4_12.leftTerm, slaterTerm]
  have hparam : -(-q) * q ^ 2 = q ^ 3 := by ring
  rw [hparam, one_pow]
  have hden := finite_slater_denominator q n
  rw [← hden]
  simp only [one_mul]
  field_simp [hqEuler, hqOdd, hqNeg, hqOne]

/-- The specialized right Heine summand is the printed source summand. -/
theorem specialized_heine_rightTerm (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Chapter01.Entry_1_4_12.rightTerm 1 (-q) q 2 n =
      sourceTerm q n := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hq4 := norm_q_pow_lt_one q hq 4 (by norm_num)
  have hqEven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 n
  have hqFour := finiteEulerPochhammer_ne_zero (q ^ 4) hq4 n
  have hqNegTwo := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) (q ^ 2) (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq2 n
  have hqNeg := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq (2 * n)
  rw [Chapter01.Entry_1_4_12.rightTerm, sourceTerm,
    specialized_heine_power q n,
    Chapter01.Entry_1_4_14.finite_auxiliary_denominator]
  field_simp [hqEven, hqFour, hqNegTwo, hqNeg]

/-- The common double kernel at `a=1`, `b=-q`, and `h=2`. -/
noncomputable def specializedDoubleTerm (q : ℂ) (r s : ℕ) : ℂ :=
  Chapter01.Entry_1_4_12.doubleTerm 1 (-q) q 2 r s

theorem specializedDoubleTerm_summable (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (specializedDoubleTerm q)) := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hfirst := Chapter01.Entry_1_4_8.eulerParameterSeries_summable q 1 hq
  have hsecond := Chapter01.Entry_1_4_8.eulerParameterSeries_summable
    (q ^ 2) (-q) hq2
  have hmajor :
      Summable (fun p : ℕ × ℕ =>
        ‖Chapter01.Entry_1_4_6.eulerParameterTerm q 1 p.1‖ *
          ‖Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q) p.2‖) :=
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
          (Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q) s))))

theorem specializedRow_eq (q : ℂ) (hq : chapterDomain q) (r : ℕ) :
    (∑' s : ℕ, specializedDoubleTerm q r s) =
      Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
        qPochhammerInfinity (q ^ 3 * (q ^ 2) ^ r) (q ^ 2) := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  calc
    (∑' s : ℕ, specializedDoubleTerm q r s) =
        ∑' s : ℕ,
          Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
            Chapter01.Entry_1_4_6.eulerParameterTerm
              (q ^ 2) ((-q) * (q ^ 2) ^ r) s :=
      tsum_congr fun s => Chapter01.Entry_1_4_12.doubleTerm_eq_rowTerm
        1 (-q) q 2 r s
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
          Chapter01.Entry_1_4_6.eulerParameterSeries
            (q ^ 2) ((-q) * (q ^ 2) ^ r) := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm q 1 r *
          qPochhammerInfinity
            (-(((-q) * (q ^ 2) ^ r)) * (q ^ 2)) (q ^ 2) := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        (q ^ 2) ((-q) * (q ^ 2) ^ r) hq2]
    _ = _ := by congr 2 <;> ring

/-- Removing the initial factor from the odd infinite product. -/
theorem infinite_odd_shift (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) =
      (1 - q) * qPochhammerInfinity (q ^ 3) (q ^ 2) := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have h := qPochhammerInfinity_eq_finite_mul_shift q (q ^ 2) hq2 1
  have hfirst : Upstream.finiteQPoch q (q ^ 2) 1 = 1 - q := by
    simp [Upstream.finiteQPoch]
  have hparam : q * (q ^ 2) ^ 1 = q ^ 3 := by ring
  rw [h, hfirst, hparam]

theorem specializedLeftProductTerm_eq_row
    (q : ℂ) (hq : chapterDomain q) (r : ℕ) :
    qPochhammerInfinity q (q ^ 2) * slaterTerm q r =
      ∑' s : ℕ, specializedDoubleTerm q r s := by
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 3) (q ^ 2) hq2 r
  have hleft := specialized_heine_leftTerm q hq r
  have hEuler := finiteEulerPochhammer_ne_zero q hq r
  have hOdd := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (q ^ 3) (q ^ 2) (norm_q_pow_lt_one q hq 3 (by norm_num)) hq2 r
  calc
    qPochhammerInfinity q (q ^ 2) * slaterTerm q r =
        qPochhammerInfinity (q ^ 3) (q ^ 2) *
          ((1 - q) * slaterTerm q r) := by
            rw [infinite_odd_shift q hq]
            ring
    _ = qPochhammerInfinity (q ^ 3) (q ^ 2) *
          Chapter01.Entry_1_4_12.leftTerm 1 (-q) q 2 r := by rw [hleft]
    _ = ∑' s : ℕ, specializedDoubleTerm q r s := by
      rw [specializedRow_eq q hq r, hsplit]
      unfold Chapter01.Entry_1_4_12.leftTerm
        Chapter01.Entry_1_4_6.eulerParameterTerm
      field_simp [hEuler, hOdd]

theorem specializedColumn_eq (q : ℂ) (hq : chapterDomain q) (s : ℕ) :
    (∑' r : ℕ, specializedDoubleTerm q r s) =
      Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q) s *
        qPochhammerInfinity (-q * (q ^ 2) ^ s) q := by
  calc
    (∑' r : ℕ, specializedDoubleTerm q r s) =
        ∑' r : ℕ,
          Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q) s *
            Chapter01.Entry_1_4_6.eulerParameterTerm
              q ((1 : ℂ) * (q ^ 2) ^ s) r :=
      tsum_congr fun r => Chapter01.Entry_1_4_12.doubleTerm_eq_columnTerm
        1 (-q) q 2 r s
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q) s *
          Chapter01.Entry_1_4_6.eulerParameterSeries
            q ((1 : ℂ) * (q ^ 2) ^ s) := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries, tsum_mul_left]
    _ = Chapter01.Entry_1_4_6.eulerParameterTerm (q ^ 2) (-q) s *
          qPochhammerInfinity
            (-(((1 : ℂ) * (q ^ 2) ^ s)) * q) q := by
      rw [Chapter01.Entry_1_4_6.eulerParameterSeries_eq_product
        q ((1 : ℂ) * (q ^ 2) ^ s) hq]
    _ = _ := by congr 2; rw [← pow_mul]; ring

theorem specializedRightProductTerm_eq_column
    (q : ℂ) (hq : chapterDomain q) (s : ℕ) :
    qPochhammerInfinity (-q) q * sourceTerm q s =
      ∑' r : ℕ, specializedDoubleTerm q r s := by
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift
    (-q) q hq (2 * s)
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have hEven := finiteEulerPochhammer_ne_zero (q ^ 2) hq2 s
  have hNeg := Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq (2 * s)
  rw [specializedColumn_eq q hq s, hsplit,
    ← specialized_heine_rightTerm q hq s]
  unfold Chapter01.Entry_1_4_12.rightTerm
    Chapter01.Entry_1_4_6.eulerParameterTerm
  have htail : -q * q ^ (2 * s) = -q * (q ^ 2) ^ s := by
    rw [← pow_mul]
  rw [htail]
  field_simp [hEven, hNeg]

/-- The source's limiting Heine step, evaluated directly at its boundary
parameter `a=1`. -/
theorem sourceSeries_heine_bridge (q : ℂ) (hq : chapterDomain q) :
    qPochhammerInfinity q (q ^ 2) * slaterSeries q =
      qPochhammerInfinity (-q) q * sourceSeries q := by
  have hdouble := specializedDoubleTerm_summable q hq
  rw [slaterSeries, sourceSeries, ← tsum_mul_left, ← tsum_mul_left]
  calc
    (∑' r : ℕ, qPochhammerInfinity q (q ^ 2) * slaterTerm q r) =
        ∑' r : ℕ, ∑' s : ℕ, specializedDoubleTerm q r s :=
      tsum_congr fun r => specializedLeftProductTerm_eq_row q hq r
    _ = ∑' s : ℕ, ∑' r : ℕ, specializedDoubleTerm q r s :=
      hdouble.tsum_comm.symm
    _ = ∑' s : ℕ, qPochhammerInfinity (-q) q * sourceTerm q s :=
      tsum_congr fun s => (specializedRightProductTerm_eq_column q hq s).symm

/-! ## The finite Euler polynomial behind Slater's A(2) pair -/

/-- The Gaussian polynomial extended by zero outside its natural support. -/
private noncomputable def gaussianZ (q : ℂ) (N : ℕ) (k : ℤ) : ℂ :=
  RNotesQseries.PartII.Ch07.gBz q N k

private lemma gaussianZ_zero_right (q : ℂ) (N : ℕ) :
    gaussianZ q N 0 = 1 := by
  simp [gaussianZ, RNotesQseries.PartII.Ch07.gBz]

/-- Lower q-Pascal with the Gaussian coefficient zero-extended to every
integer lower index. -/
private theorem gaussianZ_lower (q : ℂ) (N : ℕ) (k : ℤ) :
    gaussianZ q (N + 1) k = gaussianZ q N k +
      q ^ ((N : ℤ) + 1 - k).toNat * gaussianZ q N (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q (N + 1) k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N (k - 1) (by omega)]
    ring
  · subst hk
    rw [gaussianZ_zero_right, gaussianZ_zero_right]
    unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q N ((0 : ℤ) - 1)
      (by norm_num)]
    ring
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    unfold gaussianZ
    rw [show ((l + 1 : ℕ) : ℤ) - 1 = ((l : ℕ) : ℤ) by push_cast; ring,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast]
    by_cases hln : l + 1 ≤ N
    · have hrec :
          RNotesQseries.gaussianBinom q (N + 1) (l + 1) =
            RNotesQseries.gaussianBinom q N (l + 1) +
              q ^ (N - l) * RNotesQseries.gaussianBinom q N l := rfl
      rw [hrec,
        show ((N : ℤ) + 1 - ((l + 1 : ℕ) : ℤ)).toNat = N - l by
          push_cast; omega]
    · by_cases hnl : N = l
      · rw [← hnl,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
            (Nat.lt_succ_self N),
          show ((N : ℤ) + 1 - ((N + 1 : ℕ) : ℤ)).toNat = 0 by
            push_cast; omega]
        ring
      · rw [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N + 1 < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l by omega)]
        ring

/-- Upper q-Pascal with the Gaussian coefficient zero-extended to every
integer lower index. -/
private theorem gaussianZ_upper (q : ℂ) (N : ℕ) (k : ℤ) :
    gaussianZ q (N + 1) k =
      q ^ k.toNat * gaussianZ q N k + gaussianZ q N (k - 1) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q (N + 1) k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N k hk,
      RNotesQseries.PartII.Ch07.gBz_neg q N (k - 1) (by omega)]
    ring
  · subst hk
    rw [gaussianZ_zero_right, gaussianZ_zero_right]
    unfold gaussianZ
    rw [RNotesQseries.PartII.Ch07.gBz_neg q N ((0 : ℤ) - 1)
      (by norm_num)]
    simp
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = (m : ℤ) :=
      ⟨k.toNat, (Int.toNat_of_nonneg hk.le).symm⟩
    have hm : 1 ≤ m := by exact_mod_cast hk
    obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
    unfold gaussianZ
    rw [Int.toNat_natCast,
      show ((l + 1 : ℕ) : ℤ) - 1 = ((l : ℕ) : ℤ) by push_cast; ring,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast,
      RNotesQseries.PartII.Ch07.gBz_natCast]
    by_cases hln : l + 1 ≤ N
    · exact RNotesQseries.PartI.Ch03.gaussianBinom_pascal_alt q N l
        (by omega)
    · by_cases hnl : N = l
      · rw [← hnl,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_self,
          RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
            (Nat.lt_succ_self N)]
        ring
      · rw [RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N + 1 < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l + 1 by omega),
            RNotesQseries.PartI.Ch03.gaussianBinom_eq_zero_of_lt q
              (show N < l by omega)]
        ring

private theorem two_dvd_euler_numerator (j : ℤ) :
    (2 : ℤ) ∣ j * (3 * j - 1) := by
  rcases Int.even_or_odd j with ⟨m, hm⟩ | ⟨m, hm⟩
  · exact ⟨m * (3 * j - 1), by rw [hm]; ring⟩
  · exact ⟨j * (3 * m + 1), by rw [hm]; ring⟩

/-- The nonnegative pentagonal exponent `j(3j-1)/2`. -/
private noncomputable def eulerExponent (j : ℤ) : ℕ :=
  (j * (3 * j - 1) / 2).toNat

private theorem eulerExponent_nonneg (j : ℤ) :
    0 ≤ j * (3 * j - 1) / 2 := by
  have hdvd := two_dvd_euler_numerator j
  have hprod : 0 ≤ j * (3 * j - 1) := by
    nlinarith [sq_nonneg j, sq_nonneg (j - 1)]
  omega

private theorem eulerExponent_succ_int (j : ℤ) :
    (j + 1) * (3 * (j + 1) - 1) / 2 =
      j * (3 * j - 1) / 2 + (3 * j + 1) := by
  have hring :
      (j + 1) * (3 * (j + 1) - 1) =
        j * (3 * j - 1) + 2 * (3 * j + 1) := by ring
  have hd1 := two_dvd_euler_numerator (j + 1)
  have hd2 := two_dvd_euler_numerator j
  omega

/-- The centered lower index in Bressoud's finite Euler polynomial. -/
private noncomputable def eulerBottom (N : ℕ) (j : ℤ) : ℤ :=
  ((N : ℤ) - 3 * j + 1) / 2

/-- One centered summand of the finite Euler polynomial. -/
private noncomputable def eulerTerm (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  (-1 : ℂ) ^ j * q ^ eulerExponent j * gaussianZ q N (eulerBottom N j)

/-- Bressoud's finite Euler polynomial as a finitely supported bilateral sum. -/
private noncomputable def eulerSeries (q : ℂ) (N : ℕ) : ℂ :=
  ∑' j : ℤ, eulerTerm q N j

private theorem eulerTerm_left_zero (q : ℂ) (N : ℕ) (j : ℤ)
    (hj : j < -(N : ℤ) - 2) : eulerTerm q N j = 0 := by
  unfold eulerTerm eulerBottom gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)]
  ring

private theorem eulerTerm_right_zero (q : ℂ) (N : ℕ) (j : ℤ)
    (hj : (N : ℤ) + 2 < j) : eulerTerm q N j = 0 := by
  unfold eulerTerm eulerBottom gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_neg q N _ (by omega)]
  ring

private theorem eulerTerm_summable (q : ℂ) (N : ℕ) :
    Summable (eulerTerm q N) := by
  apply summable_of_ne_finset_zero
    (s := Finset.Icc (-(N : ℤ) - 2) ((N : ℤ) + 2))
  intro j hj
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  by_cases hleft : -(N : ℤ) - 2 ≤ j
  · exact eulerTerm_right_zero q N j (hj hleft)
  · exact eulerTerm_left_zero q N j (by omega)

/-- The change in one Euler summand when the polynomial length increases. -/
private noncomputable def eulerResidual (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  eulerTerm q (N + 1) j - eulerTerm q N j

/-- The adjacent-index certificate whose difference equals the Euler residual. -/
private noncomputable def eulerCarry (q : ℂ) (N : ℕ) (j : ℤ) : ℂ :=
  if ((N : ℤ) - 3 * j) % 2 = 0 then
    (-1 : ℂ) ^ j *
      q ^ (eulerExponent j + (eulerBottom N j + 1).toNat) *
        gaussianZ q N (eulerBottom N j + 1)
  else 0

private theorem eulerResidual_eq_carry_sub
    (q : ℂ) (N : ℕ) (j : ℤ) :
    eulerResidual q N j = eulerCarry q N j - eulerCarry q N (j + 1) := by
  by_cases hpar : ((N : ℤ) - 3 * j) % 2 = 0
  · have hbottom : eulerBottom (N + 1) j = eulerBottom N j + 1 := by
      unfold eulerBottom
      push_cast
      omega
    have hparNext : ((N : ℤ) - 3 * (j + 1)) % 2 ≠ 0 := by omega
    have hpascal := gaussianZ_upper q N (eulerBottom N j + 1)
    rw [show eulerBottom N j + 1 - 1 = eulerBottom N j by ring] at hpascal
    unfold eulerResidual eulerTerm eulerCarry
    rw [hbottom, if_pos hpar, if_neg hparNext,
      pow_add]
    linear_combination
      ((-1 : ℂ) ^ j * q ^ eulerExponent j) * hpascal
  · have hbottom : eulerBottom (N + 1) j = eulerBottom N j := by
      unfold eulerBottom
      push_cast
      omega
    have hparNext : ((N : ℤ) - 3 * (j + 1)) % 2 = 0 := by omega
    have hcarryBottom :
        eulerBottom N (j + 1) + 1 = eulerBottom N j - 1 := by
      unfold eulerBottom
      omega
    have hsign : (-1 : ℂ) ^ (j + 1) = -((-1 : ℂ) ^ j) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0)]
      norm_num
    have hpascal := gaussianZ_lower q N (eulerBottom N j)
    by_cases hz : gaussianZ q N (eulerBottom N j - 1) = 0
    · unfold eulerResidual eulerTerm eulerCarry
      rw [hbottom, hcarryBottom, if_neg hpar, if_pos hparNext, hsign]
      simp only [hz, mul_zero, zero_mul, sub_zero, zero_sub] at hpascal ⊢
      linear_combination
        ((-1 : ℂ) ^ j * q ^ eulerExponent j) * hpascal
    · have hbottomRange :
          1 ≤ eulerBottom N j ∧ eulerBottom N j ≤ (N : ℤ) + 1 := by
        by_contra hc
        apply hz
        rcases not_and_or.mp hc with h | h
        · unfold gaussianZ
          exact RNotesQseries.PartII.Ch07.gBz_neg q N _ (by omega)
        · unfold gaussianZ
          exact RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)
      have hexponent :
          eulerExponent j + ((N : ℤ) + 1 - eulerBottom N j).toNat =
            eulerExponent (j + 1) + (eulerBottom N j - 1).toNat := by
        apply Int.ofNat_inj.mp
        push_cast
        simp only [eulerExponent]
        rw [Int.toNat_of_nonneg (eulerExponent_nonneg j),
          Int.toNat_of_nonneg (eulerExponent_nonneg (j + 1)),
          Int.toNat_of_nonneg (by omega :
            0 ≤ (N : ℤ) + 1 - eulerBottom N j),
          Int.toNat_of_nonneg (by omega : 0 ≤ eulerBottom N j - 1)]
        push_cast
        have hsucc := eulerExponent_succ_int j
        unfold eulerBottom at *
        omega
      unfold eulerResidual eulerTerm eulerCarry
      rw [hbottom, hcarryBottom, if_neg hpar, if_pos hparNext, hsign,
        show q ^ (eulerExponent (j + 1) +
              (eulerBottom N j - 1).toNat) =
            q ^ eulerExponent j *
              q ^ ((N : ℤ) + 1 - eulerBottom N j).toNat by
          rw [← hexponent, pow_add]]
      linear_combination
        ((-1 : ℂ) ^ j * q ^ eulerExponent j) * hpascal

private theorem eulerCarry_summable (q : ℂ) (N : ℕ) :
    Summable (eulerCarry q N) := by
  apply summable_of_ne_finset_zero
    (s := Finset.Icc (-(N : ℤ) - 3) ((N : ℤ) + 3))
  intro j hj
  simp only [Finset.mem_Icc, not_and, not_le] at hj
  unfold eulerCarry
  split
  · by_cases hleft : -(N : ℤ) - 3 ≤ j
    · unfold gaussianZ eulerBottom
      rw [RNotesQseries.PartII.Ch07.gBz_neg q N _ (by
        have := hj hleft
        omega)]
      ring
    · unfold gaussianZ eulerBottom
      rw [RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)]
      ring
  · rfl

private theorem eulerResidual_tsum_zero (q : ℂ) (N : ℕ) :
    (∑' j : ℤ, eulerResidual q N j) = 0 := by
  have hcarry := eulerCarry_summable q N
  have hcarryShift :
      Summable (fun j : ℤ => eulerCarry q N (j + 1)) := by
    first | exact hcarry.comp_injective (fun _ _ h => by omega)
          | (have hsimpa_aux := hcarry.comp_injective (fun _ _ h => by omega); simp only [Function.comp_apply] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := hcarry.comp_injective (fun _ _ h => by omega); simp only [Function.comp_apply] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.comp_apply; simpa only [Function.comp_apply] using hcarry.comp_injective (fun _ _ h => by omega))
          | simpa only [Function.comp_apply] using hcarry.comp_injective (fun _ _ h => by omega)
  have hshift :
      (∑' j : ℤ, eulerCarry q N (j + 1)) =
        ∑' j : ℤ, eulerCarry q N j := by
    simpa using (Equiv.addRight (1 : ℤ)).tsum_eq (eulerCarry q N)
  calc
    (∑' j : ℤ, eulerResidual q N j) =
        ∑' j : ℤ, (eulerCarry q N j - eulerCarry q N (j + 1)) := by
      apply tsum_congr
      exact eulerResidual_eq_carry_sub q N
    _ = (∑' j : ℤ, eulerCarry q N j) -
        ∑' j : ℤ, eulerCarry q N (j + 1) :=
      hcarry.tsum_sub hcarryShift
    _ = 0 := by rw [hshift, sub_self]

private theorem eulerSeries_succ (q : ℂ) (N : ℕ) :
    eulerSeries q (N + 1) = eulerSeries q N := by
  apply sub_eq_zero.mp
  rw [eulerSeries, eulerSeries,
    ← (eulerTerm_summable q (N + 1)).tsum_sub (eulerTerm_summable q N)]
  exact eulerResidual_tsum_zero q N

private theorem eulerSeries_zero (q : ℂ) : eulerSeries q 0 = 1 := by
  rw [eulerSeries, tsum_eq_single 0]
  · simp [eulerTerm, eulerExponent, eulerBottom, gaussianZ,
      RNotesQseries.PartII.Ch07.gBz]
  · intro j hj
    rcases lt_or_gt_of_ne hj with hjneg | hjpos
    · unfold eulerTerm eulerBottom gaussianZ
      rw [RNotesQseries.PartII.Ch07.gBz_gt q 0 _ (by omega)]
      ring
    · unfold eulerTerm eulerBottom gaussianZ
      rw [RNotesQseries.PartII.Ch07.gBz_neg q 0 _ (by omega)]
      ring

/-- Bressoud's finite Euler polynomial identity. -/
private theorem eulerSeries_eq_one (q : ℂ) (N : ℕ) :
    eulerSeries q N = 1 := by
  induction N with
  | zero => exact eulerSeries_zero q
  | succ N ih => rw [eulerSeries_succ q N, ih]

/-! ## Slater's A(2) Bailey pair -/

/-- Slater's A(2) alpha sequence, grouped by residue class modulo three. -/
private noncomputable def a2Alpha (q : ℂ) (k : ℕ) : ℂ :=
  match k % 3 with
  | 0 => q ^ (6 * (k / 3) ^ 2 + k / 3)
  | 1 =>
      -q ^ (6 * (k / 3) ^ 2 + 5 * (k / 3) + 1) -
        q ^ (6 * (k / 3) ^ 2 + 7 * (k / 3) + 2)
  | _ => q ^ (6 * (k / 3) ^ 2 + 11 * (k / 3) + 5)

@[simp] private theorem a2Alpha_three_mul (q : ℂ) (r : ℕ) :
    a2Alpha q (3 * r) = q ^ (6 * r ^ 2 + r) := by
  simp [a2Alpha, Nat.mul_mod, Nat.mul_div_left]

@[simp] private theorem a2Alpha_three_mul_add_one (q : ℂ) (r : ℕ) :
    a2Alpha q (3 * r + 1) =
      -q ^ (6 * r ^ 2 + 5 * r + 1) - q ^ (6 * r ^ 2 + 7 * r + 2) := by
  simp [a2Alpha, Nat.add_mod, Nat.add_div]

@[simp] private theorem a2Alpha_three_mul_add_two (q : ℂ) (r : ℕ) :
    a2Alpha q (3 * r + 2) = q ^ (6 * r ^ 2 + 11 * r + 5) := by
  simp [a2Alpha, Nat.add_mod, Nat.add_div]

/-- The odd-top centered Gaussian coefficient in the A(2) relation. -/
private noncomputable def a2CenteredGaussian
    (q : ℂ) (n k : ℕ) : ℂ :=
  gaussianZ q (2 * n + 1) ((n : ℤ) - (k : ℤ))

private theorem gaussianZ_symm (q : ℂ) (N : ℕ) (k : ℤ) :
    gaussianZ q N k = gaussianZ q N ((N : ℤ) - k) := by
  by_cases h0 : 0 ≤ k
  · by_cases hN : k ≤ (N : ℤ)
    · unfold gaussianZ
      rw [RNotesQseries.PartII.Ch07.gBz_eq q N k h0 hN,
        RNotesQseries.PartII.Ch07.gBz_eq q N ((N : ℤ) - k)
          (by omega) (by omega)]
      have hkNat : k.toNat ≤ N := by omega
      have hcomp : ((N : ℤ) - k).toNat = N - k.toNat := by omega
      rw [hcomp]
      exact Upstream.gaussianBinomial_symm q N k.toNat hkNat
    · rw [show gaussianZ q N k = 0 by
            unfold gaussianZ
            exact RNotesQseries.PartII.Ch07.gBz_gt q N k (by omega),
          show gaussianZ q N ((N : ℤ) - k) = 0 by
            unfold gaussianZ
            exact RNotesQseries.PartII.Ch07.gBz_neg q N _ (by omega)]
  · rw [show gaussianZ q N k = 0 by
          unfold gaussianZ
          exact RNotesQseries.PartII.Ch07.gBz_neg q N k (by omega),
        show gaussianZ q N ((N : ℤ) - k) = 0 by
          unfold gaussianZ
          exact RNotesQseries.PartII.Ch07.gBz_gt q N _ (by omega)]

private theorem gaussianZ_odd_center_symm (q : ℂ) (n r : ℕ) :
    gaussianZ q (2 * n + 1) ((n : ℤ) + (r : ℤ) + 1) =
      a2CenteredGaussian q n r := by
  unfold a2CenteredGaussian
  have hcomp :
      ((2 * n + 1 : ℕ) : ℤ) - ((n : ℤ) + (r : ℤ) + 1) =
        (n : ℤ) - (r : ℤ) := by
    push_cast
    ring
  rw [gaussianZ_symm, hcomp]

private theorem a2CenteredGaussian_eq_zero_of_lt
    (q : ℂ) (n k : ℕ) (hk : n < k) :
    a2CenteredGaussian q n k = 0 := by
  unfold a2CenteredGaussian gaussianZ
  exact RNotesQseries.PartII.Ch07.gBz_neg q (2 * n + 1)
    ((n : ℤ) - (k : ℤ)) (by omega)

private theorem eulerTerm_neg_even (q : ℂ) (n r : ℕ) :
    eulerTerm q (2 * n + 1) (-2 * (r : ℤ)) =
      q ^ (6 * r ^ 2 + r) * a2CenteredGaussian q n (3 * r) := by
  have hsign : (-1 : ℂ) ^ (-2 * (r : ℤ)) = 1 := by
    have heven : Even (-2 * (r : ℤ)) := ⟨-(r : ℤ), by ring⟩
    simp [neg_one_zpow_eq_ite, heven]
  have hexp : eulerExponent (-2 * (r : ℤ)) = 6 * r ^ 2 + r := by
    unfold eulerExponent
    have hnum :
        (-2 * (r : ℤ)) * (3 * (-2 * (r : ℤ)) - 1) =
          2 * ((6 * r ^ 2 + r : ℕ) : ℤ) := by
      push_cast
      ring
    have hquot :
        (-2 * (r : ℤ)) * (3 * (-2 * (r : ℤ)) - 1) / 2 =
          ((6 * r ^ 2 + r : ℕ) : ℤ) := by rw [hnum]; simp
    rw [hquot, Int.toNat_natCast]
  have hbottom :
      eulerBottom (2 * n + 1) (-2 * (r : ℤ)) =
        (n : ℤ) + (3 * r : ℕ) + 1 := by
    unfold eulerBottom
    push_cast
    omega
  rw [eulerTerm, hsign, one_mul, hexp, hbottom,
    gaussianZ_odd_center_symm]

private theorem eulerTerm_pos_odd (q : ℂ) (n r : ℕ) :
    eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 1) =
      -q ^ (6 * r ^ 2 + 5 * r + 1) *
        a2CenteredGaussian q n (3 * r + 1) := by
  have hsign : (-1 : ℂ) ^ (2 * (r : ℤ) + 1) = -1 := by
    have hodd : ¬Even (2 * (r : ℤ) + 1) := by
      rintro ⟨j, hj⟩
      omega
    simp [neg_one_zpow_eq_ite, hodd]
  have hexp : eulerExponent (2 * (r : ℤ) + 1) =
      6 * r ^ 2 + 5 * r + 1 := by
    unfold eulerExponent
    have hnum :
        (2 * (r : ℤ) + 1) * (3 * (2 * (r : ℤ) + 1) - 1) =
          2 * ((6 * r ^ 2 + 5 * r + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    have hquot :
        (2 * (r : ℤ) + 1) * (3 * (2 * (r : ℤ) + 1) - 1) / 2 =
          ((6 * r ^ 2 + 5 * r + 1 : ℕ) : ℤ) := by rw [hnum]; simp
    rw [hquot, Int.toNat_natCast]
  have hbottom : eulerBottom (2 * n + 1) (2 * (r : ℤ) + 1) =
      (n : ℤ) - (3 * r + 1 : ℕ) := by
    unfold eulerBottom
    push_cast
    omega
  rw [eulerTerm, hsign, hexp, hbottom]
  unfold a2CenteredGaussian
  ring

private theorem eulerTerm_pos_even_succ (q : ℂ) (n r : ℕ) :
    eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 2) =
      q ^ (6 * r ^ 2 + 11 * r + 5) *
        a2CenteredGaussian q n (3 * r + 2) := by
  have hsign : (-1 : ℂ) ^ (2 * (r : ℤ) + 2) = 1 := by
    have heven : Even (2 * (r : ℤ) + 2) := ⟨(r : ℤ) + 1, by ring⟩
    simp [neg_one_zpow_eq_ite, heven]
  have hexp : eulerExponent (2 * (r : ℤ) + 2) =
      6 * r ^ 2 + 11 * r + 5 := by
    unfold eulerExponent
    have hnum :
        (2 * (r : ℤ) + 2) * (3 * (2 * (r : ℤ) + 2) - 1) =
          2 * ((6 * r ^ 2 + 11 * r + 5 : ℕ) : ℤ) := by
      push_cast
      ring
    have hquot :
        (2 * (r : ℤ) + 2) * (3 * (2 * (r : ℤ) + 2) - 1) / 2 =
          ((6 * r ^ 2 + 11 * r + 5 : ℕ) : ℤ) := by rw [hnum]; simp
    rw [hquot, Int.toNat_natCast]
  have hbottom : eulerBottom (2 * n + 1) (2 * (r : ℤ) + 2) =
      (n : ℤ) - (3 * r + 2 : ℕ) := by
    unfold eulerBottom
    push_cast
    omega
  rw [eulerTerm, hsign, one_mul, hexp, hbottom]
  rfl

private theorem eulerTerm_neg_odd (q : ℂ) (n r : ℕ) :
    eulerTerm q (2 * n + 1) (-2 * (r : ℤ) - 1) =
      -q ^ (6 * r ^ 2 + 7 * r + 2) *
        a2CenteredGaussian q n (3 * r + 1) := by
  have hsign : (-1 : ℂ) ^ (-2 * (r : ℤ) - 1) = -1 := by
    have hodd : ¬Even (-2 * (r : ℤ) - 1) := by
      rintro ⟨j, hj⟩
      omega
    simp [neg_one_zpow_eq_ite, hodd]
  have hexp : eulerExponent (-2 * (r : ℤ) - 1) =
      6 * r ^ 2 + 7 * r + 2 := by
    unfold eulerExponent
    have hnum :
        (-2 * (r : ℤ) - 1) * (3 * (-2 * (r : ℤ) - 1) - 1) =
          2 * ((6 * r ^ 2 + 7 * r + 2 : ℕ) : ℤ) := by
      push_cast
      ring
    have hquot :
        (-2 * (r : ℤ) - 1) * (3 * (-2 * (r : ℤ) - 1) - 1) / 2 =
          ((6 * r ^ 2 + 7 * r + 2 : ℕ) : ℤ) := by rw [hnum]; simp
    rw [hquot, Int.toNat_natCast]
  have hbottom : eulerBottom (2 * n + 1) (-2 * (r : ℤ) - 1) =
      (n : ℤ) + (3 * r + 1 : ℕ) + 1 := by
    unfold eulerBottom
    push_cast
    omega
  rw [eulerTerm, hsign, hexp, hbottom, gaussianZ_odd_center_symm]
  ring

private theorem a2Alpha_block (q : ℂ) (n r : ℕ) :
    a2Alpha q (3 * r) * a2CenteredGaussian q n (3 * r) +
        a2Alpha q (3 * r + 1) * a2CenteredGaussian q n (3 * r + 1) +
        a2Alpha q (3 * r + 2) * a2CenteredGaussian q n (3 * r + 2) =
      eulerTerm q (2 * n + 1) (-2 * (r : ℤ)) +
        eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 1) +
        eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 2) +
        eulerTerm q (2 * n + 1) (-2 * (r : ℤ) - 1) := by
  rw [a2Alpha_three_mul, a2Alpha_three_mul_add_one,
    a2Alpha_three_mul_add_two, eulerTerm_neg_even, eulerTerm_pos_odd,
    eulerTerm_pos_even_succ, eulerTerm_neg_odd]
  ring

private theorem tsum_nat_even_odd (f : ℕ → ℂ) (hf : Summable f) :
    (∑' k : ℕ, f k) = ∑' r : ℕ, (f (2 * r) + f (2 * r + 1)) := by
  let e : (ℕ × Fin 2) ≃ ℕ := (Nat.divModEquiv 2).symm
  have hprod : Summable (fun p : ℕ × Fin 2 => f (p.1 * 2 + p.2)) := by
    simpa [e, Function.comp_def] using (e.summable_iff (f := f)).mpr hf
  calc
    (∑' k : ℕ, f k) = ∑' p : ℕ × Fin 2, f (p.1 * 2 + p.2) := by
      simpa [e] using (e.tsum_eq f).symm
    _ = ∑' r : ℕ, ∑' i : Fin 2, f (r * 2 + i) := hprod.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro r
      rw [tsum_fintype, Fin.sum_univ_two]
      norm_num
      ring

/-- The four residue branches above enumerate every integer exactly once. -/
private theorem eulerBlock_tsum_eq_series (q : ℂ) (n : ℕ) :
    (∑' r : ℕ,
        (eulerTerm q (2 * n + 1) (-2 * (r : ℤ)) +
          eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 1) +
          eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 2) +
          eulerTerm q (2 * n + 1) (-2 * (r : ℤ) - 1))) =
      eulerSeries q (2 * n + 1) := by
  let f : ℤ → ℂ := eulerTerm q (2 * n + 1)
  have hf : Summable f := eulerTerm_summable q (2 * n + 1)
  have hnegEven : Summable (fun r : ℕ => f (-2 * (r : ℤ))) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hposOdd : Summable (fun r : ℕ => f (2 * (r : ℤ) + 1)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hposEvenSucc : Summable (fun r : ℕ => f (2 * (r : ℤ) + 2)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnegOdd : Summable (fun r : ℕ => f (-2 * (r : ℤ) - 1)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hposEven : Summable (fun r : ℕ => f (2 * (r : ℤ))) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnegEvenSucc : Summable (fun r : ℕ => f (-2 * (r : ℤ) - 2)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnonnegative : Summable (fun r : ℕ => f (r : ℤ)) :=
    hf.comp_injective (fun _ _ h => by exact_mod_cast h)
  have hnegative : Summable (fun r : ℕ => f (-((r + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnonnegativeParity :
      (∑' r : ℕ, f (r : ℤ)) =
        ∑' r : ℕ, (f (2 * (r : ℤ)) + f (2 * (r : ℤ) + 1)) := by
    simpa only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one]
      using tsum_nat_even_odd (fun r : ℕ => f (r : ℤ)) hnonnegative
  have hnegativeParity :
      (∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ))) =
        ∑' r : ℕ,
          (f (-2 * (r : ℤ) - 1) + f (-2 * (r : ℤ) - 2)) := by
    have h := tsum_nat_even_odd
      (fun r : ℕ => f (-((r + 1 : ℕ) : ℤ))) hnegative
    calc
      _ = ∑' r : ℕ,
          ((fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) (2 * r) +
            (fun k : ℕ => f (-((k + 1 : ℕ) : ℤ))) (2 * r + 1)) := h
      _ = _ := by
        apply tsum_congr
        intro r
        refine congrArg₂ (· + ·) ?_ ?_
        · refine congrArg f ?_
          push_cast
          ring
        · refine congrArg f ?_
          push_cast
          ring
  have hnegSplit := hnegEven.sum_add_tsum_nat_add 1
  have hposSplit := hposEven.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, mul_zero, neg_zero, zero_add, Nat.cast_ofNat] at hnegSplit
  simp only [Finset.sum_range_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, mul_zero, neg_zero, zero_add, Nat.cast_ofNat] at hposSplit
  have hnegSplit' :
      f 0 + (∑' r : ℕ, f (-2 * (r : ℤ) - 2)) =
        ∑' r : ℕ, f (-2 * (r : ℤ)) := by
    rw [show (∑' r : ℕ, f (-2 * (r : ℤ) - 2)) =
        ∑' r : ℕ, f (-2 * ((r : ℤ) + 1)) by
      apply tsum_congr
      intro r
      congr 1
      ring]
    exact hnegSplit
  have hposSplit' :
      f 0 + (∑' r : ℕ, f (2 * (r : ℤ) + 2)) =
        ∑' r : ℕ, f (2 * (r : ℤ)) := by
    rw [show (∑' r : ℕ, f (2 * (r : ℤ) + 2)) =
        ∑' r : ℕ, f (2 * ((r : ℤ) + 1)) by
      apply tsum_congr
      intro r
      congr 1]
    exact hposSplit
  have hcross :
      (∑' r : ℕ, f (-2 * (r : ℤ))) +
          (∑' r : ℕ, f (2 * (r : ℤ) + 2)) =
          (∑' r : ℕ, f (2 * (r : ℤ))) +
          ∑' r : ℕ, f (-2 * (r : ℤ) - 2) := by
    calc
      _ = (f 0 + (∑' r : ℕ, f (-2 * (r : ℤ) - 2))) +
          ∑' r : ℕ, f (2 * (r : ℤ) + 2) := by rw [hnegSplit']
      _ = (f 0 + (∑' r : ℕ, f (2 * (r : ℤ) + 2))) +
          ∑' r : ℕ, f (-2 * (r : ℤ) - 2) := by ring
      _ = _ := by rw [hposSplit']
  rw [eulerSeries]
  calc
    (∑' r : ℕ,
        (eulerTerm q (2 * n + 1) (-2 * (r : ℤ)) +
          eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 1) +
          eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 2) +
          eulerTerm q (2 * n + 1) (-2 * (r : ℤ) - 1))) =
        (∑' r : ℕ, f (-2 * (r : ℤ))) +
          (∑' r : ℕ, f (2 * (r : ℤ) + 1)) +
          (∑' r : ℕ, f (2 * (r : ℤ) + 2)) +
          (∑' r : ℕ, f (-2 * (r : ℤ) - 1)) := by
      rw [← hnegEven.tsum_add hposOdd,
        ← (hnegEven.add hposOdd).tsum_add hposEvenSucc,
        ← ((hnegEven.add hposOdd).add hposEvenSucc).tsum_add hnegOdd]
    _ = (∑' r : ℕ, f (2 * (r : ℤ))) +
          (∑' r : ℕ, f (2 * (r : ℤ) + 1)) +
          ((∑' r : ℕ, f (-2 * (r : ℤ) - 1)) +
            ∑' r : ℕ, f (-2 * (r : ℤ) - 2)) := by
      linear_combination hcross
    _ = (∑' r : ℕ, f (r : ℤ)) +
          ∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)) := by
      rw [hnonnegativeParity, hnegativeParity,
        hposEven.tsum_add hposOdd, hnegOdd.tsum_add hnegEvenSucc]
    _ = ∑' j : ℤ,
          Int.rec (fun r : ℕ => f (r : ℤ))
            (fun r : ℕ => f (-((r + 1 : ℕ) : ℤ))) j :=
      (tsum_int_rec hnonnegative hnegative).symm
    _ = ∑' j : ℤ, f j := by
      apply tsum_congr
      intro j
      cases j <;> rfl

/-- The A(2) alpha coefficient multiplied by its centered Gaussian kernel. -/
private noncomputable def a2AlphaTerm (q : ℂ) (n k : ℕ) : ℂ :=
  a2Alpha q k * a2CenteredGaussian q n k

private theorem a2AlphaTerm_summable (q : ℂ) (n : ℕ) :
    Summable (a2AlphaTerm q n) := by
  apply summable_of_ne_finset_zero (s := Finset.range (n + 1))
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  rw [a2AlphaTerm, a2CenteredGaussian_eq_zero_of_lt q n k (by omega),
    mul_zero]

private theorem a2Alpha_tsum_blocks (q : ℂ) (n : ℕ) :
    (∑' k : ℕ, a2AlphaTerm q n k) =
      ∑' r : ℕ,
        (a2AlphaTerm q n (3 * r) +
          a2AlphaTerm q n (3 * r + 1) +
          a2AlphaTerm q n (3 * r + 2)) := by
  let e : (ℕ × Fin 3) ≃ ℕ := (Nat.divModEquiv 3).symm
  have ha := a2AlphaTerm_summable q n
  have hprod : Summable (fun p : ℕ × Fin 3 =>
      a2AlphaTerm q n (p.1 * 3 + p.2)) := by
    simpa [e, Function.comp_def] using
      (e.summable_iff (f := a2AlphaTerm q n)).mpr ha
  calc
    (∑' k : ℕ, a2AlphaTerm q n k) =
        ∑' p : ℕ × Fin 3, a2AlphaTerm q n (p.1 * 3 + p.2) := by
      simpa [e] using (e.tsum_eq (a2AlphaTerm q n)).symm
    _ = ∑' r : ℕ, ∑' i : Fin 3,
          a2AlphaTerm q n (r * 3 + i) := hprod.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro r
      rw [tsum_fintype, Fin.sum_univ_three]
      norm_num
      ring

/-- The finite polynomial certificate for Slater's A(2) Bailey pair. -/
private theorem a2Alpha_tsum_eq_one (q : ℂ) (n : ℕ) :
    (∑' k : ℕ, a2AlphaTerm q n k) = 1 := by
  rw [a2Alpha_tsum_blocks]
  calc
    _ = ∑' r : ℕ,
        (eulerTerm q (2 * n + 1) (-2 * (r : ℤ)) +
          eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 1) +
          eulerTerm q (2 * n + 1) (2 * (r : ℤ) + 2) +
          eulerTerm q (2 * n + 1) (-2 * (r : ℤ) - 1)) := by
      apply tsum_congr
      intro r
      exact a2Alpha_block q n r
    _ = eulerSeries q (2 * n + 1) := eulerBlock_tsum_eq_series q n
    _ = 1 := eulerSeries_eq_one q (2 * n + 1)

/-- The finite alpha-side polynomial in the A(2) Bailey relation. -/
private noncomputable def a2AlphaPolynomial (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1), a2AlphaTerm q n k

private theorem a2AlphaPolynomial_eq_one (q : ℂ) (n : ℕ) :
    a2AlphaPolynomial q n = 1 := by
  rw [a2AlphaPolynomial, ← a2Alpha_tsum_eq_one q n,
    tsum_eq_sum (s := Finset.range (n + 1))]
  intro k hk
  simp only [Finset.mem_range, not_lt] at hk
  rw [a2AlphaTerm, a2CenteredGaussian_eq_zero_of_lt q n k (by omega),
    mul_zero]

private theorem a2CenteredGaussian_eq_gaussianBinomial
    (q : ℂ) (n k : ℕ) (hk : k ≤ n) :
    a2CenteredGaussian q n k =
      Upstream.gaussianBinomial q (2 * n + 1) (n - k) := by
  unfold a2CenteredGaussian gaussianZ
  rw [RNotesQseries.PartII.Ch07.gBz_eq q (2 * n + 1)
      ((n : ℤ) - (k : ℤ)) (by omega) (by omega)]
  congr 1
  omega

/-- Removing the initial Euler factor from a finite product. -/
private theorem finite_euler_shift_two (q : ℂ) (m : ℕ) :
    Upstream.finiteQPoch q q (m + 1) =
      (1 - q) * Upstream.finiteQPoch (q ^ 2) q m := by
  have h := finiteQPoch_add q q 1 m
  have hfirst : Upstream.finiteQPoch q q 1 = 1 - q := by
    simp [Upstream.finiteQPoch]
  have hparam : q * q ^ 1 = q ^ 2 := by ring
  rw [show m + 1 = 1 + m by omega, h, hfirst, hparam]

/-- The beta side of Slater's A(2) pair, relative to `a=q`. -/
private noncomputable def a2BetaSum (q : ℂ) (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    a2Alpha q k /
      (Upstream.finiteQPoch q q (n - k) *
        Upstream.finiteQPoch (q ^ 2) q (n + k))

private theorem a2Beta_kernel_mul (q : ℂ) (hq : chapterDomain q)
    (n k : ℕ) (hk : k ≤ n) :
    Upstream.finiteQPoch (q ^ 2) q (2 * n) *
        (a2Alpha q k /
          (Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch (q ^ 2) q (n + k))) =
      a2AlphaTerm q n k := by
  have hleft := finiteEulerPochhammer_ne_zero q hq (n - k)
  have hright :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq (n + k)
  have hqOne : (1 - q : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  have hgauss :
      Upstream.gaussianBinomial q (2 * n + 1) (n - k) *
          Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch q q (n + k + 1) =
        Upstream.finiteQPoch q q (2 * n + 1) := by
    have h := Upstream.gaussianBinomial_mul_finiteQPochhammer
      q (2 * n + 1) (n - k) (by omega)
    simpa only [RNotesQseries.qPoch_q_eq_qPochhammer,
      show 2 * n + 1 - (n - k) = n + k + 1 by omega] using h
  rw [finite_euler_shift_two q (n + k),
    finite_euler_shift_two q (2 * n)] at hgauss
  have hgauss' :
      Upstream.gaussianBinomial q (2 * n + 1) (n - k) *
          Upstream.finiteQPoch q q (n - k) *
            Upstream.finiteQPoch (q ^ 2) q (n + k) =
        Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
    apply (mul_left_cancel₀ hqOne)
    linear_combination hgauss
  rw [a2AlphaTerm, a2CenteredGaussian_eq_gaussianBinomial q n k hk,
    ← hgauss']
  field_simp [hleft, hright]

private theorem a2BetaSum_mul (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    Upstream.finiteQPoch (q ^ 2) q (2 * n) * a2BetaSum q n = 1 := by
  rw [a2BetaSum, Finset.mul_sum]
  calc
    _ = a2AlphaPolynomial q n := by
      unfold a2AlphaPolynomial
      apply Finset.sum_congr rfl
      intro k hk
      exact a2Beta_kernel_mul q hq n k (by simpa using hk)
    _ = 1 := a2AlphaPolynomial_eq_one q n

private theorem a2BetaSum_eq (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    a2BetaSum q n = 1 / Upstream.finiteQPoch (q ^ 2) q (2 * n) := by
  have hden :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq (2 * n)
  apply (eq_div_iff hden).2
  rw [mul_comm]
  exact a2BetaSum_mul q hq n

/-! ## The limiting Bailey sum -/

private theorem triangular_add_two (j k : ℕ) :
    RNotesQseries.triangular (j + k) =
      RNotesQseries.triangular j +
        RNotesQseries.triangular k + j * k := by
  have hj := RNotesQseries.two_mul_triangular j
  have hk := RNotesQseries.two_mul_triangular k
  have hjk := RNotesQseries.two_mul_triangular (j + k)
  nlinarith

private theorem summable_norm_pow_triangular
    (q : ℂ) (hq : chapterDomain q) :
    Summable (fun n : ℕ => ‖q ^ RNotesQseries.triangular n‖) := by
  have htheta := (summable_thetaNatTerm q q hq).norm
  apply htheta.congr
  intro n
  rw [thetaNatTerm, ← pow_add]
  congr 2
  rw [RNotesQseries.triangular, forward_triangular_eq_choose_add]
  omega

private theorem norm_a2Alpha_le_two
    (q : ℂ) (hq : chapterDomain q) (k : ℕ) :
    ‖a2Alpha q k‖ ≤ 2 := by
  have hpow (m : ℕ) : ‖q ^ m‖ ≤ 1 := by
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg q) hq.le
  unfold a2Alpha
  split
  · exact (hpow _).trans (by norm_num)
  · calc
      ‖-q ^ (6 * (k / 3) ^ 2 + 5 * (k / 3) + 1) -
          q ^ (6 * (k / 3) ^ 2 + 7 * (k / 3) + 2)‖ ≤
          ‖q ^ (6 * (k / 3) ^ 2 + 5 * (k / 3) + 1)‖ +
            ‖q ^ (6 * (k / 3) ^ 2 + 7 * (k / 3) + 2)‖ := by
        simpa only [norm_neg, sub_eq_add_neg, norm_neg] using
          norm_add_le
            (-q ^ (6 * (k / 3) ^ 2 + 5 * (k / 3) + 1))
            (-q ^ (6 * (k / 3) ^ 2 + 7 * (k / 3) + 2))
      _ ≤ 1 + 1 := add_le_add (hpow _) (hpow _)
      _ = 2 := by norm_num
  · exact (hpow _).trans (by norm_num)

/-- The limiting Bailey double kernel after writing the outer index as `k+s`. -/
private noncomputable def a2DoubleTerm (q : ℂ) (k s : ℕ) : ℂ :=
  a2Alpha q k * Upstream.finiteQPoch (-q) q (k + s) *
      q ^ RNotesQseries.triangular (k + s) /
    (Upstream.finiteQPoch q q s *
      Upstream.finiteQPoch (q ^ 2) q (2 * k + s))

private theorem a2DoubleTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (Function.uncurry (a2DoubleTerm q)) := by
  obtain ⟨Cneg, hCneg⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_norm_bound (-q) q hq
  have heulerInf := eulerPochhammerInfinity_ne_zero q hq
  obtain ⟨Cinv1, hCinv1⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      q q hq heulerInf
  have hq2Inf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq
  obtain ⟨Cinv2, hCinv2⟩ :=
    Chapter01.Entry_1_4_3.exists_finiteQPoch_inv_norm_bound
      (q ^ 2) q hq hq2Inf
  have hCneg0 : 0 ≤ Cneg :=
    (norm_nonneg (Upstream.finiteQPoch (-q) q 0)).trans (hCneg 0)
  have hCinv10 : 0 ≤ Cinv1 :=
    (norm_nonneg (Upstream.finiteQPoch q q 0)⁻¹).trans (hCinv1 0)
  have hCinv20 : 0 ≤ Cinv2 :=
    (norm_nonneg (Upstream.finiteQPoch (q ^ 2) q 0)⁻¹).trans (hCinv2 0)
  have htri := summable_norm_pow_triangular q hq
  have hmajor : Summable (fun p : ℕ × ℕ =>
      (2 * Cneg * Cinv1 * Cinv2) *
        (‖q ^ RNotesQseries.triangular p.1‖ *
          ‖q ^ RNotesQseries.triangular p.2‖)) :=
    (htri.mul_of_nonneg htri (fun _ => norm_nonneg _)
      (fun _ => norm_nonneg _)).mul_left (2 * Cneg * Cinv1 * Cinv2)
  apply hmajor.of_norm_bounded
  rintro ⟨k, s⟩
  have hqpow :
      ‖q ^ RNotesQseries.triangular (k + s)‖ ≤
        ‖q ^ RNotesQseries.triangular k‖ *
          ‖q ^ RNotesQseries.triangular s‖ := by
    simp only [norm_pow, ← pow_add]
    apply pow_le_pow_of_le_one (norm_nonneg q) hq.le
    rw [triangular_add_two]
    omega
  rw [Function.uncurry_apply_pair, a2DoubleTerm, div_eq_mul_inv, mul_inv]
  simp only [norm_mul]
  calc
    ‖a2Alpha q k‖ * ‖Upstream.finiteQPoch (-q) q (k + s)‖ *
          ‖q ^ RNotesQseries.triangular (k + s)‖ *
        (‖(Upstream.finiteQPoch q q s)⁻¹‖ *
          ‖(Upstream.finiteQPoch (q ^ 2) q (2 * k + s))⁻¹‖) ≤
        2 * Cneg *
          (‖q ^ RNotesQseries.triangular k‖ *
            ‖q ^ RNotesQseries.triangular s‖) *
          (Cinv1 * Cinv2) := by
      gcongr
      · exact norm_a2Alpha_le_two q hq k
      · exact hCneg (k + s)
      · exact hCinv1 s
      · exact hCinv2 (2 * k + s)
    _ = (2 * Cneg * Cinv1 * Cinv2) *
          (‖q ^ RNotesQseries.triangular k‖ *
            ‖q ^ RNotesQseries.triangular s‖) := by ring

private theorem a2Antidiagonal_eq_slaterTerm
    (q : ℂ) (hq : chapterDomain q) (n : ℕ) :
    (∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a2DoubleTerm q p.1 p.2) =
      (1 - q) * slaterTerm q n := by
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  calc
    (∑ k ∈ Finset.range n.succ,
        a2DoubleTerm q (k, n - k).1 (k, n - k).2) =
        Upstream.finiteQPoch (-q) q n *
          q ^ RNotesQseries.triangular n * a2BetaSum q n := by
      rw [a2BetaSum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      have hkn : k ≤ n := by simpa using hk
      unfold a2DoubleTerm
      rw [show k + (n - k) = n by omega,
        show 2 * k + (n - k) = n + k by omega]
      ring
    _ = (1 - q) * slaterTerm q n := by
      rw [a2BetaSum_eq q hq n, slaterTerm,
        finite_euler_shift_two q (2 * n)]
      have hqOne : (1 - q : ℂ) ≠ 0 := by
        apply sub_ne_zero.mpr
        intro h
        have : q = 1 := h.symm
        subst q
        norm_num [chapterDomain] at hq
      have hden :=
        Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
          (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq (2 * n)
      field_simp [hqOne, hden]

private theorem a2DoubleSeries_eq_slaterSeries
    (q : ℂ) (hq : chapterDomain q) :
    (∑' p : ℕ × ℕ, a2DoubleTerm q p.1 p.2) =
      (1 - q) * slaterSeries q := by
  have hdouble : Summable (fun p : ℕ × ℕ => a2DoubleTerm q p.1 p.2) := by
    first | exact a2DoubleTerm_summable q hq
          | (have hsimpa_aux := a2DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := a2DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using a2DoubleTerm_summable q hq)
          | (convert a2DoubleTerm_summable q hq using 2 <;> first | rfl | (funext n; simp [Function.uncurry_apply_pair]) | simp [Function.uncurry_apply_pair])
          | simpa [Function.uncurry_apply_pair] using a2DoubleTerm_summable q hq
  calc
    (∑' p : ℕ × ℕ, a2DoubleTerm q p.1 p.2) =
        ∑' n : ℕ, ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n,
          a2DoubleTerm q p.1 p.2 :=
      Chapter01.Entry_1_7_3.tsum_prod_eq_tsum_antidiagonal _ hdouble
    _ = ∑' n : ℕ, (1 - q) * slaterTerm q n :=
      tsum_congr (a2Antidiagonal_eq_slaterTerm q hq)
    _ = (1 - q) * slaterSeries q := by
      rw [slaterSeries, tsum_mul_left]

/-- The first q-Gauss parameter in row `k`. -/
private noncomputable def a2GaussA (q : ℂ) (k : ℕ) : ℂ := q ^ k

/-- The second q-Gauss parameter in row `k`. -/
private noncomputable def a2GaussB (q : ℂ) (k : ℕ) : ℂ := q ^ (2 * k + 1)

private theorem a2GaussA_ne_zero (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    a2GaussA q k ≠ 0 := pow_ne_zero k hq0

private theorem a2Gauss_ratio (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    -(a2GaussB q k / a2GaussA q k) = -q ^ (k + 1) := by
  unfold a2GaussA a2GaussB
  field_simp [pow_ne_zero k hq0]
  rw [pow_add]
  ring

private theorem a2Gauss_power (q : ℂ) (k s : ℕ) :
    a2GaussA q k ^ s * q ^ RNotesQseries.triangular s =
      q ^ (RNotesQseries.triangular s + k * s) := by
  unfold a2GaussA
  rw [← pow_mul, ← pow_add]
  congr 1
  omega

private theorem a2Gauss_denominatorAdmissible
    (q : ℂ) (hq : chapterDomain q) (k : ℕ) :
    Chapter01.Entry_1_3_2.DenominatorAdmissible (a2GaussB q k) q := by
  intro s
  have hparameter : ‖a2GaussB q k * q‖ < 1 := by
    rw [show a2GaussB q k * q = q ^ (2 * k + 2) by
      unfold a2GaussB
      rw [← pow_succ]]
    exact norm_q_pow_lt_one q hq (2 * k + 2) (by omega)
  exact Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
    (a2GaussB q k * q) q hparameter hq s

/-- The factors independent of the q-Gauss row index. -/
private noncomputable def a2RowPrefactor (q : ℂ) (k : ℕ) : ℂ :=
  a2Alpha q k * Upstream.finiteQPoch (-q) q k *
      q ^ RNotesQseries.triangular k /
    Upstream.finiteQPoch (q ^ 2) q (2 * k)

private theorem a2DoubleTerm_eq_rowTerm
    (q : ℂ) (hq0 : q ≠ 0) (k s : ℕ) :
    a2DoubleTerm q k s =
      a2RowPrefactor q k *
        Chapter01.Entry_1_3_2.literalTerm
          (a2GaussA q k) (a2GaussB q k) q s := by
  have hnegSplit := finiteQPoch_add (-q) q k s
  have hposSplit := finiteQPoch_add (q ^ 2) q (2 * k) s
  have hpower := a2Gauss_power q k s
  rw [a2DoubleTerm, a2RowPrefactor,
    Chapter01.Entry_1_3_2.literalTerm]
  rw [show -a2GaussB q k / a2GaussA q k =
      -(a2GaussB q k / a2GaussA q k) by ring,
    a2Gauss_ratio q hq0 k, triangular_add_two]
  rw [show Upstream.finiteQPoch (-q ^ (k + 1)) q s *
          a2GaussA q k ^ s * q ^ RNotesQseries.triangular s =
        Upstream.finiteQPoch (-q ^ (k + 1)) q s *
          (a2GaussA q k ^ s * q ^ RNotesQseries.triangular s) by ring,
    hpower, hnegSplit, hposSplit]
  simp only [show -q * q ^ k = -q ^ (k + 1) by rw [pow_succ']; ring,
    show q ^ 2 * q ^ (2 * k) = q * a2GaussB q k by
      unfold a2GaussB
      calc
        q ^ 2 * q ^ (2 * k) = q ^ (2 * k + 2) := by
          rw [← pow_add]
          congr 1
          omega
        _ = q * q ^ (2 * k + 1) := by
          rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, pow_succ]
          ring]
  simp only [div_eq_mul_inv, mul_inv]
  ring

private theorem a2Row_eq_qGaussSeries
    (q : ℂ) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' s : ℕ, a2DoubleTerm q k s) =
      a2RowPrefactor q k *
        Chapter01.Entry_1_3_2.series (a2GaussA q k) (a2GaussB q k) q := by
  calc
    (∑' s : ℕ, a2DoubleTerm q k s) =
        ∑' s : ℕ, a2RowPrefactor q k *
          Chapter01.Entry_1_3_2.literalTerm
            (a2GaussA q k) (a2GaussB q k) q s :=
      tsum_congr (a2DoubleTerm_eq_rowTerm q hq0 k)
    _ = a2RowPrefactor q k *
        (∑' s : ℕ, Chapter01.Entry_1_3_2.literalTerm
          (a2GaussA q k) (a2GaussB q k) q s) := by rw [tsum_mul_left]
    _ = _ := by
      rw [Chapter01.Entry_1_3_2.tsum_literalTerm_eq_series
        (a2GaussA q k) (a2GaussB q k) q (a2GaussA_ne_zero q hq0 k)]

/-- The triangular limiting-Bailey weight for Slater's identity 80. -/
private noncomputable def a2Weight (q : ℂ) (k : ℕ) : ℂ :=
  q ^ RNotesQseries.triangular k

/-- The A(2) alpha coefficient after applying the limiting-Bailey weight. -/
private noncomputable def a2WeightedAlphaTerm (q : ℂ) (k : ℕ) : ℂ :=
  a2Alpha q k * a2Weight q k

private theorem a2Row_eq_closed
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) (k : ℕ) :
    (∑' s : ℕ, a2DoubleTerm q k s) =
      qPochhammerInfinity (-q) q / qPochhammerInfinity (q ^ 2) q *
        a2WeightedAlphaTerm q k := by
  have hcross := Chapter01.Entry_1_3_2.crossMultiplied
    (a2GaussA q k) (a2GaussB q k) q hq
    (a2GaussA_ne_zero q hq0 k)
    (a2Gauss_denominatorAdmissible q hq k)
  rw [Chapter01.Entry_1_3_2.crossMultipliedStatement] at hcross
  have hnegA : -a2GaussA q k * q = -q ^ (k + 1) := by
    unfold a2GaussA
    rw [pow_succ]
    ring
  have hposB : a2GaussB q k * q = q ^ (2 * k + 2) := by
    unfold a2GaussB
    rw [← pow_succ]
  rw [hnegA, hposB] at hcross
  have hposSplit := qPochhammerInfinity_eq_finite_mul_shift
    (q ^ 2) q hq (2 * k)
  have hposSplit' :
      qPochhammerInfinity (q ^ 2) q =
        Upstream.finiteQPoch (q ^ 2) q (2 * k) *
          qPochhammerInfinity (q ^ (2 * k + 2)) q := by
    simpa only [show q ^ 2 * q ^ (2 * k) = q ^ (2 * k + 2) by
      rw [← pow_add]
      congr 1
      omega] using hposSplit
  have hnegSplit := qPochhammerInfinity_eq_finite_mul_shift (-q) q hq k
  have hnegSplit' :
      qPochhammerInfinity (-q) q =
        Upstream.finiteQPoch (-q) q k *
          qPochhammerInfinity (-q ^ (k + 1)) q := by
    simpa only [show -q * q ^ k = -q ^ (k + 1) by rw [pow_succ']; ring]
      using hnegSplit
  have hfinite :=
    Chapter01.Entry_1_6_4.finiteQPoch_ne_zero_of_parameter_norm_lt_one
      (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq (2 * k)
  have hposInf := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q ^ 2) q (norm_q_pow_lt_one q hq 2 (by norm_num)) hq
  have hratio :
      Upstream.finiteQPoch (-q) q k /
          Upstream.finiteQPoch (q ^ 2) q (2 * k) *
            Chapter01.Entry_1_3_2.series
              (a2GaussA q k) (a2GaussB q k) q =
        qPochhammerInfinity (-q) q / qPochhammerInfinity (q ^ 2) q := by
    apply (eq_div_iff hposInf).2
    rw [hposSplit']
    field_simp [hfinite]
    calc
      Upstream.finiteQPoch (-q) q k *
            Chapter01.Entry_1_3_2.series
              (a2GaussA q k) (a2GaussB q k) q *
            qPochhammerInfinity (q ^ (2 * k + 2)) q =
          Upstream.finiteQPoch (-q) q k *
            (qPochhammerInfinity (q ^ (2 * k + 2)) q *
              Chapter01.Entry_1_3_2.series
                (a2GaussA q k) (a2GaussB q k) q) := by ring
      _ = Upstream.finiteQPoch (-q) q k *
            qPochhammerInfinity (-q ^ (k + 1)) q := by rw [hcross]
      _ = qPochhammerInfinity (-q) q := hnegSplit'.symm
  rw [a2Row_eq_qGaussSeries q hq0 k, a2RowPrefactor]
  simp only [a2WeightedAlphaTerm, a2Weight, div_eq_mul_inv]
  rw [show a2Alpha q k * Upstream.finiteQPoch (-q) q k *
          q ^ RNotesQseries.triangular k *
          (Upstream.finiteQPoch (q ^ 2) q (2 * k))⁻¹ *
          Chapter01.Entry_1_3_2.series
            (a2GaussA q k) (a2GaussB q k) q =
        (a2Alpha q k * q ^ RNotesQseries.triangular k) *
          (Upstream.finiteQPoch (-q) q k /
            Upstream.finiteQPoch (q ^ 2) q (2 * k) *
              Chapter01.Entry_1_3_2.series
                (a2GaussA q k) (a2GaussB q k) q) by
      simp only [div_eq_mul_inv]
      ring,
    hratio]
  ring

/-- The nonnegative-index theta contribution from residue block `r`. -/
private noncomputable def a2PositiveTerm (q : ℂ) (r : ℕ) : ℂ :=
  q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 8 * r) -
    q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 20 * r + 2)

/-- The negative-index theta contribution from residue block `r`. -/
private noncomputable def a2NegativeTerm (q : ℂ) (r : ℕ) : ℂ :=
  q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
      13 * (r + 1)) -
    q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
      (r + 1) + 2)

/-- The telescoping carry left by the modulo-three regrouping. -/
private noncomputable def a2ThetaCarry (q : ℂ) (r : ℕ) : ℂ :=
  q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 13 * r) -
    q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 8 * r)

private theorem a2Exponent_zero (r : ℕ) :
    6 * r ^ 2 + r + RNotesQseries.triangular (3 * r) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular r + 13 * r := by
  cases r with
  | zero => norm_num [Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have ht := RNotesQseries.two_mul_triangular (3 * (r + 1))
      simp at hb ht ⊢
      nlinarith

private theorem a2Exponent_one_first (r : ℕ) :
    6 * r ^ 2 + 5 * r + 1 +
        RNotesQseries.triangular (3 * r + 1) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular r + 20 * r + 2 := by
  cases r with
  | zero => norm_num [Chapter01.Entry_1_6_1.backwardTriangular,
      RNotesQseries.triangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have ht := RNotesQseries.two_mul_triangular (3 * (r + 1) + 1)
      simp at hb ht ⊢
      nlinarith

private theorem a2Exponent_one_second (r : ℕ) :
    6 * r ^ 2 + 7 * r + 2 +
        RNotesQseries.triangular (3 * r + 1) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        (r + 1) + 2 := by
  have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
  have ht := RNotesQseries.two_mul_triangular (3 * r + 1)
  simp at hb ht ⊢
  nlinarith

private theorem a2Exponent_two (r : ℕ) :
    6 * r ^ 2 + 11 * r + 5 +
        RNotesQseries.triangular (3 * r + 2) =
      21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        8 * (r + 1) := by
  have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
  have ht := RNotesQseries.two_mul_triangular (3 * r + 2)
  simp at hb ht ⊢
  nlinarith

private theorem a2WeightedAlpha_block (q : ℂ) (r : ℕ) :
    a2WeightedAlphaTerm q (3 * r) +
        a2WeightedAlphaTerm q (3 * r + 1) +
        a2WeightedAlphaTerm q (3 * r + 2) =
      a2PositiveTerm q r + a2NegativeTerm q r +
        a2ThetaCarry q r - a2ThetaCarry q (r + 1) := by
  rw [a2WeightedAlphaTerm, a2WeightedAlphaTerm, a2WeightedAlphaTerm,
    a2Weight, a2Weight, a2Weight,
    a2Alpha_three_mul, a2Alpha_three_mul_add_one,
    a2Alpha_three_mul_add_two, sub_mul, neg_mul,
    ← pow_add, ← pow_add, ← pow_add, ← pow_add,
    a2Exponent_zero, a2Exponent_one_first,
    a2Exponent_one_second, a2Exponent_two]
  unfold a2PositiveTerm a2NegativeTerm a2ThetaCarry
  ring

private theorem a2WeightedAlphaTerm_summable
    (q : ℂ) (hq : chapterDomain q) :
    Summable (a2WeightedAlphaTerm q) := by
  have htri := summable_norm_pow_triangular q hq
  have hmajor : Summable (fun k : ℕ =>
      2 * ‖q ^ RNotesQseries.triangular k‖) := htri.mul_left 2
  apply hmajor.of_norm_bounded
  intro k
  rw [a2WeightedAlphaTerm, a2Weight, norm_mul]
  nlinarith [norm_a2Alpha_le_two q hq k,
    norm_nonneg (q ^ RNotesQseries.triangular k)]

private theorem a2WeightedAlpha_tsum_blocks
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, a2WeightedAlphaTerm q k) =
      ∑' r : ℕ,
        (a2WeightedAlphaTerm q (3 * r) +
          a2WeightedAlphaTerm q (3 * r + 1) +
          a2WeightedAlphaTerm q (3 * r + 2)) := by
  let e : (ℕ × Fin 3) ≃ ℕ := (Nat.divModEquiv 3).symm
  have hw := a2WeightedAlphaTerm_summable q hq
  have hprod : Summable (fun p : ℕ × Fin 3 =>
      a2WeightedAlphaTerm q (p.1 * 3 + p.2)) := by
    simpa [e, Function.comp_def] using
      (e.summable_iff (f := a2WeightedAlphaTerm q)).mpr hw
  calc
    (∑' k : ℕ, a2WeightedAlphaTerm q k) =
        ∑' p : ℕ × Fin 3, a2WeightedAlphaTerm q (p.1 * 3 + p.2) := by
      simpa [e] using (e.tsum_eq (a2WeightedAlphaTerm q)).symm
    _ = ∑' r : ℕ, ∑' i : Fin 3,
          a2WeightedAlphaTerm q (r * 3 + i) := hprod.tsum_prod
    _ = _ := by
      apply tsum_congr
      intro r
      rw [tsum_fintype, Fin.sum_univ_three]
      norm_num
      ring

private theorem triangular_le_a2PositiveFirst (r : ℕ) :
    RNotesQseries.triangular r ≤
      21 * Chapter01.Entry_1_6_1.backwardTriangular r + 8 * r := by
  cases r with
  | zero => simp [RNotesQseries.triangular,
      Chapter01.Entry_1_6_1.backwardTriangular]
  | succ r =>
      have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
      have ht := RNotesQseries.two_mul_triangular (r + 1)
      simp at hb ht ⊢
      nlinarith

private theorem triangular_le_a2NegativeSecond (r : ℕ) :
    RNotesQseries.triangular r ≤
      21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        (r + 1) + 2 := by
  have hb := Entry_3_5_3.two_mul_backwardTriangular (r + 1)
  have ht := RNotesQseries.two_mul_triangular r
  simp at hb ht ⊢
  nlinarith

private theorem summable_qpow_of_triangular_le
    (q : ℂ) (hq : chapterDomain q) (e : ℕ → ℕ)
    (he : ∀ r, RNotesQseries.triangular r ≤ e r) :
    Summable (fun r : ℕ => q ^ e r) := by
  have htri := summable_norm_pow_triangular q hq
  apply htri.of_norm_bounded
  intro r
  simp only [norm_pow]
  exact pow_le_pow_of_le_one (norm_nonneg q) hq.le (he r)

private theorem a2PositiveTerm_summable
    (q : ℂ) (hq : chapterDomain q) : Summable (a2PositiveTerm q) := by
  apply (summable_qpow_of_triangular_le q hq
    (fun r => 21 * Chapter01.Entry_1_6_1.backwardTriangular r + 8 * r)
    triangular_le_a2PositiveFirst).sub
  apply summable_qpow_of_triangular_le q hq
  intro r
  exact (triangular_le_a2PositiveFirst r).trans (by omega)

private theorem a2NegativeTerm_summable
    (q : ℂ) (hq : chapterDomain q) : Summable (a2NegativeTerm q) := by
  have hfirst : Summable (fun r : ℕ =>
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        13 * (r + 1))) := by
    apply summable_qpow_of_triangular_le q hq
    intro r
    exact (triangular_le_a2NegativeSecond r).trans (by omega)
  have hsecond : Summable (fun r : ℕ =>
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        (r + 1) + 2)) :=
    summable_qpow_of_triangular_le q hq _ triangular_le_a2NegativeSecond
  exact hfirst.sub hsecond

private theorem a2ThetaCarry_summable
    (q : ℂ) (hq : chapterDomain q) : Summable (a2ThetaCarry q) := by
  have hfirst : Summable (fun r : ℕ =>
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 13 * r)) := by
    apply summable_qpow_of_triangular_le q hq
    intro r
    exact (triangular_le_a2PositiveFirst r).trans (by omega)
  have hsecond : Summable (fun r : ℕ =>
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 8 * r)) :=
    summable_qpow_of_triangular_le q hq _ triangular_le_a2PositiveFirst
  exact hfirst.sub hsecond

private theorem a2ThetaCarry_zero (q : ℂ) : a2ThetaCarry q 0 = 0 := by
  simp [a2ThetaCarry, Chapter01.Entry_1_6_1.backwardTriangular]

private theorem a2ThetaCarry_diff_tsum_zero
    (q : ℂ) (hq : chapterDomain q) :
    (∑' r : ℕ, (a2ThetaCarry q r - a2ThetaCarry q (r + 1))) = 0 := by
  have hc := a2ThetaCarry_summable q hq
  have hcShift : Summable (fun r : ℕ => a2ThetaCarry q (r + 1)) :=
    hc.comp_injective (fun _ _ h => by omega)
  have hsplit := hc.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, a2ThetaCarry_zero] at hsplit
  rw [zero_add] at hsplit
  rw [hc.tsum_sub hcShift]
  rw [hsplit, sub_self]

private theorem a2WeightedAlpha_tsum_eq_pair
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, a2WeightedAlphaTerm q k) =
      (∑' r : ℕ, a2PositiveTerm q r) +
        ∑' r : ℕ, a2NegativeTerm q r := by
  have hpair := (a2PositiveTerm_summable q hq).add
    (a2NegativeTerm_summable q hq)
  have hcarry := a2ThetaCarry_summable q hq
  have hcarryShift : Summable (fun r : ℕ => a2ThetaCarry q (r + 1)) :=
    hcarry.comp_injective (fun _ _ h => by omega)
  have hdiff := hcarry.sub hcarryShift
  rw [a2WeightedAlpha_tsum_blocks q hq]
  calc
    _ = ∑' r : ℕ,
        ((a2PositiveTerm q r + a2NegativeTerm q r) +
          (a2ThetaCarry q r - a2ThetaCarry q (r + 1))) := by
      apply tsum_congr
      intro r
      rw [a2WeightedAlpha_block]
      ring
    _ = (∑' r : ℕ, (a2PositiveTerm q r + a2NegativeTerm q r)) +
          ∑' r : ℕ,
            (a2ThetaCarry q r - a2ThetaCarry q (r + 1)) :=
      hpair.tsum_add hdiff
    _ = _ := by
      rw [a2ThetaCarry_diff_tsum_zero q hq, add_zero,
        (a2PositiveTerm_summable q hq).tsum_add
          (a2NegativeTerm_summable q hq)]

private theorem theta_q8_q13_natCast (q : ℂ) (r : ℕ) :
    ramanujanThetaTerm (q ^ 8) (q ^ 13) (r : ℤ) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 8 * r) := by
  rw [ramanujanThetaTerm_natCast, thetaNatTerm,
    show q ^ 8 * q ^ 13 = q ^ 21 by ring,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem theta_q8_q13_negSucc (q : ℂ) (r : ℕ) :
    ramanujanThetaTerm (q ^ 8) (q ^ 13) (-(((r + 1 : ℕ) : ℤ))) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        13 * (r + 1)) := by
  rw [ramanujanThetaTerm_neg_natCast, thetaNatTerm,
    show q ^ 8 * q ^ 13 = q ^ 21 by ring,
    ← pow_mul, ← pow_mul, ← pow_add]
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem theta_q_q20_negNat (q : ℂ) (r : ℕ) :
    q ^ 2 * ramanujanThetaTerm q (q ^ 20) (-(r : ℤ)) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular r + 20 * r + 2) := by
  rw [ramanujanThetaTerm_neg_natCast, thetaNatTerm,
    show q * q ^ 20 = q ^ 21 by ring,
    ← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem theta_q_q20_posSucc (q : ℂ) (r : ℕ) :
    q ^ 2 * ramanujanThetaTerm q (q ^ 20) ((r + 1 : ℕ) : ℤ) =
      q ^ (21 * Chapter01.Entry_1_6_1.backwardTriangular (r + 1) +
        (r + 1) + 2) := by
  rw [ramanujanThetaTerm_natCast, thetaNatTerm,
    show q * q ^ 20 = q ^ 21 by ring,
    ← pow_mul, ← pow_add, ← pow_add]
  congr 1
  simp [Chapter01.Entry_1_6_1.backwardTriangular,
    Nat.choose_two_right]
  omega

private theorem tsum_int_neg_nonneg
    (f : ℤ → ℂ) (hf : Summable f) :
    (∑' r : ℕ, f (-(r : ℤ))) + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ)) =
      ∑' j : ℤ, f j := by
  have hnonnegative : Summable (fun r : ℕ => f (r : ℤ)) :=
    hf.comp_injective (fun _ _ h => by exact_mod_cast h)
  have hnegative : Summable (fun r : ℕ => f (-((r + 1 : ℕ) : ℤ))) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnegAll : Summable (fun r : ℕ => f (-(r : ℤ))) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hposShift : Summable (fun r : ℕ => f ((r + 1 : ℕ) : ℤ)) :=
    hf.comp_injective (fun _ _ h => by omega)
  have hnegSplit := hnegAll.sum_add_tsum_nat_add 1
  have hposSplit := hnonnegative.sum_add_tsum_nat_add 1
  simp only [Finset.sum_range_one, Nat.cast_add, Nat.cast_one,
    Nat.cast_zero, neg_zero] at hnegSplit hposSplit
  have hnegSplit' :
      f 0 + (∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ))) =
        ∑' r : ℕ, f (-(r : ℤ)) := by
    calc
      _ = f 0 + (∑' r : ℕ, f (-((r : ℤ) + 1))) := by congr 1
      _ = _ := hnegSplit
  have hposSplit' :
      f 0 + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ)) =
        ∑' r : ℕ, f (r : ℤ) := by
    calc
      _ = f 0 + (∑' r : ℕ, f ((r : ℤ) + 1)) := by congr 1
      _ = _ := hposSplit
  calc
    (∑' r : ℕ, f (-(r : ℤ))) + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ)) =
        (∑' r : ℕ, f (r : ℤ)) +
          ∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)) := by
      calc
        _ = (f 0 + (∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)))) +
            ∑' r : ℕ, f ((r + 1 : ℕ) : ℤ) := by rw [hnegSplit']
        _ = (f 0 + (∑' r : ℕ, f ((r + 1 : ℕ) : ℤ))) +
            ∑' r : ℕ, f (-((r + 1 : ℕ) : ℤ)) := by ring
        _ = _ := by rw [hposSplit']
    _ = ∑' j : ℤ,
          Int.rec (fun r : ℕ => f (r : ℤ))
            (fun r : ℕ => f (-((r + 1 : ℕ) : ℤ))) j :=
      (tsum_int_rec hnonnegative hnegative).symm
    _ = ∑' j : ℤ, f j := by
      apply tsum_congr
      intro j
      cases j <;> rfl

private theorem a2Pair_tsum_eq_thetaNumerator
    (q : ℂ) (hq : chapterDomain q) :
    (∑' r : ℕ, a2PositiveTerm q r) +
        (∑' r : ℕ, a2NegativeTerm q r) = thetaNumerator q := by
  have hq21 := norm_q_pow_lt_one q hq 21 (by norm_num)
  have htheta1 := thetaSummable_of_norm_mul_lt_one (q ^ 8) (q ^ 13)
    (by simpa [show q ^ 8 * q ^ 13 = q ^ 21 by ring] using hq21)
  have htheta2 := thetaSummable_of_norm_mul_lt_one q (q ^ 20)
    (by simpa [show q * q ^ 20 = q ^ 21 by ring] using hq21)
  have h1pos : Summable (fun r : ℕ =>
      ramanujanThetaTerm (q ^ 8) (q ^ 13) (r : ℤ)) :=
    htheta1.comp_injective (fun _ _ h => by exact_mod_cast h)
  have h1neg : Summable (fun r : ℕ =>
      ramanujanThetaTerm (q ^ 8) (q ^ 13) (-(((r + 1 : ℕ) : ℤ)))) :=
    htheta1.comp_injective (fun _ _ h => by omega)
  have h2neg : Summable (fun r : ℕ =>
      q ^ 2 * ramanujanThetaTerm q (q ^ 20) (-(r : ℤ))) :=
    (htheta2.comp_injective (fun _ _ h => by omega)).mul_left (q ^ 2)
  have h2pos : Summable (fun r : ℕ =>
      q ^ 2 * ramanujanThetaTerm q (q ^ 20) ((r + 1 : ℕ) : ℤ)) :=
    (htheta2.comp_injective (fun _ _ h => by omega)).mul_left (q ^ 2)
  have hpositive :
      (∑' r : ℕ, a2PositiveTerm q r) =
        (∑' r : ℕ, ramanujanThetaTerm (q ^ 8) (q ^ 13) (r : ℤ)) -
          ∑' r : ℕ, q ^ 2 * ramanujanThetaTerm q (q ^ 20) (-(r : ℤ)) := by
    rw [← h1pos.tsum_sub h2neg]
    apply tsum_congr
    intro r
    rw [a2PositiveTerm, theta_q8_q13_natCast, theta_q_q20_negNat]
  have hnegative :
      (∑' r : ℕ, a2NegativeTerm q r) =
        (∑' r : ℕ,
            ramanujanThetaTerm (q ^ 8) (q ^ 13) (-(((r + 1 : ℕ) : ℤ)))) -
          ∑' r : ℕ,
            q ^ 2 * ramanujanThetaTerm q (q ^ 20) ((r + 1 : ℕ) : ℤ) := by
    rw [← h1neg.tsum_sub h2pos]
    apply tsum_congr
    intro r
    rw [a2NegativeTerm, theta_q8_q13_negSucc, theta_q_q20_posSucc]
  rw [hpositive, hnegative, thetaNumerator]
  have htheta1Split :
      (∑' r : ℕ, ramanujanThetaTerm (q ^ 8) (q ^ 13) (r : ℤ)) +
          (∑' r : ℕ,
            ramanujanThetaTerm (q ^ 8) (q ^ 13) (-(((r + 1 : ℕ) : ℤ)))) =
        ramanujanTheta (q ^ 8) (q ^ 13) := by
    rw [ramanujanTheta]
    calc
      _ = ∑' j : ℤ,
          Int.rec
            (fun r : ℕ => ramanujanThetaTerm (q ^ 8) (q ^ 13) (r : ℤ))
            (fun r : ℕ => ramanujanThetaTerm (q ^ 8) (q ^ 13)
              (-(((r + 1 : ℕ) : ℤ)))) j :=
        (tsum_int_rec h1pos h1neg).symm
      _ = ∑' j : ℤ, ramanujanThetaTerm (q ^ 8) (q ^ 13) j := by
        apply tsum_congr
        intro j
        cases j <;> rfl
  have htheta2Split :
      (∑' r : ℕ, q ^ 2 * ramanujanThetaTerm q (q ^ 20) (-(r : ℤ))) +
          (∑' r : ℕ,
            q ^ 2 * ramanujanThetaTerm q (q ^ 20) ((r + 1 : ℕ) : ℤ)) =
        q ^ 2 * ramanujanTheta q (q ^ 20) := by
    rw [tsum_mul_left, tsum_mul_left, ← mul_add, ramanujanTheta,
      tsum_int_neg_nonneg (ramanujanThetaTerm q (q ^ 20)) htheta2]
  linear_combination htheta1Split - htheta2Split

private theorem a2WeightedAlpha_tsum_eq_thetaNumerator
    (q : ℂ) (hq : chapterDomain q) :
    (∑' k : ℕ, a2WeightedAlphaTerm q k) = thetaNumerator q := by
  rw [a2WeightedAlpha_tsum_eq_pair q hq,
    a2Pair_tsum_eq_thetaNumerator q hq]

/-! ## Slater's identity 80 and the first source equality -/

/-- The finite `A(2)` Bailey pair, absolute double summability, and q-Gauss
row evaluation give Slater's identity 80. -/
theorem slaterSeries_eq_thetaNumerator
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterSeries q =
      qPochhammerInfinity (-q) q / qPochhammerInfinity q q *
        thetaNumerator q := by
  have hdouble : Summable (fun p : ℕ × ℕ =>
      a2DoubleTerm q p.1 p.2) := by
    first | exact a2DoubleTerm_summable q hq
          | (have hsimpa_aux := a2DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux; exact hsimpa_aux)
          | (have hsimpa_aux := a2DoubleTerm_summable q hq; simp [Function.uncurry_apply_pair] at hsimpa_aux ⊢; exact hsimpa_aux)
          | (delta Function.uncurry_apply_pair; simpa [Function.uncurry_apply_pair] using a2DoubleTerm_summable q hq)
          | (convert a2DoubleTerm_summable q hq using 2 <;> first | rfl | (funext n; simp [Function.uncurry_apply_pair]) | simp [Function.uncurry_apply_pair])
          | simpa [Function.uncurry_apply_pair] using a2DoubleTerm_summable q hq
  have hraw :
      (1 - q) * slaterSeries q =
        qPochhammerInfinity (-q) q /
            qPochhammerInfinity (q ^ 2) q * thetaNumerator q := by
    rw [← a2DoubleSeries_eq_slaterSeries q hq]
    calc
      (∑' p : ℕ × ℕ, a2DoubleTerm q p.1 p.2) =
          ∑' k : ℕ, ∑' s : ℕ, a2DoubleTerm q k s := hdouble.tsum_prod
      _ = ∑' k : ℕ,
            (qPochhammerInfinity (-q) q /
                qPochhammerInfinity (q ^ 2) q) *
              a2WeightedAlphaTerm q k := by
        apply tsum_congr
        exact a2Row_eq_closed q hq hq0
      _ = (qPochhammerInfinity (-q) q /
              qPochhammerInfinity (q ^ 2) q) *
            (∑' k : ℕ, a2WeightedAlphaTerm q k) := by
        rw [tsum_mul_left]
      _ = _ := by rw [a2WeightedAlpha_tsum_eq_thetaNumerator q hq]
  have hqOne : (1 - q : ℂ) ≠ 0 := by
    apply sub_ne_zero.mpr
    intro h
    have : q = 1 := h.symm
    subst q
    norm_num [chapterDomain] at hq
  have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
  have htail := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (q ^ 2) q hq2 hq
  have hsplit := qPochhammerInfinity_eq_finite_mul_shift q q hq 1
  have hsplit' :
      qPochhammerInfinity q q =
        (1 - q) * qPochhammerInfinity (q ^ 2) q := by
    simpa [Upstream.finiteQPoch, pow_two] using hsplit
  apply mul_left_cancel₀ hqOne
  rw [hraw, hsplit']
  field_simp [hqOne, htail]

/-- At `q=0`, only the zeroth source summand survives. -/
theorem sourceSeries_zero : sourceSeries 0 = 1 := by
  rw [sourceSeries, tsum_eq_single 0]
  · simp [sourceTerm, Upstream.finiteQPoch]
  · intro n hn
    have hnpos : 0 < n := Nat.pos_of_ne_zero hn
    have hexponent : 0 < n ^ 2 + 2 * n := by nlinarith
    simp [sourceTerm, zero_pow (Nat.ne_of_gt hexponent)]

/-- The limiting-Heine specialization and Slater evaluation used in the
first equality of (3.5.15). -/
theorem firstSourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    qPochhammerInfinity q (q ^ 2) * slaterSeries q =
        qPochhammerInfinity (-q) q * sourceSeries q ∧
      slaterSeries q =
        qPochhammerInfinity (-q) q / qPochhammerInfinity q q *
          thetaNumerator q := by
  exact ⟨sourceSeries_heine_bridge q hq,
    slaterSeries_eq_thetaNumerator q hq hq0⟩

theorem firstStatement_proof (q : ℂ) (hq : chapterDomain q) :
    firstStatement q := by
  by_cases hq0 : q = 0
  · subst q
    rw [firstStatement, sourceSeries_zero, thetaQuotient]
    simp [thetaNumerator, ramanujanTheta_right_zero,
      Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  · have hq2 := norm_q_pow_lt_one q hq 2 (by norm_num)
    have hheine := sourceSeries_heine_bridge q hq
    have hslater := slaterSeries_eq_thetaNumerator q hq hq0
    have hsplit := qPochhammerInfinity_even_odd q q hq
    have hodd0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
      q (q ^ 2) hq hq2
    have hneg0 := qPochhammerInfinity_ne_zero_of_norm_lt_one
      (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq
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

/-! ## The quintuple-product specialization -/

theorem thetaNumerator_eq_quintupleSeries
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    thetaNumerator q =
      Upstream.quintupleTheoremSeries (q ^ 7) (q ^ 2)⁻¹ := by
  have hlambda : (-q : ℂ) ≠ 0 := neg_ne_zero.mpr hq0
  have hx : (-(q ^ 2) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 hq0)
  have hsource :
      PartI.Chapter01.Entry_1_2_1.sourceDomain (-q) (-(q ^ 2)) := by
    change ‖(-q) * (-(q ^ 2)) ^ 3‖ < 1
    rw [show (-q : ℂ) * (-(q ^ 2)) ^ 3 = q ^ 7 by ring]
    exact norm_q_pow_lt_one q hq 7 (by norm_num)
  have hseries :=
    PartI.Chapter01.Entry_1_2_1.quintupleTheoremSeries_substitution
      (-q) (-(q ^ 2)) hlambda hx hsource
  have hbase : (-q : ℂ) * (-(q ^ 2)) ^ 3 = q ^ 7 := by ring
  have hz : -((-(q ^ 2) : ℂ)⁻¹) = (q ^ 2)⁻¹ := by
    field_simp [hq0]
  rw [hbase, hz] at hseries
  rw [thetaNumerator, hseries]
  unfold PartI.Chapter01.Entry_1_2_1.lhs
  rw [show -(((-q : ℂ) ^ 2) * (-(q ^ 2)) ^ 3) = q ^ 8 by ring,
    show -((-q : ℂ) * (-(q ^ 2)) ^ 6) = q ^ 13 by ring,
    show -(-q : ℂ) = q by ring,
    show -(((-q : ℂ) ^ 2) * (-(q ^ 2)) ^ 9) = q ^ 20 by ring]
  ring

theorem thetaNumerator_eq_quintupleProduct
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    thetaNumerator q = quintupleProduct q := by
  rw [thetaNumerator_eq_quintupleSeries q hq hq0, quintupleProduct]
  exact (Upstream.quintupleTheorem_identity
    (q ^ 7) (q ^ 2)⁻¹
    (norm_q_pow_lt_one q hq 7 (by norm_num))
    (pow_ne_zero 7 hq0)
    (inv_ne_zero (pow_ne_zero 2 hq0))).symm

theorem quintupleProduct_formula
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        qPochhammerInfinity (q ^ 5) (q ^ 7) *
        qPochhammerInfinity (q ^ 2) (q ^ 7) *
        qPochhammerInfinity (q ^ 3) (q ^ 14) *
        qPochhammerInfinity (q ^ 11) (q ^ 14) := by
  have hproduct := Upstream.quintupleTheoremProduct_eq_qPochhammer
    (q ^ 7) (q ^ 2)⁻¹ (norm_q_pow_lt_one q hq 7 (by norm_num))
  have hzq : (q ^ 2)⁻¹ * q ^ 7 = q ^ 5 := by field_simp [hq0]
  have hzinv : ((q ^ 2)⁻¹ : ℂ)⁻¹ = q ^ 2 := inv_inv (q ^ 2)
  have hzsq : ((q ^ 2)⁻¹ : ℂ) ^ 2 * q ^ 7 = q ^ 3 := by
    field_simp [hq0]
  have hzinvsq : (((q ^ 2)⁻¹ : ℂ)⁻¹) ^ 2 * q ^ 7 = q ^ 11 := by
    rw [hzinv]
    ring
  have hbase : (q ^ 7) ^ 2 = q ^ 14 := by ring
  rw [quintupleProduct, hproduct, hzq, hzinvsq, hzinv, hzsq, hbase]

/-- The second representation of `S` in Slater's equation 80, reproduced
exactly in the source proof before the two Jacobi triple-product steps. -/
theorem slaterValue_eq_secondProduct
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterValue q = slaterSecondProduct q := by
  have hneg := qPochhammerInfinity_ne_zero_of_norm_lt_one
    (-q) q (by first | exact hq | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux; exact hsimpa_aux) | (have hsimpa_aux := hq; simp [chapterDomain] at hsimpa_aux ⊢; exact hsimpa_aux) | (delta chapterDomain; simpa [chapterDomain] using hq) | (convert hq using 2 <;> first | rfl | (funext n; simp [chapterDomain]) | simp [chapterDomain]) | simpa [chapterDomain] using hq ) hq
  have hpos := qPochhammerInfinity_ne_zero_of_norm_lt_one q q hq hq
  have hpair := qPochhammerInfinity_mul_neg q q hq
  rw [slaterValue, slaterSecondProduct,
    slaterSeries_eq_thetaNumerator q hq hq0,
    thetaNumerator_eq_quintupleProduct q hq hq0,
    quintupleProduct_formula q hq hq0]
  rw [← hpair]
  field_simp [hneg, hpos]

theorem thetaProduct_q2_q5
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (q ^ 2) (q ^ 5) =
      qPochhammerInfinity (-(q ^ 2)) (q ^ 7) *
        qPochhammerInfinity (-(q ^ 5)) (q ^ 7) *
        qPochhammerInfinity (q ^ 7) (q ^ 7) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  rw [ramanujanTheta_eq_thetaProduct (q ^ 2) (q ^ 5)
    (pow_ne_zero 2 hq0) (pow_ne_zero 5 hq0)
    (by simpa [show q ^ 2 * q ^ 5 = q ^ 7 by ring] using hq7)]
  simp [ramanujanThetaProduct, show q ^ 2 * q ^ 5 = q ^ 7 by ring]

theorem thetaProduct_neg_q3_neg_q4
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    ramanujanTheta (-(q ^ 3)) (-(q ^ 4)) =
      qPochhammerInfinity (q ^ 3) (q ^ 7) *
        qPochhammerInfinity (q ^ 4) (q ^ 7) *
        qPochhammerInfinity (q ^ 7) (q ^ 7) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  rw [ramanujanTheta_eq_thetaProduct (-(q ^ 3)) (-(q ^ 4))
    (neg_ne_zero.mpr (pow_ne_zero 3 hq0))
    (neg_ne_zero.mpr (pow_ne_zero 4 hq0))
    (by simpa [show (-(q ^ 3)) * (-(q ^ 4)) = q ^ 7 by ring] using hq7)]
  simp [ramanujanThetaProduct,
    show (-(q ^ 3)) * (-(q ^ 4)) = q ^ 7 by ring]

theorem quintupleProduct_mul_theta
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    quintupleProduct q * ramanujanTheta (q ^ 2) (q ^ 5) =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        ramanujanTheta (-(q ^ 3)) (-(q ^ 4)) := by
  have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
  have hpair2 := qPochhammerInfinity_mul_neg (q ^ 2) (q ^ 7) hq7
  have hpair5 := qPochhammerInfinity_mul_neg (q ^ 5) (q ^ 7) hq7
  have hsplit3 := qPochhammerInfinity_even_odd (q ^ 3) (q ^ 7) hq7
  have hsplit4 := qPochhammerInfinity_even_odd (q ^ 4) (q ^ 7) hq7
  have hbase : (q ^ 7) ^ 2 = q ^ 14 := by ring
  have hpair2' :
      qPochhammerInfinity (q ^ 2) (q ^ 7) *
          qPochhammerInfinity (-(q ^ 2)) (q ^ 7) =
        qPochhammerInfinity (q ^ 4) (q ^ 14) := by
    simpa [hbase, show (q ^ 2) ^ 2 = q ^ 4 by ring] using hpair2
  have hpair5' :
      qPochhammerInfinity (q ^ 5) (q ^ 7) *
          qPochhammerInfinity (-(q ^ 5)) (q ^ 7) =
        qPochhammerInfinity (q ^ 10) (q ^ 14) := by
    simpa [hbase, show (q ^ 5) ^ 2 = q ^ 10 by ring] using hpair5
  have hsplit3' :
      qPochhammerInfinity (q ^ 3) (q ^ 7) =
        qPochhammerInfinity (q ^ 3) (q ^ 14) *
          qPochhammerInfinity (q ^ 10) (q ^ 14) := by
    simpa [hbase, show q ^ 3 * q ^ 7 = q ^ 10 by ring] using hsplit3
  have hsplit4' :
      qPochhammerInfinity (q ^ 4) (q ^ 7) =
        qPochhammerInfinity (q ^ 4) (q ^ 14) *
          qPochhammerInfinity (q ^ 11) (q ^ 14) := by
    simpa [hbase, show q ^ 4 * q ^ 7 = q ^ 11 by ring] using hsplit4
  rw [quintupleProduct_formula q hq hq0,
    thetaProduct_q2_q5 q hq hq0,
    thetaProduct_neg_q3_neg_q4 q hq hq0]
  calc
    _ = qPochhammerInfinity (q ^ 7) (q ^ 7) ^ 2 *
          (qPochhammerInfinity (q ^ 2) (q ^ 7) *
            qPochhammerInfinity (-(q ^ 2)) (q ^ 7)) *
          (qPochhammerInfinity (q ^ 5) (q ^ 7) *
            qPochhammerInfinity (-(q ^ 5)) (q ^ 7)) *
          qPochhammerInfinity (q ^ 3) (q ^ 14) *
          qPochhammerInfinity (q ^ 11) (q ^ 14) := by ring
    _ = qPochhammerInfinity (q ^ 7) (q ^ 7) ^ 2 *
          qPochhammerInfinity (q ^ 4) (q ^ 14) *
          qPochhammerInfinity (q ^ 10) (q ^ 14) *
          qPochhammerInfinity (q ^ 3) (q ^ 14) *
          qPochhammerInfinity (q ^ 11) (q ^ 14) := by
      rw [hpair2', hpair5']
    _ = _ := by rw [hsplit3', hsplit4']; ring

theorem theta_q2_q5_ne_zero (q : ℂ) (hq : chapterDomain q) :
    ramanujanTheta (q ^ 2) (q ^ 5) ≠ 0 := by
  by_cases hq0 : q = 0
  · subst q
    rw [show (0 : ℂ) ^ 5 = 0 by norm_num, ramanujanTheta_right_zero]
    norm_num
  · have hq7 := norm_q_pow_lt_one q hq 7 (by norm_num)
    rw [thetaProduct_q2_q5 q hq hq0]
    exact mul_ne_zero
      (mul_ne_zero
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-(q ^ 2)) (q ^ 7)
          (by simpa using norm_q_pow_lt_one q hq 2 (by norm_num)) hq7)
        (qPochhammerInfinity_ne_zero_of_norm_lt_one
          (-(q ^ 5)) (q ^ 7)
          (by simpa using norm_q_pow_lt_one q hq 5 (by norm_num)) hq7))
      (qPochhammerInfinity_ne_zero_of_norm_lt_one
        (q ^ 7) (q ^ 7) hq7 hq7)

theorem thetaNumerator_mul_theta
    (q : ℂ) (hq : chapterDomain q) :
    thetaNumerator q * ramanujanTheta (q ^ 2) (q ^ 5) =
      qPochhammerInfinity (q ^ 7) (q ^ 7) *
        ramanujanTheta (-(q ^ 3)) (-(q ^ 4)) := by
  by_cases hq0 : q = 0
  · subst q
    simp [thetaNumerator, ramanujanTheta_right_zero,
      Chapter01.Entry_1_7_3.qPochhammerInfinity_zero_base]
  · rw [thetaNumerator_eq_quintupleProduct q hq hq0]
    exact quintupleProduct_mul_theta q hq hq0

/-- The printed second Slater-80 product representation, followed by the
product cancellation underlying the second equality in (3.5.15). -/
theorem secondSourceSpecializations
    (q : ℂ) (hq : chapterDomain q) (hq0 : q ≠ 0) :
    slaterValue q = slaterSecondProduct q ∧
      thetaNumerator q * ramanujanTheta (q ^ 2) (q ^ 5) =
        qPochhammerInfinity (q ^ 7) (q ^ 7) *
          ramanujanTheta (-(q ^ 3)) (-(q ^ 4)) := by
  exact ⟨slaterValue_eq_secondProduct q hq hq0,
    thetaNumerator_mul_theta q hq⟩

theorem secondStatement_proof (q : ℂ) (hq : chapterDomain q) :
    secondStatement q := by
  rw [secondStatement, thetaQuotient, productQuotient]
  have htheta := theta_q2_q5_ne_zero q hq
  field_simp [htheta]
  rw [thetaNumerator_mul_theta q hq]

end RNotes.PartII.Chapter03.Entry_3_5_5


