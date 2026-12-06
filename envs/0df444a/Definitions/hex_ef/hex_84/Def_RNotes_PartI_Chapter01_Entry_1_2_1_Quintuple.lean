-- Prove2me | Definitions.hex_ef.hex_84.Def_RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
-- name    : RNotes_PartI_Chapter01_Entry_1_2_1_Quintuple
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T08:02:33.4359+00:00
-- url     : https://prove2.me/theorems/ef84e6b7-d724-537c-af52-e74a7c9b6075
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.Entry_1_2_1_Quintuple
-- statement:
--   Support module `RNotes.PartI.Chapter01.Entry_1_2_1_Quintuple` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 22 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.Entry_1_2_1_Quintuple of the rnote repository at 70aab5fc.

import Definitions.hex_73.hex_f5.Def_RNotes_Foundation_RamanujanThetaProduct
import Definitions.hex_0c.hex_f9.Def_RNotes_PartI_Chapter01_Entry_1_2_1
import Definitions.hex_cd.hex_c4.Def_RNotes_Upstream_QuintupleProduct

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# Part I, Entry 1.2.1: quintuple-product proof

This file derives the denominator-cleared source identity from Chan's
quintuple product theorem.  It proves the series substitution termwise,
identifies the five product factors by q-Pochhammer algebra, and closes the
two degenerate parameter branches separately.  The proof uses integer powers
throughout and introduces no square-root parameterization of `f(a,b)`.
-/

namespace RNotes.PartI.Chapter01.Entry_1_2_1

open RNotes

/-! ## Integer exponent arithmetic -/

/-- Clearing the denominator in the forward triangular exponent. -/
private theorem two_mul_thetaForwardInteger (n : ℤ) :
    2 * thetaForwardInteger n = n * (n + 1) := by
  unfold thetaForwardInteger
  rw [mul_comm]
  exact Int.ediv_mul_cancel (Int.two_dvd_mul_add_one n)

/-- Clearing the denominator in the backward triangular exponent. -/
private theorem two_mul_thetaBackwardInteger (n : ℤ) :
    2 * thetaBackwardInteger n = n * (n - 1) := by
  unfold thetaBackwardInteger
  rw [mul_comm]
  have hdiv : (2 : ℤ) ∣ n * (n - 1) := by
    convert Int.two_dvd_mul_add_one (n - 1) using 1
    ring
  exact Int.ediv_mul_cancel hdiv

/-- The quintuple-series exponent is integral after multiplication by two. -/
private theorem two_mul_quintupleSeriesExponent (n : ℤ) :
    2 * (n * (3 * n + 1) / 2) = n * (3 * n + 1) := by
  rw [mul_comm]
  apply Int.ediv_mul_cancel
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · exact ⟨k * (3 * n + 1), by rw [hk]; ring⟩
  · exact ⟨n * (3 * k + 2), by rw [hk]; ring⟩

/--
The powers of `lambda` in the first theta monomial combine to the
quintuple-series exponent `n(3n+1)/2`.
-/
private theorem thetaExponent_lambda (n : ℤ) :
    2 * thetaForwardInteger n + thetaBackwardInteger n =
      n * (3 * n + 1) / 2 := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n,
    two_mul_quintupleSeriesExponent n]

/-- The first theta branch has the `x`-exponent contributed by `z^(3n)`. -/
private theorem thetaExponent_x_first (n : ℤ) :
    3 * thetaForwardInteger n + 6 * thetaBackwardInteger n =
      3 * (n * (3 * n + 1) / 2) - 3 * n := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n,
    two_mul_quintupleSeriesExponent n]

/--
After the reindexing `n ↦ -n`, the second theta branch has the
`x`-exponent contributed by `z^(-3n-1)`.
-/
private theorem thetaExponent_x_second (n : ℤ) :
    9 * thetaForwardInteger n + 1 =
      3 * (n * (3 * n + 1) / 2) + 3 * n + 1 := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_quintupleSeriesExponent n]

/-- The two triangular exponents have total parity `n²`. -/
private theorem thetaExponent_sign (n : ℤ) :
    thetaForwardInteger n + thetaBackwardInteger n = n * n := by
  nlinarith [two_mul_thetaForwardInteger n,
    two_mul_thetaBackwardInteger n]

/-- The sign in the first quintuple branch agrees with the theta sign. -/
private theorem negOneZpow_three_mul (n : ℤ) :
    (-1 : ℂ) ^ (3 * n) = (-1 : ℂ) ^ (n * n) := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hleft : Even (3 * n) := ⟨3 * k, by rw [hk]; ring⟩
    have hright : Even (n * n) := ⟨2 * k * k, by rw [hk]; ring⟩
    simp [neg_one_zpow_eq_ite, hleft, hright]
  · have hleft : ¬Even (3 * n) := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      omega
    have hright : ¬Even (n * n) := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      ring_nf at hj
      omega
    simp [neg_one_zpow_eq_ite, hleft, hright]

/--
The second quintuple branch has the opposite theta sign; its subtraction in
Chan's term therefore becomes the plus sign in Entry 1.2.1.
-/
private theorem negOneZpow_second (n : ℤ) :
    (-1 : ℂ) ^ (-(3 * n) - 1) = -((-1 : ℂ) ^ (n * n)) := by
  rcases Int.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
  ·
    have hleft : ¬Even (-(3 * n) - 1) := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      omega
    have hright : Even (n * n) := ⟨2 * k * k, by rw [hk]; ring⟩
    simp [neg_one_zpow_eq_ite, hleft, hright]
  ·
    have hleft : Even (-(3 * n) - 1) :=
      ⟨-3 * k - 2, by rw [hk]; ring⟩
    have hright : ¬Even (n * n) := by
      rintro ⟨j, hj⟩
      rw [hk] at hj
      ring_nf at hj
      omega
    simp [neg_one_zpow_eq_ite, hleft, hright]

/-! ## The two monomial branches -/

/--
The `z^(3n)` monomial in Chan's series is exactly the first direct theta
term after `q = lambda*x³` and `z = -x⁻¹`.
-/
private theorem quintupleSeries_firstBranch
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0) (n : ℤ) :
    (lambda * x ^ 3) ^
          RNotes.Upstream.quintupleTheoremSeriesExponentIndex n *
        (-x⁻¹) ^ (3 * n) =
      ramanujanThetaTerm (-(lambda ^ 2 * x ^ 3))
        (-(lambda * x ^ 6)) n := by
  have hminus : (-1 : ℂ) ≠ 0 := by norm_num
  have hqpow :
      (lambda * x ^ 3) ^
          RNotes.Upstream.quintupleTheoremSeriesExponentIndex n =
        lambda ^ (n * (3 * n + 1) / 2) *
          x ^ (3 * (n * (3 * n + 1) / 2)) := by
    rw [← zpow_natCast,
      RNotes.Upstream.quintupleTheoremSeriesExponentIndex_cast,
      mul_zpow]
    congr 1
    simpa using
      (zpow_mul x (3 : ℤ) (n * (3 * n + 1) / 2)).symm
  have hzpow :
      (-x⁻¹) ^ (3 * n) =
        (-1 : ℂ) ^ (3 * n) * x ^ (-(3 * n)) := by
    rw [show (-x⁻¹ : ℂ) = (-1 : ℂ) * x ^ (-1 : ℤ) by
      rw [zpow_neg_one]
      ring]
    rw [mul_zpow]
    congr 1
    rw [← zpow_mul]
    congr 1
    ring
  have htheta :
      ramanujanThetaTerm (-(lambda ^ 2 * x ^ 3))
          (-(lambda * x ^ 6)) n =
        (-1 : ℂ) ^
            (thetaForwardInteger n + thetaBackwardInteger n) *
          lambda ^
            (2 * thetaForwardInteger n + thetaBackwardInteger n) *
          x ^
            (3 * thetaForwardInteger n +
              6 * thetaBackwardInteger n) := by
    rw [ramanujanThetaTerm]
    rw [← zpow_natCast, thetaForwardExponent_cast,
      ← zpow_natCast (-(lambda * x ^ 6)) (thetaBackwardExponent n),
      thetaBackwardExponent_cast]
    rw [show (-(lambda ^ 2 * x ^ 3) : ℂ) =
        (-1 : ℂ) * lambda ^ 2 * x ^ 3 by ring,
      show (-(lambda * x ^ 6) : ℂ) =
        (-1 : ℂ) * lambda * x ^ 6 by ring]
    simp only [mul_zpow]
    have hlambda2 :
        (lambda ^ 2 : ℂ) ^ thetaForwardInteger n =
          lambda ^ (2 * thetaForwardInteger n) := by
      simpa using
        (zpow_mul lambda (2 : ℤ) (thetaForwardInteger n)).symm
    have hx3 :
        (x ^ 3 : ℂ) ^ thetaForwardInteger n =
          x ^ (3 * thetaForwardInteger n) := by
      simpa using
        (zpow_mul x (3 : ℤ) (thetaForwardInteger n)).symm
    have hx6 :
        (x ^ 6 : ℂ) ^ thetaBackwardInteger n =
          x ^ (6 * thetaBackwardInteger n) := by
      simpa using
        (zpow_mul x (6 : ℤ) (thetaBackwardInteger n)).symm
    rw [hlambda2, hx3, hx6]
    rw [show
        (-1 : ℂ) ^ thetaForwardInteger n *
              lambda ^ (2 * thetaForwardInteger n) *
              x ^ (3 * thetaForwardInteger n) *
            ((-1 : ℂ) ^ thetaBackwardInteger n *
              lambda ^ thetaBackwardInteger n *
              x ^ (6 * thetaBackwardInteger n)) =
          ((-1 : ℂ) ^ thetaForwardInteger n *
            (-1 : ℂ) ^ thetaBackwardInteger n) *
          (lambda ^ (2 * thetaForwardInteger n) *
            lambda ^ thetaBackwardInteger n) *
          (x ^ (3 * thetaForwardInteger n) *
            x ^ (6 * thetaBackwardInteger n)) by ring]
    rw [← zpow_add₀ hminus, ← zpow_add₀ hlambda,
      ← zpow_add₀ hx]
  rw [hqpow, hzpow, htheta]
  rw [show
      lambda ^ (n * (3 * n + 1) / 2) *
            x ^ (3 * (n * (3 * n + 1) / 2)) *
          ((-1 : ℂ) ^ (3 * n) * x ^ (-(3 * n))) =
        (-1 : ℂ) ^ (3 * n) *
          lambda ^ (n * (3 * n + 1) / 2) *
          (x ^ (3 * (n * (3 * n + 1) / 2)) *
            x ^ (-(3 * n))) by ring]
  rw [← zpow_add₀ hx]
  rw [negOneZpow_three_mul, thetaExponent_sign,
    thetaExponent_lambda, thetaExponent_x_first]
  congr 3

/--
The `z^(-3n-1)` monomial is the negative of `x` times the second theta
term at `-n`; this is the branch that changes Chan's subtraction to addition.
-/
private theorem quintupleSeries_secondBranch
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0) (n : ℤ) :
    (lambda * x ^ 3) ^
          RNotes.Upstream.quintupleTheoremSeriesExponentIndex n *
        (-x⁻¹) ^ (-(3 * n) - 1) =
      -x * ramanujanThetaTerm (-lambda)
        (-(lambda ^ 2 * x ^ 9)) (-n) := by
  have hminus : (-1 : ℂ) ≠ 0 := by norm_num
  have hqpow :
      (lambda * x ^ 3) ^
          RNotes.Upstream.quintupleTheoremSeriesExponentIndex n =
        lambda ^ (n * (3 * n + 1) / 2) *
          x ^ (3 * (n * (3 * n + 1) / 2)) := by
    rw [← zpow_natCast,
      RNotes.Upstream.quintupleTheoremSeriesExponentIndex_cast,
      mul_zpow]
    congr 1
    simpa using
      (zpow_mul x (3 : ℤ) (n * (3 * n + 1) / 2)).symm
  have hzpow :
      (-x⁻¹) ^ (-(3 * n) - 1) =
        (-1 : ℂ) ^ (-(3 * n) - 1) * x ^ (3 * n + 1) := by
    rw [show (-x⁻¹ : ℂ) = (-1 : ℂ) * x ^ (-1 : ℤ) by
      rw [zpow_neg_one]
      ring]
    rw [mul_zpow]
    have hxpow :
        (x ^ (-1 : ℤ)) ^ (-(3 * n) - 1) =
          x ^ (3 * n + 1) := by
      rw [← zpow_mul]
      congr 1
      ring
    rw [hxpow]
  have htheta :
      ramanujanThetaTerm (-lambda)
          (-(lambda ^ 2 * x ^ 9)) (-n) =
        (-1 : ℂ) ^
            (thetaForwardInteger n + thetaBackwardInteger n) *
          lambda ^
            (2 * thetaForwardInteger n + thetaBackwardInteger n) *
          x ^ (9 * thetaForwardInteger n) := by
    rw [ramanujanThetaTerm_swap_neg]
    rw [ramanujanThetaTerm]
    rw [← zpow_natCast, thetaForwardExponent_cast,
      ← zpow_natCast (-lambda) (thetaBackwardExponent n),
      thetaBackwardExponent_cast]
    rw [show (-(lambda ^ 2 * x ^ 9) : ℂ) =
        (-1 : ℂ) * lambda ^ 2 * x ^ 9 by ring,
      show (-lambda : ℂ) = (-1 : ℂ) * lambda by ring]
    simp only [mul_zpow]
    have hlambda2 :
        (lambda ^ 2 : ℂ) ^ thetaForwardInteger n =
          lambda ^ (2 * thetaForwardInteger n) := by
      simpa using
        (zpow_mul lambda (2 : ℤ) (thetaForwardInteger n)).symm
    have hx9 :
        (x ^ 9 : ℂ) ^ thetaForwardInteger n =
          x ^ (9 * thetaForwardInteger n) := by
      simpa using
        (zpow_mul x (9 : ℤ) (thetaForwardInteger n)).symm
    rw [hlambda2, hx9]
    rw [show
        (-1 : ℂ) ^ thetaForwardInteger n *
              lambda ^ (2 * thetaForwardInteger n) *
              x ^ (9 * thetaForwardInteger n) *
            ((-1 : ℂ) ^ thetaBackwardInteger n *
              lambda ^ thetaBackwardInteger n) =
          ((-1 : ℂ) ^ thetaForwardInteger n *
            (-1 : ℂ) ^ thetaBackwardInteger n) *
          (lambda ^ (2 * thetaForwardInteger n) *
            lambda ^ thetaBackwardInteger n) *
          x ^ (9 * thetaForwardInteger n) by ring]
    rw [← zpow_add₀ hminus, ← zpow_add₀ hlambda]
  rw [hqpow, hzpow, htheta]
  rw [show
      lambda ^ (n * (3 * n + 1) / 2) *
            x ^ (3 * (n * (3 * n + 1) / 2)) *
          ((-1 : ℂ) ^ (-(3 * n) - 1) * x ^ (3 * n + 1)) =
        (-1 : ℂ) ^ (-(3 * n) - 1) *
          lambda ^ (n * (3 * n + 1) / 2) *
          (x ^ (3 * (n * (3 * n + 1) / 2)) *
            x ^ (3 * n + 1)) by ring]
  rw [← zpow_add₀ hx]
  rw [negOneZpow_second, thetaExponent_sign,
    thetaExponent_lambda]
  have hxcombine :
      x * x ^ (9 * thetaForwardInteger n) =
        x ^ (9 * thetaForwardInteger n + 1) := by
    nth_rewrite 1 [show (x : ℂ) = x ^ (1 : ℤ) by simp]
    rw [← zpow_add₀ hx]
    congr 1
    ring
  rw [show
      -x *
            ((-1 : ℂ) ^ (n * n) *
              lambda ^ (n * (3 * n + 1) / 2) *
              x ^ (9 * thetaForwardInteger n)) =
          -((-1 : ℂ) ^ (n * n)) *
            lambda ^ (n * (3 * n + 1) / 2) *
            (x *
              x ^ (9 * thetaForwardInteger n)) by ring]
  have hxexp :
      3 * (n * (3 * n + 1) / 2) + (3 * n + 1) =
        9 * thetaForwardInteger n + 1 := by
    calc
      3 * (n * (3 * n + 1) / 2) + (3 * n + 1) =
          3 * (n * (3 * n + 1) / 2) + 3 * n + 1 := by ring
      _ = 9 * thetaForwardInteger n + 1 :=
        (thetaExponent_x_second n).symm
  rw [hxcombine]
  rw [hxexp]

/--
Under the substitution `q = lambda*x³`, `z = -x⁻¹`, each term of the
quintuple-product series splits into the two theta summands of Entry 1.2.1.
-/
theorem quintupleTheoremSeriesTerm_substitution
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0) (n : ℤ) :
    RNotes.Upstream.quintupleTheoremSeriesTerm
        (lambda * x ^ 3) (-x⁻¹) n =
      ramanujanThetaTerm (-(lambda ^ 2 * x ^ 3))
          (-(lambda * x ^ 6)) n +
        x * ramanujanThetaTerm (-lambda)
          (-(lambda ^ 2 * x ^ 9)) (-n) := by
  rw [RNotes.Upstream.quintupleTheoremSeriesTerm_formula]
  rw [mul_sub]
  rw [quintupleSeries_firstBranch lambda x hlambda hx n,
    quintupleSeries_secondBranch lambda x hlambda hx n]
  ring

/--
The termwise substitution sums to the two theta series in Entry 1.2.1.
The source norm condition supplies absolute summability, while the second
branch is reindexed by the involution `n ↦ -n`.
-/
theorem quintupleTheoremSeries_substitution
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0)
    (hsource : sourceDomain lambda x) :
    RNotes.Upstream.quintupleTheoremSeries
        (lambda * x ^ 3) (-x⁻¹) =
      lhs lambda x := by
  change ‖lambda * x ^ 3‖ < 1 at hsource
  have hcube : ‖(lambda * x ^ 3) ^ 3‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hsource (by norm_num)
  have hsummableFirst :
      Summable
        (ramanujanThetaTerm (-(lambda ^ 2 * x ^ 3))
          (-(lambda * x ^ 6))) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show
        (-(lambda ^ 2 * x ^ 3)) * (-(lambda * x ^ 6)) =
          (lambda * x ^ 3) ^ 3 by ring]
    exact hcube
  have hsummableSecond :
      Summable
        (ramanujanThetaTerm (-lambda)
          (-(lambda ^ 2 * x ^ 9))) := by
    apply thetaSummable_of_norm_mul_lt_one
    rw [show
        (-lambda) * (-(lambda ^ 2 * x ^ 9)) =
          (lambda * x ^ 3) ^ 3 by ring]
    exact hcube
  have hsummableSecondNeg :
      Summable
        (fun n : ℤ =>
          ramanujanThetaTerm (-lambda)
            (-(lambda ^ 2 * x ^ 9)) (-n)) := by
    change Summable
      (ramanujanThetaTerm (-lambda)
        (-(lambda ^ 2 * x ^ 9)) ∘ (Equiv.neg ℤ))
    exact ((Equiv.neg ℤ).summable_iff).2 hsummableSecond
  let firstTerm : ℤ → ℂ := fun n =>
    ramanujanThetaTerm (-(lambda ^ 2 * x ^ 3))
      (-(lambda * x ^ 6)) n
  let secondNegTerm : ℤ → ℂ := fun n =>
    ramanujanThetaTerm (-lambda)
      (-(lambda ^ 2 * x ^ 9)) (-n)
  let combinedTerm : ℤ → ℂ := fun n =>
    firstTerm n + x * secondNegTerm n
  have hsummableFirstTerm : Summable firstTerm := by
    simpa [firstTerm] using hsummableFirst
  have hsummableSecondNegTerm : Summable secondNegTerm := by
    simpa [secondNegTerm] using hsummableSecondNeg
  have hsplit :
      (∑' n : ℤ, combinedTerm n) =
        (∑' n : ℤ, firstTerm n) +
          ∑' n : ℤ, x * secondNegTerm n := by
    simpa [combinedTerm] using
      hsummableFirstTerm.tsum_add
        (hsummableSecondNegTerm.mul_left x)
  have hreindex :
      (∑' n : ℤ, secondNegTerm n) =
        ∑' n : ℤ,
          ramanujanThetaTerm (-lambda)
            (-(lambda ^ 2 * x ^ 9)) n := by
    change
      (∑' n : ℤ,
        ramanujanThetaTerm (-lambda)
          (-(lambda ^ 2 * x ^ 9)) (-n)) =
        ∑' n : ℤ,
          ramanujanThetaTerm (-lambda)
            (-(lambda ^ 2 * x ^ 9)) n
    exact (Equiv.neg ℤ).tsum_eq
      (ramanujanThetaTerm (-lambda)
        (-(lambda ^ 2 * x ^ 9)))
  rw [RNotes.Upstream.quintupleTheoremSeries_eq_tsum]
  have hseries :
      (∑' n : ℤ,
        RNotes.Upstream.quintupleTheoremSeriesTerm
          (lambda * x ^ 3) (-x⁻¹) n) =
        ∑' n : ℤ, combinedTerm n := by
    exact tsum_congr fun n =>
      (quintupleTheoremSeriesTerm_substitution
        lambda x hlambda hx n).trans (by rfl)
  rw [hseries, hsplit]
  rw [tsum_mul_left]
  rw [hreindex]
  rfl

/-! ## Product-side substitution -/

/--
After `q = lambda*x³` and `z = -x⁻¹`, Chan's five product factors become
the Euler factor and four q-Pochhammer factors used in the Entry 1.2.1
product algebra.
-/
private theorem quintupleTheoremProduct_substitution
    (lambda x : ℂ) (hx : x ≠ 0) (hsource : sourceDomain lambda x) :
    RNotes.Upstream.quintupleTheoremProduct
        (lambda * x ^ 3) (-x⁻¹) =
      eulerFunction (lambda * x ^ 3) *
        qPochhammerInfinity (-(lambda * x ^ 2)) (lambda * x ^ 3) *
        qPochhammerInfinity (-x) (lambda * x ^ 3) *
        qPochhammerInfinity (lambda * x) ((lambda * x ^ 3) ^ 2) *
        qPochhammerInfinity (lambda * x ^ 5)
          ((lambda * x ^ 3) ^ 2) := by
  have hzq :
      (-x⁻¹) * (lambda * x ^ 3) = -(lambda * x ^ 2) := by
    field_simp [hx]
  have hzinv : (-x⁻¹ : ℂ)⁻¹ = -x := by
    field_simp [hx]
  have hzsq :
      (-x⁻¹) ^ 2 * (lambda * x ^ 3) = lambda * x := by
    field_simp [hx]
  have hzinvsq :
      (-x⁻¹ : ℂ)⁻¹ ^ 2 * (lambda * x ^ 3) =
        lambda * x ^ 5 := by
    field_simp [hx]
  rw [RNotes.Upstream.quintupleTheoremProduct_eq_qPochhammer
    (lambda * x ^ 3) (-x⁻¹) hsource]
  simp only [eulerFunction]
  rw [hzq, hzsq, hzinvsq, hzinv]

/--
Jacobi's direct triple product expands the denominator into its three
q-Pochhammer factors on the nondegenerate locus.
-/
private theorem denominator_product_formula
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0)
    (hsource : sourceDomain lambda x) :
    denominator lambda x =
      qPochhammerInfinity x (lambda * x ^ 3) *
        qPochhammerInfinity (lambda * x ^ 2) (lambda * x ^ 3) *
        eulerFunction (lambda * x ^ 3) := by
  change ‖lambda * x ^ 3‖ < 1 at hsource
  have ha : (-x : ℂ) ≠ 0 := neg_ne_zero.mpr hx
  have hb : (-(lambda * x ^ 2) : ℂ) ≠ 0 := by
    exact neg_ne_zero.mpr (mul_ne_zero hlambda (pow_ne_zero 2 hx))
  have hab :
      (-x) * (-(lambda * x ^ 2)) = lambda * x ^ 3 := by
    ring
  rw [denominator,
    ramanujanTheta_eq_thetaProduct (-x) (-(lambda * x ^ 2))
      ha hb (by rw [hab]; exact hsource),
    ramanujanThetaProduct, hab]
  simp [eulerFunction]

/--
The numerator theta factor has the analogous three-factor Jacobi product;
the printed extra Euler function supplies its second Euler factor.
-/
private theorem numerator_product_formula
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0)
    (hsource : sourceDomain lambda x) :
    numerator lambda x =
      qPochhammerInfinity (x ^ 2) (lambda * x ^ 3) *
        qPochhammerInfinity (lambda * x) (lambda * x ^ 3) *
        eulerFunction (lambda * x ^ 3) *
        eulerFunction (lambda * x ^ 3) := by
  change ‖lambda * x ^ 3‖ < 1 at hsource
  have ha : (-(x ^ 2) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (pow_ne_zero 2 hx)
  have hb : (-(lambda * x) : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (mul_ne_zero hlambda hx)
  have hab :
      (-(x ^ 2)) * (-(lambda * x)) = lambda * x ^ 3 := by
    ring
  rw [numerator,
    ramanujanTheta_eq_thetaProduct (-(x ^ 2)) (-(lambda * x))
      ha hb (by rw [hab]; exact hsource),
    ramanujanThetaProduct, hab]
  simp [eulerFunction]

/--
The specialized quintuple product times the source denominator equals the
source numerator.  Pairing opposite q-Pochhammer parameters changes the base
to `q²`; even/odd splitting then reconstructs the two numerator factors.
-/
theorem quintupleTheoremProduct_mul_denominator
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0)
    (hsource : sourceDomain lambda x) :
    RNotes.Upstream.quintupleTheoremProduct
          (lambda * x ^ 3) (-x⁻¹) *
        denominator lambda x =
      numerator lambda x := by
  have hproduct :=
    quintupleTheoremProduct_substitution lambda x hx hsource
  have hdenominator :=
    denominator_product_formula lambda x hlambda hx hsource
  have hnumerator :=
    numerator_product_formula lambda x hlambda hx hsource
  have hnegX :
      qPochhammerInfinity (-x) (lambda * x ^ 3) *
          qPochhammerInfinity x (lambda * x ^ 3) =
        qPochhammerInfinity (x ^ 2) ((lambda * x ^ 3) ^ 2) := by
    rw [mul_comm]
    exact qPochhammerInfinity_mul_neg x (lambda * x ^ 3) hsource
  have hnegLambdaX2 :
      qPochhammerInfinity (-(lambda * x ^ 2)) (lambda * x ^ 3) *
          qPochhammerInfinity (lambda * x ^ 2) (lambda * x ^ 3) =
        qPochhammerInfinity ((lambda * x ^ 2) ^ 2)
          ((lambda * x ^ 3) ^ 2) := by
    rw [mul_comm]
    exact qPochhammerInfinity_mul_neg
      (lambda * x ^ 2) (lambda * x ^ 3) hsource
  have hsplitX2 :
      qPochhammerInfinity (x ^ 2) (lambda * x ^ 3) =
        qPochhammerInfinity (x ^ 2) ((lambda * x ^ 3) ^ 2) *
          qPochhammerInfinity (lambda * x ^ 5)
            ((lambda * x ^ 3) ^ 2) := by
    have hparameter :
        x ^ 2 * (lambda * x ^ 3) = lambda * x ^ 5 := by
      ring
    have h := qPochhammerInfinity_even_odd
      (x ^ 2) (lambda * x ^ 3) hsource
    rw [hparameter] at h
    exact h
  have hsplitLambdaX :
      qPochhammerInfinity (lambda * x) (lambda * x ^ 3) =
        qPochhammerInfinity (lambda * x) ((lambda * x ^ 3) ^ 2) *
          qPochhammerInfinity ((lambda * x ^ 2) ^ 2)
            ((lambda * x ^ 3) ^ 2) := by
    have hparameter :
        (lambda * x) * (lambda * x ^ 3) =
          (lambda * x ^ 2) ^ 2 := by
      ring
    have h := qPochhammerInfinity_even_odd
      (lambda * x) (lambda * x ^ 3) hsource
    rw [hparameter] at h
    exact h
  rw [hproduct, hdenominator, hnumerator]
  calc
    (eulerFunction (lambda * x ^ 3) *
            qPochhammerInfinity (-(lambda * x ^ 2))
              (lambda * x ^ 3) *
            qPochhammerInfinity (-x) (lambda * x ^ 3) *
            qPochhammerInfinity (lambda * x)
              ((lambda * x ^ 3) ^ 2) *
            qPochhammerInfinity (lambda * x ^ 5)
              ((lambda * x ^ 3) ^ 2)) *
          (qPochhammerInfinity x (lambda * x ^ 3) *
            qPochhammerInfinity (lambda * x ^ 2)
              (lambda * x ^ 3) *
            eulerFunction (lambda * x ^ 3)) =
        eulerFunction (lambda * x ^ 3) *
          eulerFunction (lambda * x ^ 3) *
          (qPochhammerInfinity (-(lambda * x ^ 2))
              (lambda * x ^ 3) *
            qPochhammerInfinity (lambda * x ^ 2)
              (lambda * x ^ 3)) *
          (qPochhammerInfinity (-x) (lambda * x ^ 3) *
            qPochhammerInfinity x (lambda * x ^ 3)) *
          qPochhammerInfinity (lambda * x)
            ((lambda * x ^ 3) ^ 2) *
          qPochhammerInfinity (lambda * x ^ 5)
            ((lambda * x ^ 3) ^ 2) := by ring
    _ = eulerFunction (lambda * x ^ 3) *
          eulerFunction (lambda * x ^ 3) *
          qPochhammerInfinity ((lambda * x ^ 2) ^ 2)
            ((lambda * x ^ 3) ^ 2) *
          qPochhammerInfinity (x ^ 2)
            ((lambda * x ^ 3) ^ 2) *
          qPochhammerInfinity (lambda * x)
            ((lambda * x ^ 3) ^ 2) *
          qPochhammerInfinity (lambda * x ^ 5)
            ((lambda * x ^ 3) ^ 2) := by
      rw [hnegLambdaX2, hnegX]
    _ = qPochhammerInfinity (x ^ 2) (lambda * x ^ 3) *
          qPochhammerInfinity (lambda * x) (lambda * x ^ 3) *
          eulerFunction (lambda * x ^ 3) *
          eulerFunction (lambda * x ^ 3) := by
      rw [hsplitX2, hsplitLambdaX]
      ring

/-! ## Nondegenerate denominator-cleared identity -/

/--
On the locus `lambda ≠ 0`, `x ≠ 0`, Chan's identity connects the proved
series substitution to the product algebra, yielding the denominator-cleared
source identity.
-/
theorem crossMultiplied_of_ne_zero
    (lambda x : ℂ) (hlambda : lambda ≠ 0) (hx : x ≠ 0)
    (hsource : sourceDomain lambda x) :
    crossMultipliedStatement lambda x := by
  have hq : lambda * x ^ 3 ≠ 0 :=
    mul_ne_zero hlambda (pow_ne_zero 3 hx)
  have hz : (-x⁻¹ : ℂ) ≠ 0 :=
    neg_ne_zero.mpr (inv_ne_zero hx)
  have hquintuple :=
    RNotes.Upstream.quintupleTheorem_identity
      (lambda * x ^ 3) (-x⁻¹) hsource hq hz
  have hseries :=
    quintupleTheoremSeries_substitution
      lambda x hlambda hx hsource
  rw [crossMultipliedStatement]
  calc
    lhs lambda x * denominator lambda x =
        RNotes.Upstream.quintupleTheoremSeries
            (lambda * x ^ 3) (-x⁻¹) *
          denominator lambda x :=
      congrArg (fun y : ℂ => y * denominator lambda x) hseries.symm
    _ = RNotes.Upstream.quintupleTheoremProduct
            (lambda * x ^ 3) (-x⁻¹) *
          denominator lambda x :=
      congrArg (fun y : ℂ => y * denominator lambda x) hquintuple.symm
    _ = numerator lambda x :=
      quintupleTheoremProduct_mul_denominator
        lambda x hlambda hx hsource

/-! ## Degenerate branches and source-level capstones -/

/--
When `lambda = 0`, every theta factor has zero second parameter.  The
specialization `f(a,0)=1+a` reduces the cleared identity to
`(1+x)(1-x)=1-x²`.
-/
theorem crossMultiplied_lambda_zero (x : ℂ) :
    crossMultipliedStatement 0 x := by
  simp [crossMultipliedStatement, lhs, denominator, numerator,
    ramanujanTheta_right_zero]
  ring

/--
When `x = 0`, all factors except the constant theta term vanish, and both
sides of the cleared identity equal one.
-/
theorem crossMultiplied_x_zero (lambda : ℂ) :
    crossMultipliedStatement lambda 0 := by
  simp [crossMultipliedStatement, lhs, denominator, numerator,
    ramanujanTheta_right_zero]

/--
The denominator-cleared form of Part I, Entry 1.2.1 holds throughout the
printed domain.  The proof separates the two degenerate parameter branches
before invoking the nondegenerate quintuple-product argument.
-/
theorem crossMultiplied
    (lambda x : ℂ) (hsource : sourceDomain lambda x) :
    crossMultipliedStatement lambda x := by
  by_cases hlambda : lambda = 0
  · subst lambda
    exact crossMultiplied_lambda_zero x
  by_cases hx : x = 0
  · subst x
    exact crossMultiplied_x_zero lambda
  exact crossMultiplied_of_ne_zero lambda x hlambda hx hsource

/--
On the explicit regular locus, the cleared identity permits cancellation of
the denominator and yields the literal quotient printed in Entry 1.2.1.
-/
theorem regularLocus
    (lambda x : ℂ) (hsource : sourceDomain lambda x)
    (hdenominator : denominator lambda x ≠ 0) :
    regularLocusStatement lambda x := by
  refine ⟨hdenominator, ?_⟩
  apply (eq_div_iff hdenominator).2
  exact crossMultiplied lambda x hsource

end RNotes.PartI.Chapter01.Entry_1_2_1


