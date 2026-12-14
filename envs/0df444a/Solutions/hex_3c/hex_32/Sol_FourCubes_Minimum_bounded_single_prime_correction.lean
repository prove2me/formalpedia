-- Prove2me | solution 1 for FourCubes.Minimum.bounded_single_prime_correction
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:31:33.658839+00:00
-- url     : https://prove2.me/submissions/dad16fe7-8a2a-466e-8c8f-0f1aa6d9ef86

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.EuclideanDomain
import Mathlib.RingTheory.Ideal.Maximal
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.UniqueFactorizationDomain.GCDMonoid
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor
import Definitions.hex_af.hex_8a.Def_FourCubesMinimum_FourCubes_Ordered
import Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
import Definitions.hex_03.hex_4f.Def_FourCubesMinimum_FourCubes_MinimumArithmetic

set_option autoImplicit false


section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum


































/-- If every prime divisor is associated to lam and lam^(n+1) does not
divide the correction, its only possibilities are unit multiples of
lam^k for k ≤ n. -/
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] {lam : R} (n : ℕ)
    {d : R} (hbound : ¬ lam^(n+1) ∣ d)
    (hsupport : ∀ q : R, Prime q → q ∣ d → Associated q lam) :
    ∃ k ≤ n, ∃ u : Rˣ, d = lam^k * (u : R) := by
  induction n generalizing d with
  | zero =>
    have hdne : d ≠ 0 := by
      rintro rfl
      exact hbound (dvd_zero _)
    by_cases hu : IsUnit d
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨0, le_rfl, u, by simp⟩
    · obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hdne
      have hd := (hsupport q (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq) hqd).dvd'.trans hqd
      exact False.elim (hbound (by simpa using hd))
  | succ n ih =>
    have hdne : d ≠ 0 := by
      rintro rfl
      exact hbound (dvd_zero _)
    by_cases hu : IsUnit d
    · obtain ⟨u, rfl⟩ := hu
      exact ⟨0, Nat.zero_le _, u, by simp⟩
    · obtain ⟨q, hq, hqd⟩ := WfDvdMonoid.exists_irreducible_factor hu hdne
      obtain ⟨r, rfl⟩ := (hsupport q (UniqueFactorizationMonoid.irreducible_iff_prime.mp hq) hqd).dvd'.trans hqd
      have hrbound : ¬ lam^(n+1) ∣ r := by
        rintro ⟨v, rfl⟩
        apply hbound
        refine ⟨v, ?_⟩
        rw [← mul_assoc, ← pow_succ' lam (n+1)]
      obtain ⟨k, hk, u, rfl⟩ := ih hrbound fun q hq hqr =>
        hsupport q hq (hqr.trans (dvd_mul_left r lam))
      exact ⟨k+1, Nat.succ_le_succ hk, u, by rw [pow_succ', mul_assoc]⟩





























































end FourCubes.Minimum

end
