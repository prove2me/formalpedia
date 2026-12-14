-- Prove2me | solution 1 for FourCubes.Minimum.eisenstein_ramified_pair
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:31:48.922423+00:00
-- url     : https://prove2.me/submissions/8dbbfc4e-409b-4c93-9e62-ce01f1ab7e99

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


















/-- If the other two factors each contain exactly one factor λ, their
product cannot be divisible by λ³. -/
private theorem ramified_pair_product_not_dvd_cube {R : Type*} [CommRing R] [IsDomain R]
    {lam a b : R} (hlam : Prime lam) (ha : ¬ lam ∣ a) (hb : ¬ lam ∣ b) :
    ¬ lam^3 ∣ (lam*a)*(lam*b) := by
  rintro ⟨q, hq⟩
  have he : a*b = lam*q := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hlam.ne_zero)
    calc
      lam^2 * (a*b) = (lam*a)*(lam*b) := by ring
      _ = lam^3*q := hq
      _ = lam^2 * (lam*q) := by ring
  exact (hlam.dvd_mul.mp ⟨q, he⟩).elim ha hb


/-- Changing from the selected factor to the two complementary factors
adds lam times a residue unit. A selected value divisible by lam³
therefore leaves exactly one lam in each complementary factor. -/
private theorem ramified_pair_excludes_common_cube {R : Type*} [CommRing R] [IsDomain R]
    {lam selected u v : R} (hprime : Prime lam) (hu : ¬ lam ∣ u) (hv : ¬ lam ∣ v)
    (hselected : lam^3 ∣ selected) :
    ¬ lam^3 ∣ (selected + lam*u)*(selected + lam*v) := by
  obtain ⟨q, rfl⟩ := hselected
  have hdiv : lam ∣ lam^2*q := ⟨lam*q, by ring⟩
  have primeFree (a : R) (ha : ¬ lam ∣ a) : ¬ lam ∣ lam^2*q+a := by
    intro h
    exact ha (by simpa only [add_sub_cancel_left] using dvd_sub h hdiv)
  have eu : lam^3*q + lam*u = lam*(lam^2*q+u) := by ring
  have ev : lam^3*q + lam*v = lam*(lam^2*q+v) := by ring
  rw [eu, ev]
  exact ramified_pair_product_not_dvd_cube hprime (primeFree u hu) (primeFree v hv)


























/-- The complementary pair product has less than three factors of 1-ω
if its selected sum is divisible by that cube and y is a residue unit. -/
theorem _root_.solution {R : Type*} [CommRing R] [IsDomain R]
    {ω x y : R} (hω : ω^2 + ω + 1 = 0) (hlam : Prime (1-ω))
    (hy : ¬ (1-ω) ∣ y) (hselected : (1-ω)^3 ∣ x+y) :
    ¬ (1-ω)^3 ∣ (x+ω*y)*(x+ω^2*y) := by
  have hc : ω^3 = 1 := by linear_combination (ω-1)*hω
  have hpow : ¬ (1-ω) ∣ ω^2 := by
    intro h
    apply hlam.not_dvd_one
    have hcube : (1-ω) ∣ ω^3 := by
      rw [pow_succ]
      exact dvd_mul_of_dvd_left h _
    exact hc ▸ hcube
  have hu : ¬ (1-ω) ∣ -y := by simpa only [dvd_neg] using hy
  have hv : ¬ (1-ω) ∣ ω^2*y := fun h => (hlam.dvd_mul.mp h).elim hpow hy
  have huEq : x+ω*y = (x+y) + (1-ω)*(-y) := by ring
  have hvEq : x+ω^2*y = (x+y) + (1-ω)*(ω^2*y) := by linear_combination y*hc
  rw [huEq, hvEq]
  exact ramified_pair_excludes_common_cube hlam hu hv hselected















































end FourCubes.Minimum

end
