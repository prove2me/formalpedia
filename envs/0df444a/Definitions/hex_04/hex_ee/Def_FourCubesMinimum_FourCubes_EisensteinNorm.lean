-- Prove2me | Definitions.hex_04.hex_ee.Def_FourCubesMinimum_FourCubes_EisensteinNorm
-- name    : FourCubesMinimum_FourCubes_EisensteinNorm
-- status  : Definition
-- author  : @mandolin
-- created : 2026-12-13T21:46:47.226524+00:00
-- url     : https://prove2.me/theorems/04eed335-2eee-5366-8579-7e3709436904
-- title:
--   Eisenstein integer norm, Euclidean quotient and congruence kernel
-- statement:
--   For an Eisenstein integer represented by a coefficient pair (a,b), define its norm a²−ab+b², a nearest-quotient helper, and the coefficient-pair correspondence with the quadratic algebra Z[ω], ω²+ω+1=0. The integral quadratic-algebra norm and Euclidean quotient support the ideal argument. The congruence kernel is d dividing a+zb, and the determinant of pairs (a,b),(c,e) is ae−bc. Includes supporting structural identities and instances.
-- source:
--   https://github.com/mandolin/mandolin-maths-four-cubes-minimum-lean/blob/25a146921be2073eea105332d30aa22cc43df7ac/FourCubes/EisensteinNorm.lean

import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Definitions.hex_bd.hex_85.Def_FourCubesMinimum_FourCubes_Forward
import Definitions.hex_95.hex_8a.Def_FourCubesMinimum_FourCubes_CommonFactor

set_option autoImplicit false


/-!
# The Eisenstein norm and congruence direction

The kernel of evaluation at a root of X² + X + 1 modulo d has an element
of least positive norm. Euclidean division shows that this element
generates the kernel. The determinant of two particular multiples gives
the exact norm d without a separate finite-index computation.
-/

namespace FourCubes
namespace Eisenstein

def intNorm (x : Eisenstein ℤ) : ℤ := x.re ^ 2 - x.re*x.im + x.im ^ 2

theorem intNorm_mul (x y : Eisenstein ℤ) : intNorm (x*y) = intNorm x * intNorm y := by
  simp only [intNorm, mul_re, mul_im]
  ring

theorem intNorm_conj (x : Eisenstein ℤ) : intNorm (conj x) = intNorm x := by
  unfold intNorm conj
  ring

theorem intNorm_nonneg (x : Eisenstein ℤ) : 0 ≤ intNorm x := by
  unfold intNorm
  nlinarith [sq_nonneg (2*x.re-x.im), sq_nonneg x.im]




 theorem intNorm_zero {x : Eisenstein ℤ} (h : intNorm x = 0) :
    x = scalar 0 := by
  have h₁ : x.im ^ 2 = 0 := by
    unfold intNorm at h
    nlinarith [sq_nonneg (2*x.re-x.im), sq_nonneg x.im]
  have hi : x.im = 0 := (mul_eq_zero.mp (by simpa [pow_two] using h₁)).elim id id
  have h₂ : x.re ^ 2 = 0 := by simpa [intNorm, hi] using h
  exact Eisenstein.ext ((mul_eq_zero.mp (by simpa [pow_two] using h₂)).elim id id) hi

 def nearest (u n : ℤ) : ℤ := (2*u+n) / (2*n)

 theorem nearest_bounds (u : ℤ) {n : ℤ} (hn : 0 < n) :
    -n ≤ 2*(u-n * nearest u n) ∧ 2*(u-n * nearest u n) ≤ n := by
  have hn2 : 0 < 2*n := by omega
  have heq : (2*u+n) % (2*n) = 2*(u-n * nearest u n)+n := by
    unfold nearest
    linear_combination Int.emod_add_mul_ediv (2*u+n) (2*n)
  have hlo := Int.emod_nonneg (2*u+n) (ne_of_gt hn2)
  have hhi := Int.emod_lt_of_pos (2*u+n) hn2
  rw [heq] at hlo hhi
  omega

 theorem interval_square_bound {n a : ℤ} (ha : -n ≤ a ∧ a ≤ n) :
    a ^ 2 ≤ n ^ 2 := by
  have lo : 0 ≤ n+a := by omega
  have hi : 0 ≤ n-a := by omega
  nlinarith [mul_nonneg hi lo]

/-- Euclidean division in the integral basis. Both rational coefficients of the
quotient are rounded to nearest integers using the same positive denominator. -/
 theorem exists_small_remainder (x g : Eisenstein ℤ) (hg : 0 < intNorm g) :
    ∃ u : Eisenstein ℤ, intNorm (x-g*u) < intNorm g := by
  let n := intNorm g
  let v := x * conj g
  let u : Eisenstein ℤ := ⟨nearest v.re n, nearest v.im n⟩
  let r : Eisenstein ℤ := ⟨v.re-n*u.re, v.im-n*u.im⟩
  have hnorm : intNorm (x-g*u)*n = intNorm r := by
    calc
      _ = intNorm ((x-g*u)*conj g) := by
        rw [intNorm_mul, intNorm_conj]
      _ = _ := by
        congr 1
        ext <;> simp only [r, v, n, intNorm, mul_re, mul_im, sub_re, sub_im, conj] <;> ring
  have ha : -(n) ≤ 2*r.re ∧ 2*r.re ≤ n := nearest_bounds v.re hg
  have hb : -(n) ≤ 2*r.im ∧ 2*r.im ≤ n := nearest_bounds v.im hg
  have hsa := interval_square_bound ha
  have hsb := interval_square_bound hb
  have hbnd : 4 * intNorm r ≤ 3*n^2 := by
    unfold intNorm
    nlinarith [sq_nonneg (2*r.re + 2*r.im)]
  refine ⟨u, ?_⟩
  by_contra! hc
  have hmul := mul_le_mul_of_nonneg_right hc (le_of_lt hg)
  change n * n ≤ intNorm (x-g*u) * n at hmul
  rw [hnorm] at hmul
  nlinarith [sq_pos_of_pos (show 0 < n from hg)]


/-- Mathlib's ring model of the same integral Eisenstein coefficients. -/
abbrev IntegerRing := QuadraticAlgebra ℤ (-1) (-1)

def integerRingCoeffs : IntegerRing ≃ Eisenstein ℤ where
  toFun x := ⟨x.re, x.im⟩
  invFun x := ⟨x.re, x.im⟩
  left_inv := by intro ⟨_, _⟩; rfl
  right_inv := by intro ⟨_, _⟩; rfl

 theorem integerRingCoeffs_mul (x y : IntegerRing) :
    integerRingCoeffs (x*y) = integerRingCoeffs x * integerRingCoeffs y := by
  ext <;> simp [integerRingCoeffs, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul] <;> ring

 theorem integerRingCoeffs_sub (x y : IntegerRing) :
    integerRingCoeffs (x-y) = integerRingCoeffs x - integerRingCoeffs y := rfl

def integerRingNorm (x : IntegerRing) : ℤ := intNorm (integerRingCoeffs x)

theorem integerRingNorm_mul (x y : IntegerRing) :
    integerRingNorm (x*y) = integerRingNorm x * integerRingNorm y := by
  simp only [integerRingNorm, integerRingCoeffs_mul, intNorm_mul]

theorem integerRingNorm_nonneg (x : IntegerRing) : 0 ≤ integerRingNorm x :=
  intNorm_nonneg _

theorem integerRingNorm_pos {x : IntegerRing} (hx : x ≠ 0) : 0 < integerRingNorm x := by
  have hn : integerRingNorm x ≠ 0 := by
    intro h
    apply hx
    exact integerRingCoeffs.injective (intNorm_zero h)
  exact lt_of_le_of_ne (integerRingNorm_nonneg x) (Ne.symm hn)

/-- Reuse the already verified nearest-coordinate division in the ring
model that supports ideals, primality, and polynomial gcds. -/
theorem integerRing_small_remainder (x : IntegerRing) {g : IntegerRing} (hg : g ≠ 0) :
    ∃ u : IntegerRing, integerRingNorm (x-g*u) < integerRingNorm g := by
  obtain ⟨u, hu⟩ := exists_small_remainder (integerRingCoeffs x) (integerRingCoeffs g) (integerRingNorm_pos hg)
  refine ⟨integerRingCoeffs.symm u, ?_⟩
  simpa only [integerRingNorm, integerRingCoeffs_sub, integerRingCoeffs_mul,
    Equiv.apply_symm_apply] using hu

noncomputable def integerRingQuotient (x g : IntegerRing) : IntegerRing :=
  if h : g = 0 then 0 else Classical.choose (integerRing_small_remainder x h)

/-- The concrete integer ring is Euclidean, by the norm division above. -/
noncomputable instance integerRingEuclidean : EuclideanDomain IntegerRing where
  quotient := integerRingQuotient
  quotient_zero x := by simp [integerRingQuotient]
  remainder x g := x - g * integerRingQuotient x g
  quotient_mul_add_remainder_eq x g := by ring
  r := fun x y => (integerRingNorm x).toNat < (integerRingNorm y).toNat
  r_wellFounded := (measure fun x => (integerRingNorm x).toNat).wf
  remainder_lt x g hg := by
    dsimp only [integerRingQuotient]
    rw [dif_neg hg]
    have h := Classical.choose_spec (integerRing_small_remainder x hg)
    have hr := integerRingNorm_nonneg (x - g * Classical.choose (integerRing_small_remainder x hg))
    have hg' := integerRingNorm_nonneg g
    omega
  mul_left_not_lt a b hb := by
    have ha := integerRingNorm_nonneg a
    have hb' := integerRingNorm_pos hb
    have hm : integerRingNorm a ≤ integerRingNorm (a*b) := by
      rw [integerRingNorm_mul]
      nlinarith
    have hn := integerRingNorm_nonneg (a*b)
    omega









 def inKernel (d z : ℤ) (x : Eisenstein ℤ) : Prop :=
  d ∣ x.re + z*x.im









 def det (x y : Eisenstein ℤ) : ℤ := x.re*y.im-x.im*y.re









end Eisenstein
end FourCubes


