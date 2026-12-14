-- Prove2me | solution 1 for FourCubes.Minimum.pair_sum_gcd_product
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T22:35:51.232747+00:00
-- url     : https://prove2.me/submissions/062cbac6-2779-46dd-a34f-6d078a9e3669

import Mathlib.Algebra.Divisibility.Units
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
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
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity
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
import Definitions.hex_39.hex_41.Def_FourCubesMinimum_FourCubes_MinimumPairSumContent

set_option autoImplicit false


section

/-! Arithmetic steps from the minimum-parameter proof, Section 5.2. -/
namespace FourCubes.Minimum

private theorem pair_sum_product_identity {R : Type*} [CommRing R] (x a b c : R)
    (h : x^3 + a^3 + b^3 + c^3 = 0) :
    3 * (a+b) * (a+c) * (b+c) =
      (x+a+b+c) * ((x+a+b+c)^2 - 3*(x+a+b+c)*x + 3*x^2) := by
  linear_combination -h






























































































end FourCubes.Minimum

end

section

namespace FourCubes.Minimum

variable {R : Type*} [CommRing R] [GCDMonoid R]

private theorem emultiplicity_gcd_min (p a b : R) :
    emultiplicity p (gcd a b) = min (emultiplicity p a) (emultiplicity p b) := by
  apply le_antisymm
  · exact le_min (emultiplicity_le_emultiplicity_of_dvd_right (gcd_dvd_left a b))
      (emultiplicity_le_emultiplicity_of_dvd_right (gcd_dvd_right a b))
  · by_cases hab : emultiplicity p a ≤ emultiplicity p b
    · rw [min_eq_left hab]
      exact emultiplicity_le_emultiplicity_iff.mpr fun n h =>
        dvd_gcd h (emultiplicity_le_emultiplicity_iff.mp hab n h)
    · have hba := le_of_not_ge hab
      rw [min_eq_right hba]
      exact emultiplicity_le_emultiplicity_iff.mpr fun n h =>
        dvd_gcd (emultiplicity_le_emultiplicity_iff.mp hba n h) h

private theorem complementary_gcd_emultiplicity (p a b s : R) (h : a+b = s) :
    emultiplicity p (gcd a s) = emultiplicity p (gcd b s) := by
  apply emultiplicity_eq_emultiplicity_iff.mpr
  intro n
  simp only [dvd_gcd_iff]
  constructor
  · rintro ⟨ha,hs⟩
    exact ⟨(show s-a = b by rw [← h]; ring) ▸ dvd_sub hs ha, hs⟩
  · rintro ⟨hb,hs⟩
    exact ⟨(show s-b = a by rw [← h]; ring) ▸ dvd_sub hs hb, hs⟩

variable [IsDomain R]

private theorem complementary_pair_gcd_sum (hthree : IsUnit (3 : R)) (p : R) (hp : Prime p)
    (x a b c s : R) (hs : s = x+a+b+c) (hcube : x^3+a^3+b^3+c^3 = 0)
    (hps : p ∣ s) (hx : ¬ p ∣ x) :
    emultiplicity p (gcd (a+b) s) + emultiplicity p (gcd (a+c) s) +
      emultiplicity p (gcd (b+c) s) = emultiplicity p s := by
  have hproduct : 3*(a+b)*(a+c)*(b+c) = s*(s^2-3*s*x+3*x^2) := by
    rw [hs]
    exact pair_sum_product_identity x a b c hcube
  have h3 : ¬ p ∣ (3 : R) := fun h => hp.not_unit (isUnit_of_dvd_unit h hthree)
  have hnorm : ¬ p ∣ s^2-3*s*x+3*x^2 := by
    intro h
    have hd : p ∣ 3*x^2 := by
      have he : 3*x^2 = (s^2-3*s*x+3*x^2)-(s^2-3*s*x) := by ring
      rw [he]
      exact dvd_sub h (dvd_sub (dvd_pow hps (by decide))
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hps 3) x))
    exact hx (hp.dvd_of_dvd_pow ((hp.dvd_mul.mp hd).resolve_left h3))
  have hsum := congrArg (emultiplicity p) hproduct
  simp only [emultiplicity_mul hp, emultiplicity_eq_zero.mpr h3, emultiplicity_eq_zero.mpr hnorm,
    zero_add, add_zero] at hsum
  have hle₁ : emultiplicity p (a+b) ≤ emultiplicity p s := by rw [← hsum]; exact le_self_add.trans le_self_add
  have hle₂ : emultiplicity p (a+c) ≤ emultiplicity p s := by rw [← hsum]; exact le_add_self.trans le_self_add
  have hle₃ : emultiplicity p (b+c) ≤ emultiplicity p s := by rw [← hsum]; exact le_add_self
  simpa only [emultiplicity_gcd_min, min_eq_left hle₁, min_eq_left hle₂, min_eq_left hle₃] using hsum

/-- The product of the three pair-sum gcds is associated to the total sum
for a four-cube quadruple with no common prime divisor. -/
theorem _root_.solution [UniqueFactorizationMonoid R] (hthree : IsUnit (3 : R))
    (x a b c : R) (hcube : x^3+a^3+b^3+c^3 = 0)
    (hprim : ∀ p : R, Prime p → p ∣ x → p ∣ a → p ∣ b → ¬ p ∣ c)
    (hs : x+a+b+c ≠ 0) :
    Associated (gcd (x+a) (x+a+b+c) * gcd (x+b) (x+a+b+c) * gcd (x+c) (x+a+b+c))
      (x+a+b+c) := by
  let s := x+a+b+c
  let g := gcd (x+a) s * gcd (x+b) s * gcd (x+c) s
  change Associated g s
  have hg0 (u : R) : gcd u s ≠ 0 := by
    intro hz
    have h := gcd_dvd_right u s
    rw [hz, zero_dvd_iff] at h
    exact hs h
  have hg : g ≠ 0 := mul_ne_zero (mul_ne_zero (hg0 _) (hg0 _)) (hg0 _)
  have he (p : R) (hp : Prime p) : emultiplicity p g = emultiplicity p s := by
    simp only [g, emultiplicity_mul hp]
    by_cases hps : p ∣ s
    · have ha := complementary_gcd_emultiplicity p (x+a) (b+c) s (by dsimp [s]; ring)
      have hb := complementary_gcd_emultiplicity p (x+b) (a+c) s (by dsimp [s]; ring)
      have hc := complementary_gcd_emultiplicity p (x+c) (a+b) s (by dsimp [s]; ring)
      by_cases hx : p ∣ x
      · by_cases hpa : p ∣ a
        · by_cases hpb : p ∣ b
          · rw [hc]
            exact complementary_pair_gcd_sum hthree p hp c x a b s (by dsimp [s]; ring)
              (by linear_combination hcube) hps (hprim p hp hx hpa hpb)
          · rw [hb]
            simpa only [add_right_comm, add_comm (emultiplicity p (gcd (a+c) s))] using
              complementary_pair_gcd_sum hthree p hp b x a c s (by dsimp [s]; ring)
                (by linear_combination hcube) hps hpb
        · rw [ha]
          simpa only [add_comm, add_left_comm, add_assoc] using
            complementary_pair_gcd_sum hthree p hp a x b c s (by dsimp [s]; ring)
              (by linear_combination hcube) hps hpa
      · rw [ha, hb, hc]
        simpa only [add_comm, add_left_comm, add_assoc] using
          complementary_pair_gcd_sum hthree p hp x a b c s rfl hcube hps hx
    · simp [emultiplicity_gcd_min, emultiplicity_eq_zero.mpr hps]
  exact associated_of_dvd_dvd
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hg).mpr fun p hp => (he p hp).le)
    ((UniqueFactorizationMonoid.dvd_iff_emultiplicity_le hs).mpr fun p hp => (he p hp).ge)









end FourCubes.Minimum

end
