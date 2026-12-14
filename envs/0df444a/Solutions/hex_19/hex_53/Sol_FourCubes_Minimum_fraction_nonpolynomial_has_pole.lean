-- Prove2me | solution 1 for FourCubes.Minimum.fraction_nonpolynomial_has_pole
-- status  : ACCEPTED   (prove)
-- author  : @mandolin
-- created : 2026-12-13T20:44:44.661777+00:00
-- url     : https://prove2.me/submissions/6fe28765-a655-4b52-8950-84d94eca6418

import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Data.Int.ModEq
import Mathlib.RingTheory.Localization.FractionRing
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.RingTheory.Polynomial.UniqueFactorization

set_option autoImplicit false


section

/-! The integral-preimage obstruction in Section 4, once the residue
witnesses at the poles have been constructed. -/
namespace FourCubes.Minimum











/-- A nonpolynomial element of a fraction field has a denominator
with a prime factor that does not divide its numerator. -/
theorem _root_.solution {A F : Type*} [CommRing A] [IsDomain A]
    [UniqueFactorizationMonoid A] [Field F] [Algebra A F] [IsFractionRing A F]
    (x : F) (hx : x ∉ Set.range (algebraMap A F)) :
    ∃ a b p : A, Prime p ∧ p ∣ b ∧ ¬ p ∣ a ∧ b ≠ 0 ∧
      algebraMap A F a / algebraMap A F b = x := by
  let f := algebraMap A F
  have hinj := IsFractionRing.injective A F
  letI : GCDMonoid A := UniqueFactorizationMonoid.toGCDMonoid A
  obtain ⟨a₀,b₀,hb₀,hx₀⟩ := IsFractionRing.div_surjective A x
  have hb₀' : b₀ ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hb₀
  let d := gcd a₀ b₀
  obtain ⟨a,ha⟩ : d ∣ a₀ := gcd_dvd_left a₀ b₀
  obtain ⟨b,hb⟩ : d ∣ b₀ := gcd_dvd_right a₀ b₀
  have hd : d ≠ 0 := left_ne_zero_of_mul (hb ▸ hb₀')
  have hb' : b ≠ 0 := right_ne_zero_of_mul (hb ▸ hb₀')
  have hdf : f d ≠ 0 := (map_ne_zero_iff f hinj).mpr hd
  have hbf : f b ≠ 0 := (map_ne_zero_iff f hinj).mpr hb'
  change f a₀ / f b₀ = x at hx₀
  have hred : f a / f b = x := by
    rwa [ha, hb, map_mul, map_mul, mul_div_mul_left _ _ hdf] at hx₀
  have hunit : ¬ IsUnit b := by
    intro hu
    obtain ⟨c,hc⟩ : b ∣ 1 := hu.dvd
    have hbc : f b * f c = 1 := by rw [← map_mul, ← hc, map_one]
    apply hx
    refine ⟨a*c, ?_⟩
    rw [← hred, eq_div_iff hbf, map_mul, mul_assoc, mul_comm (f c), hbc, mul_one]
  obtain ⟨p, hp, hpb⟩ := WfDvdMonoid.exists_irreducible_factor hunit hb'
  refine ⟨a,b,p,hp.prime,hpb,fun hpa => ?_,hb',hred⟩
  have hdp : d*p ∣ d := dvd_gcd (ha ▸ mul_dvd_mul_left d hpa) (hb ▸ mul_dvd_mul_left d hpb)
  have hp1 : p ∣ 1 := (mul_dvd_mul_iff_left hd).mp (by simpa only [mul_one] using hdp)
  exact hp.not_isUnit (isUnit_iff_dvd_one.mpr hp1)



end FourCubes.Minimum

end
