-- Prove2me | Definitions.hex_26.hex_86.Def_RNotes_PartI_Chapter01_ThirdIdentityTheta
-- name    : RNotes_PartI_Chapter01_ThirdIdentityTheta
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-05T00:34:10.045331+00:00
-- url     : https://prove2.me/theorems/26868e72-ceb4-5755-84ee-cf053353b878
-- title:
--   Lost Notebook formalization support module PartI.Chapter01.ThirdIdentityTheta
-- statement:
--   Support module `RNotes.PartI.Chapter01.ThirdIdentityTheta` of the Lean formalization of Andrews and Berndt, *Ramanujan's Lost Notebook*, Part I and II. It is uploaded verbatim (imports rewritten to platform definitions) so that the proofs of the Part I statements can import it. It declares 3 names.
-- source:
--   G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Springer 2005; Lean module RNotes.PartI.Chapter01.ThirdIdentityTheta of the rnote repository at 163a232e.

import Definitions.hex_c0.hex_27.Def_RNotes_PartI_Chapter01_ThirdIdentityProducts
import Definitions.hex_3e.hex_57.Def_RNotes_PartI_Chapter01_Entry_1_2_2_First

set_option autoImplicit true
set_option relaxedAutoImplicit true

/-!
# The theta product in Entry 1.2.2

Source: Andrews--Berndt, Part I, Lemma 1.2.4, printed pp. 14--16,
full-volume PDF pp. 25--27, equations (1.2.7)--(1.2.8); its `p=5,j=1,k=2`
specialization is (1.2.20), printed p. 18, PDF p. 29. The fifth-root product
is proved by Jacobi's triple product and residue-class
rearrangements of absolutely convergent q-products. Multiplying the three
cleared mixed-orbit identities retains every zero of the theta denominator.
The zero-parameter boundary is evaluated directly from the theta series.
-/

namespace RNotes.PartI.Chapter01.ThirdIdentityTheta
open RNotes
open RNotes.PartI.Chapter01.Entry_1_2_2
open RNotes.PartI.Chapter01.ThirdIdentityProducts
open scoped BigOperators

/-- Jacobi's product with both theta arguments negative. The normalization
makes the q-Pochhammer parameters unsigned monomials and keeps their common
base equal to the product of the monomials. -/
theorem negativeThetaProduct (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hab : ‖a*b‖ < 1) :
    ramanujanTheta (-a) (-b) = qPochhammerInfinity a (a*b) *
      qPochhammerInfinity b (a*b) * qPochhammerInfinity (a*b) (a*b) := by
  simpa [ramanujanThetaProduct] using
    ramanujanTheta_eq_thetaProduct (-a) (-b) (neg_ne_zero.mpr ha)
      (neg_ne_zero.mpr hb) (by simpa using hab)

/-- The fifth-root theta product on the nonzero parameter locus. The three
mixed q-product identities have exactly the three Jacobi factors of the
large theta as their missing factors; multiplying them needs no cancellation.
This is the product lemma used in the third identity, with the common base
written `a*b` to expose its algebraic structure. -/
theorem thetaProduct_nonzero (z a b : ℂ) (hz : IsPrimitiveRoot z 5)
    (ha : a ≠ 0) (hb : b ≠ 0) (hab : ‖a*b‖ < 1) :
    ramanujanTheta (-(b^5*(a*b)^5)) (-(a^5*(a*b)^15)) *
      (∏ j : Fin 5, ramanujanTheta (-(z^j.val*a)) (-(z^(j.val*2)*b))) =
    ramanujanTheta (-(a^5)) (-(b^5)) *
      ramanujanTheta (-(b*(a*b))) (-(a*(a*b)^3)) ^ 5 := by
  let s := a*b
  have hs : ‖s‖ < 1 := hab
  have hs0 : s ≠ 0 := mul_ne_zero ha hb
  have hs5 : ‖s^5‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hs25 : ‖s^25‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg s) hs (by norm_num)
  have hznorm : ‖z‖ = 1 :=
    Complex.norm_eq_one_of_pow_eq_one hz.pow_eq_one (by norm_num)
  have hz0 : z ≠ 0 := hz.ne_zero (by norm_num)
  have baseA : (b^5*s^5)*(a^5*s^15) = s^25 := by dsimp [s]; ring
  have baseB : a^5*b^5 = s^5 := by dsimp [s]; ring
  have baseC : (b*s)*(a*s^3) = s^5 := by dsimp [s]; ring
  have hA : ramanujanTheta (-(b^5*s^5)) (-(a^5*s^15)) =
      qPochhammerInfinity (b^5*s^5) (s^25) *
      qPochhammerInfinity (a^5*s^15) (s^25) *
      qPochhammerInfinity (s^25) (s^25) := by
    rw [negativeThetaProduct _ _ (by simp [hb, hs0]) (by simp [ha, hs0])
      (by rw [baseA]; exact hs25), baseA]
  have hB : ramanujanTheta (-(a^5)) (-(b^5)) =
      qPochhammerInfinity (a^5) (s^5) * qPochhammerInfinity (b^5) (s^5) *
      qPochhammerInfinity (s^5) (s^5) := by
    rw [negativeThetaProduct _ _ (by simp [ha]) (by simp [hb])
      (by rw [baseB]; exact hs5), baseB]
  have hC : ramanujanTheta (-(b*s)) (-(a*s^3)) =
      qPochhammerInfinity (b*s) (s^5) * qPochhammerInfinity (a*s^3) (s^5) *
      qPochhammerInfinity (s^5) (s^5) := by
    rw [negativeThetaProduct _ _ (by simp [hb, hs0]) (by simp [ha, hs0])
      (by rw [baseC]; exact hs5), baseC]
  have hrot (j : Fin 5) : ramanujanTheta (-(z^j.val*a)) (-(z^(j.val*2)*b)) =
      qPochhammerInfinity (z^(j.val*1)*a) (z^(j.val*3)*s) *
      qPochhammerInfinity (z^(j.val*2)*b) (z^(j.val*3)*s) *
      qPochhammerInfinity (z^(j.val*3)*s) (z^(j.val*3)*s) := by
    have hp : (z^j.val*a)*(z^(j.val*2)*b) = z^(j.val*3)*s := by
      dsimp [s]
      rw [show j.val*3 = j.val+j.val*2 by omega, pow_add]
      ring
    rw [negativeThetaProduct _ _ (by simp [ha, hz0]) (by simp [hb, hz0])
      (by rw [hp]; simpa [norm_mul, norm_pow, hznorm] using hs), hp]
    simp
  have hp1 := qpoch_mixed_clear_one z a s hz hs
  have hp2 := qpoch_mixed_clear_two z b s hz hs
  have hp3 := qpoch_mixed_clear_three z s s hz hs
  have he3 : s^5*s^20 = s^25 := by ring
  have he4 : s*s^4 = s^5 := by ring
  rw [he3, he4] at hp3
  change ramanujanTheta (-(b^5*s^5)) (-(a^5*s^15)) * _ =
    ramanujanTheta (-(a^5)) (-(b^5)) * ramanujanTheta (-(b*s)) (-(a*s^3))^5
  rw [hA, hB, hC]
  simp_rw [hrot]
  simp only [Finset.prod_mul_distrib]
  convert congrArg₂ (· * ·) (congrArg₂ (· * ·) hp1 hp2) hp3 using 1 <;> (try rfl) <;> ring

/-- The denominator-cleared theta product in the variables of Entry 1.2.2.
The nonzero case specializes the three-factor product argument to
`a=r`, `b=λr²`. At `r=0` every theta is 1; at `λ=0` the identity is the
finite cyclotomic factorization `∏(1-ζʲr)=1-r⁵`. No theta value is cancelled. -/
theorem thetaProduct (l r z : ℂ) (hz : IsPrimitiveRoot z 5)
    (hdom : sourceDomain l r) :
    A l (r^5) * (∏ j ∈ Finset.range 5, T l (z^j*r)) = C l (r^5) := by
  by_cases hr : r = 0
  · subst r
    norm_num [A, T, C, ramanujanTheta_right_zero]
  by_cases hl : l = 0
  · subst l
    simpa [A, T, C, ramanujanTheta_right_zero, sub_eq_add_neg] using
      ThirdIdentityAlgebra.primitive_fifth_linear_product z r hz
  have hs : ‖r*(l*r^2)‖ < 1 := by
    have he : r*(l*r^2) = l*r^3 := by ring
    rw [he]
    exact hdom
  have h := thetaProduct_nonzero z r (l*r^2) hz hr
    (mul_ne_zero hl (pow_ne_zero _ hr)) hs
  have hA : A l (r^5) =
      ramanujanTheta (-((l*r^2)^5*(r*(l*r^2))^5))
        (-(r^5*(r*(l*r^2))^15)) := by
    unfold A
    congr 1 <;> ring
  have hC : C l (r^5) =
      ramanujanTheta (-(r^5)) (-((l*r^2)^5)) *
        ramanujanTheta (-((l*r^2)*(r*(l*r^2))))
          (-(r*(r*(l*r^2))^3))^5 := by
    unfold C
    congr 2 <;> congr 1 <;> ring
  have hT : (∏ j ∈ Finset.range 5, T l (z^j*r)) =
      ∏ j : Fin 5, ramanujanTheta (-(z^j.val*r)) (-(z^(j.val*2)*(l*r^2))) := by
    rw [Fin.prod_univ_eq_prod_range
      (fun j => ramanujanTheta (-(z^j*r)) (-(z^(j*2)*(l*r^2)))) 5]
    apply Finset.prod_congr rfl
    intro j hj
    unfold T
    congr 1
    simp only [mul_pow, pow_mul]
    ring
  rw [hA, hT, hC]
  exact h

end RNotes.PartI.Chapter01.ThirdIdentityTheta


