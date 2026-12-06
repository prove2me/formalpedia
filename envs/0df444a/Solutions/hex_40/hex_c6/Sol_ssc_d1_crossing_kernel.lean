-- Prove2me | solution 1 for ssc_d1_crossing_kernel
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:06.191595+00:00
-- url     : https://prove2.me/submissions/a4758109-767b-4d55-a77a-19160e98efe3

import Definitions.hex_30.hex_2c.Def_SscCrossing
import Theorems.hex_0c.hex_49.Thm_ssc_d1_cauchy_product
import Theorems.hex_fb.hex_3b.Thm_ssc_d1_tile_expansion
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination


theorem solution {R : Type} [CommRing R] (hom : Ssc.D1.dyadicIntegers →+* R)
    {a : ℕ} (base t r : Ssc.D1.Grid a) (p i v j : ℕ) (va : v ≤ a) (vi : v ≤ i)
    (d : ℤ) (odd : Odd d)
    (offset : (t.val : ℤ)-r.val=2^v*d-2^(i+1)*j)
    (P Q : Polynomial Ssc.D1.dyadicIntegers)
    (numerator : P.map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight base t r)
    (diagonal : Q.map Ssc.D1.dyadicIntegers.subtype=Ssc.D1.shiftedWeight base t t)
    (z : R) (precision : (2:R)^(p+1)=0) :
    P.eval₂ hom z = (Finset.range p).sum (fun b =>
      Ssc.D1.tileCoefficient a i v d z (Q.eval₂ hom z) b * (j:R)^b) ∧
    ∀ b, (2:R)^(b+1) ∣ Ssc.D1.tileCoefficient a i v d z (Q.eval₂ hom z) b := by
  let K := Ssc.D1.dyadicIntegers
  have powers (w : ℕ) (h : v≤w) :
      (2:Polynomial ℚ)^v*2^(w+1-v)=2^(w+1) := by
    rw [←pow_add]
    congr 1
    omega
  have offsetQ : (t.val:ℚ)-r.val=(2:ℚ)^v*d-2^(i+1)*j := by exact_mod_cast offset
  have shift :
      (2:Polynomial ℚ)^v * (Polynomial.C (d:ℚ)+2^(a+1-v)*Polynomial.X-2^(i+1-v)*Polynomial.C (j:ℚ)) =
        Ssc.D1.gridFactor t r := by
    rw [Ssc.D1.gridFactor,offsetQ]
    simp only [map_sub,map_mul,map_pow,map_ofNat]
    linear_combination Polynomial.X * powers a va - Polynomial.C (j:ℚ) * powers i vi
  have reduced :
      (Polynomial.C (d:ℚ)+2^(a+1-v)*Polynomial.X-2^(i+1-v)*Polynomial.C (j:ℚ)) *
        P.map K.subtype = 2^(a+1-v)*Polynomial.X*Q.map K.subtype := by
    apply mul_left_cancel₀ (pow_ne_zero v (by norm_num : (2:Polynomial ℚ)≠0))
    rw [←mul_assoc,shift,numerator,diagonal,ssc_d1_cauchy_product]
    simp only [map_pow,map_ofNat]
    linear_combination -Polynomial.X * Ssc.D1.shiftedWeight base t t * powers a va
  have integral :
      (Polynomial.C (d:K)+2^(a+1-v)*Polynomial.X-2^(i+1-v)*Polynomial.C (j:K))*P =
        2^(a+1-v)*Polynomial.X*Q := by
    apply Polynomial.map_injective K.subtype K.subtype_injective
    simpa using reduced
  apply ssc_d1_tile_expansion p a i v va vi d odd z (Q.eval₂ hom z) (j:R) (P.eval₂ hom z) precision
  have spec := congrArg (Polynomial.eval₂RingHom hom z) integral
  have evX : (Polynomial.eval₂RingHom hom z) Polynomial.X=z := Polynomial.eval₂_X ..
  simp only [map_mul,map_add,map_sub,map_pow,map_ofNat,map_intCast,map_natCast,evX] at spec
  exact spec
