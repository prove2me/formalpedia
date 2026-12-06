-- Prove2me | solution 1 for ssc_d1_cauchy_product
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:34.883865+00:00
-- url     : https://prove2.me/submissions/f442447d-8922-4efb-80fa-a62e50ffe460

import Definitions.hex_30.hex_2c.Def_SscCrossing
import Mathlib.Tactic.Ring
private theorem addOmitted {a : ℕ} (b t r : Ssc.D1.Grid a) :
    Ssc.D1.gridFactor t r * Ssc.D1.shiftedWeight b t r =
      Polynomial.C ((Ssc.D1.derivativeAt b:ℚ)⁻¹) * ∏ q, Ssc.D1.gridFactor t q := by
  classical
  have mapped : (Ssc.D1.shiftedNumerator t r).map (Int.castRingHom ℚ) =
      (Finset.univ.erase r).prod (Ssc.D1.gridFactor t) := by
    unfold Ssc.D1.shiftedNumerator
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro q _
    simp only [Ssc.D1.gridFactor,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_C,
      Polynomial.map_X,Int.coe_castRingHom,Int.cast_sub,Int.cast_natCast,Int.cast_pow,Int.cast_ofNat,
      Nat.cast_pow,Nat.cast_ofNat]
  rw [Ssc.D1.shiftedWeight,mapped,mul_left_comm,Finset.mul_prod_erase _ _ (Finset.mem_univ r)]

theorem solution {a : ℕ} (b t r : Ssc.D1.Grid a) :
    Ssc.D1.gridFactor t r * Ssc.D1.shiftedWeight b t r =
      Polynomial.C ((2:ℚ)^(a+1)) * Polynomial.X * Ssc.D1.shiftedWeight b t t := by
  have same := (addOmitted b t r).trans (addOmitted b t t).symm
  simpa [Ssc.D1.gridFactor] using same
