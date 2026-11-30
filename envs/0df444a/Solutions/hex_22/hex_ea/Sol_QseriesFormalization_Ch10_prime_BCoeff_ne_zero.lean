-- Prove2me | solution 1 for QseriesFormalization.Ch10.prime_BCoeff_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:19:16.143524+00:00
-- url     : https://prove2.me/submissions/bcb4ea8a-baa0-4055-aa68-f3aa8b5a7597

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_40.hex_7d.Thm_QseriesFormalization_Ch10_BCoeff_natAbs_eq_atomCount_at_prime
import Theorems.hex_02.hex_a6.Thm_QseriesFormalization_Ch10_atomCount_eq_one_or_two_at_prime
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (ostar : OrientedSectorNormalization (p := p)
      (PhiInt.star x) c.reflected) :
    BCoeff ((p - 1) / 10) ≠ 0 := by
  have hmag := BCoeff_natAbs_eq_atomCount_at_prime hp hp10 hnorm c o ostar
  rcases atomCount_eq_one_or_two_at_prime hp hp10 hnorm c o ostar with h | h
  · rw [h] at hmag
    exact (Int.natAbs_ne_zero.mp (by omega))
  · rw [h] at hmag
    exact (Int.natAbs_ne_zero.mp (by omega))
end QseriesFormalization.Ch10
