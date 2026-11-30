-- Prove2me | solution 1 for QseriesFormalization.Ch10.prime_BCoeff_natAbs_eq_two_iff_iota_one_unconditional
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:29:11.946306+00:00
-- url     : https://prove2.me/submissions/ee34d989-fe02-49fb-8915-3b63e42029e1

import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Definitions.hex_ab.hex_76.Def_QseriesFormalization_Ch10_PrimeIdealInvariant
import Mathlib.Tactic
import Definitions.hex_af.hex_5d.Def_QseriesFormalization_Ch10_PrimeCoefficientTheorem
import Theorems.hex_4f.hex_e2.Thm_QseriesFormalization_Ch10_prime_BCoeff_natAbs_eq_two_iff_iota_one
import Theorems.hex_82.hex_d1.Thm_QseriesFormalization_Ch10_PhiInt_norm_star
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_cf.hex_46.Thm_QseriesFormalization_Ch10_exists_orientedSectorNormalization


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x) :
    (BCoeff ((p - 1) / 10)).natAbs = 2 ↔
      iotaCert x c.toSectorCert = 1 := by
  rcases exists_orientedSectorNormalization hp10 hnorm c with ⟨o⟩
  have hstar_norm : PhiInt.norm (PhiInt.star x) = -(p : Int) := by
    rw [PhiInt.norm_star, hnorm]
  rcases exists_orientedSectorNormalization hp10 hstar_norm c.reflected with
    ⟨ostar⟩
  exact prime_BCoeff_natAbs_eq_two_iff_iota_one hp hp10 hnorm c o ostar
end QseriesFormalization.Ch10
