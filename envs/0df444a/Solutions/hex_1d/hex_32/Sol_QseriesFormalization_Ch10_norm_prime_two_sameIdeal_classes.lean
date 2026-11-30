-- Prove2me | solution 1 for QseriesFormalization.Ch10.norm_prime_two_sameIdeal_classes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:16:58.6434+00:00
-- url     : https://prove2.me/submissions/9072722c-710d-4361-9f63-d9d1f3b96cdd

import Definitions.hex_05.hex_31.Def_QseriesFormalization_Ch10_PrimeOrbit
import Mathlib.Tactic
import Definitions.hex_4b.hex_56.Def_QseriesFormalization_Ch10_UnitClassification
import Theorems.hex_c7.hex_7a.Thm_QseriesFormalization_Ch10_sameIdeal_of_norm_one_mul
import Theorems.hex_01.hex_3d.Thm_QseriesFormalization_Ch10_norm_prime_two_orbits


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {t : ZMod p} (ht : (5 : ZMod p) = t ^ 2) {x y : PhiInt}
    (hxnorm : PhiInt.norm x = -(p : Int))
    (hynorm : PhiInt.norm y = -(p : Int)) :
    sameIdeal x y ∨ sameIdeal (PhiInt.star x) y := by
  rcases norm_prime_two_orbits hp hp10 ht hxnorm hynorm with
    ⟨u, hu, hy⟩ | ⟨u, hu, hy⟩
  · left
    rw [hy]
    exact sameIdeal_of_norm_one_mul u x hu
  · right
    rw [hy]
    exact sameIdeal_of_norm_one_mul u (PhiInt.star x) hu
end QseriesFormalization.Ch10
