-- Prove2me | solution 1 for QseriesFormalization.Ch10.eq_oriented_of_sameIdeal_mem_L_sameWindowSign
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:29:32.216767+00:00
-- url     : https://prove2.me/submissions/6c77ed67-fa87-4a09-8e39-c5304d74ceb1

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_af.hex_5c.Thm_QseriesFormalization_Ch10_eq_normalized_or_neg_of_sameIdeal_sameWindowSign
import Theorems.hex_56.hex_9b.Thm_QseriesFormalization_Ch10_windowComp_zmod5_eq_one_of_mem_L
import Theorems.hex_16.hex_ae.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_oriented_unique


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} {x : PhiInt} (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    {y : PhiInt} (hy : SameWindowSign y) (hL : InL y)
    (hxy : sameIdeal x y) : y = o.oriented := by
  let oy : OrientedSectorNormalization (p := p) x c := {
    oriented := y
    eq_normalized_or_neg :=
      eq_normalized_or_neg_of_sameIdeal_sameWindowSign c hy hxy
    window_mod5 := windowComp_zmod5_eq_one_of_mem_L hL
  }
  exact (o.oriented_unique oy).symm
end QseriesFormalization.Ch10
