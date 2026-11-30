-- Prove2me | solution 1 for QseriesFormalization.Ch10.contributes_of_primeClassAtom
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:35:56.541281+00:00
-- url     : https://prove2.me/submissions/aa3933e3-62cc-47df-8725-7296762497ed

import Definitions.hex_f1.hex_c5.Def_QseriesFormalization_Ch10_PrimeFiniteAtoms
import Mathlib.Tactic
import Definitions.hex_84.hex_2b.Def_QseriesFormalization_Ch10_PrimeClassBridge
import Theorems.hex_11.hex_5a.Thm_QseriesFormalization_Ch10_contributes_of_sameIdeal_mem_L_sameWindowSign
import Theorems.hex_38.hex_ab.Thm_QseriesFormalization_Ch10_OrientedSectorNormalization_sameWindowSign
import Theorems.hex_ca.hex_1e.Thm_QseriesFormalization_Ch10_PrimeFinAtom_mem_L
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_86.hex_cb.Thm_QseriesFormalization_Ch10_PrimeFinAtom_sameWindowSign


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (a : PrimeClassAtom x ((p - 1) / 10)) :
    Contributes x c.toSectorCert := by
  exact contributes_of_sameIdeal_mem_L_sameWindowSign hp hp10 hnorm c o
    a.atom.sameWindowSign a.atom.mem_L a.same
end QseriesFormalization.Ch10
