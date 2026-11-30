-- Prove2me | solution 1 for QseriesFormalization.Ch10.both_good_atom_weights_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:57:23.178208+00:00
-- url     : https://prove2.me/submissions/32898ab8-6fa5-438d-bde2-87323451c382

import Definitions.hex_bd.hex_98.Def_QseriesFormalization_Ch10_PrimeExactCount
import Mathlib.Tactic
import Definitions.hex_52.hex_3b.Def_QseriesFormalization_Ch10_PrimeSignCoherence
import Theorems.hex_fd.hex_86.Thm_QseriesFormalization_Ch10_both_good_atom_coordinates
import Theorems.hex_95.hex_d7.Thm_QseriesFormalization_Ch10_PrimeFinAtom_norm
import Theorems.hex_60.hex_4d.Thm_QseriesFormalization_Ch10_PrimeFinAtom_spec
import Theorems.hex_f4.hex_14.Thm_QseriesFormalization_Ch10_PrimeFinAtom_weight_eq_BWeight
import Theorems.hex_f7.hex_05.Thm_QseriesFormalization_Ch10_conjAtom_weight_eq


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (hp : Nat.Prime p) (hp10 : p % 10 = 1)
    {x : PhiInt} (hnorm : PhiInt.norm x = -(p : Int))
    (c : GeometricSectorCert x)
    (o : OrientedSectorNormalization (p := p) x c)
    (hleft : Contributes x c.toSectorCert)
    (hright : Contributes (PhiInt.star x) c.reflected.toSectorCert)
    (left : PrimeClassAtom x ((p - 1) / 10))
    (right : PrimeClassAtom (PhiInt.star x) ((p - 1) / 10)) :
    left.atom.weight = right.atom.weight := by
  rcases both_good_atom_coordinates hp hp10 hnorm c o hleft hright
      left right with ⟨k, t, hleft_kr, hright_kr⟩
  rw [PrimeFinAtom.weight_eq_BWeight, PrimeFinAtom.weight_eq_BWeight,
    hleft_kr, hright_kr]
  exact conjAtom_weight_eq k t (by
    have h := (PrimeFinAtom.spec left.atom).1
    rw [hleft_kr] at h
    exact h)
end QseriesFormalization.Ch10
