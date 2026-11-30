-- Prove2me | solution 1 for QseriesFormalization.Ch10.splitPrimeCert_at_least_one_contributes
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T22:37:10.121226+00:00
-- url     : https://prove2.me/submissions/5a7e3758-d6ce-40b8-afce-38636db6c501

import Definitions.hex_b8.hex_0e.Def_QseriesFormalization_Ch10_BadClass
import Mathlib.Data.ZMod.Basic
import Definitions.hex_e5.hex_48.Def_QseriesFormalization_Ch10_SplitPrime
import Theorems.hex_a9.hex_59.Thm_QseriesFormalization_Ch10_at_least_one_contributes


set_option autoImplicit true
open QseriesFormalization
open QseriesFormalization.Ch10
namespace QseriesFormalization.Ch10
theorem _root_.solution
    {p : Nat} (sp : SplitPrimeCert p) (c : SectorCert sp.π) :
    Contributes sp.π c ∨
      Contributes (PhiInt.star sp.π) (reflectedSectorCert sp.π c) :=
  at_least_one_contributes sp.π c sp.hmod2
end QseriesFormalization.Ch10
