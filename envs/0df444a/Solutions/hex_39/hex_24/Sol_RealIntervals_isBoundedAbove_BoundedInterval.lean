-- Prove2me | solution 1 for RealIntervals.isBoundedAbove_BoundedInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:42:23.259897+00:00
-- url     : https://prove2.me/submissions/47642e63-f8bd-41f8-ac7d-17ed2d0422d9

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_d5.hex_84.Thm_RealIntervals_BoundedInterval_subset_Icc

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval)
    : BddAbove (BoundedInterval_as_set I) :=
  BddAbove.mono (BoundedInterval_subset_Icc I) bddAbove_Icc
end RealIntervals
