-- Prove2me | solution 1 for RealIntervals.isBoundedBelow_BoundedInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:42:22.584886+00:00
-- url     : https://prove2.me/submissions/76170e21-e41e-4fc3-9441-a8a257f18830

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_d5.hex_84.Thm_RealIntervals_BoundedInterval_subset_Icc

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval)
    : BddBelow (BoundedInterval_as_set I) :=
  BddBelow.mono (BoundedInterval_subset_Icc I) bddBelow_Icc
end RealIntervals
