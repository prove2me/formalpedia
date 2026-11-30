-- Prove2me | solution 1 for RealIntervals.closure_BoundedInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:37:19.202641+00:00
-- url     : https://prove2.me/submissions/42bb4458-deda-4215-a4e4-7bb2943caa78

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals
import Theorems.hex_d5.hex_84.Thm_RealIntervals_BoundedInterval_subset_Icc
import Theorems.hex_b4.hex_97.Thm_RealIntervals_BoundedInterval_contains_Ioo

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval) : closure (BoundedInterval_as_set I) = Icc I.left_endpoint I.right_endpoint := by
  apply Subset.antisymm
  . calc closure (BoundedInterval_as_set I)
      ⊆ closure (Icc I.left_endpoint I.right_endpoint)
        := closure_mono (BoundedInterval_subset_Icc I)
    _ = Icc I.left_endpoint I.right_endpoint
        := IsClosed.closure_eq isClosed_Icc
  . calc Icc I.left_endpoint I.right_endpoint
      = closure (Ioo I.left_endpoint I.right_endpoint)
        := (closure_Ioo (ne_of_lt I.left_lt_right)).symm
    _ ⊆ closure (BoundedInterval_as_set I)
        := closure_mono (BoundedInterval_contains_Ioo I)
end RealIntervals
