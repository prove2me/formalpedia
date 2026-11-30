-- Prove2me | solution 1 for RealIntervals.isConnected_BoundedInterval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T15:42:01.163769+00:00
-- url     : https://prove2.me/submissions/385ff23b-4da2-4ef5-bafd-caa05247bc42

import Mathlib
import Definitions.hex_a2.hex_96.Def_OneMfld_RealIntervals

set_option autoImplicit true
open Set
open RealIntervals
open BoundedIntervalKind
namespace RealIntervals
theorem _root_.solution (I : BoundedInterval)
    : IsConnected (BoundedInterval_as_set I) := by
  rw [BoundedInterval_as_set.eq_def]
  have ⟨a, b, lt, kind⟩ := I
  match kind with
  | IooKind => exact isConnected_Ioo lt
  | IocKind => exact isConnected_Ioc lt
  | IcoKind => exact isConnected_Ico lt
  | IccKind => exact isConnected_Icc (LT.lt.le lt)
end RealIntervals
