-- Prove2me | solution 2 for WorkbookCorrected.plus_14131
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:12:44.883545+00:00
-- url     : https://prove2.me/submissions/5e57ac97-48cf-4c1e-b6fa-fc681ddf6f67

import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.factorial 5) = 5 * 4 * 3 * 2 * 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
