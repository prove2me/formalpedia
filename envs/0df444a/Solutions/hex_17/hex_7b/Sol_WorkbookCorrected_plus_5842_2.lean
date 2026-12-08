-- Prove2me | solution 2 for WorkbookCorrected.plus_5842
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T01:02:34.6634+00:00
-- url     : https://prove2.me/submissions/291fc59f-d5e0-43a6-b280-e5a74e8fd7a2

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.NormNum
theorem solution : (Nat.choose 16 2 * (Nat.choose 14 2) * (Nat.choose 12 2) * (Nat.choose 10 2) * (Nat.choose 8 2) * (Nat.choose 6 2) * (Nat.choose 4 2) * (Nat.choose 2 2)) = 81729648000 := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
