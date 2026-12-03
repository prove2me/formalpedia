-- Prove2me | solution 1 for GOSNIZK.DLINCommit.completeness
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-02T23:33:44.350352+00:00
-- url     : https://prove2.me/submissions/c99a0ebc-ed70-49be-95e7-972a4d4c567f

import Mathlib
import Definitions.hex_85.hex_95.Def_GOSNIZK_DLINCommit_Properties
import Theorems.hex_a8.hex_f7.Thm_GOSNIZK_DLINCommit_theorem_4
namespace GOSNIZK.DLINCommit

variable {G GT : Type*} [CommGroup G] [Fintype G] [CommGroup GT] [Fintype GT]

/-- Proof of Theorem 4, p. 13: perfect completeness of the 0/1 proof of Figure 2 (with the corrected signs
of `t` in `π₁₂`, `π₂₁`; see `P01`) on either type of key. -/
theorem _root_.solution (S : DLINSetup G GT) : S.PerfectCompleteness := by
  first
  | exact (((((((GOSNIZK.DLINCommit.theorem_4 S)).2).2).2).2).2).1
  | (intros; exact (((((((GOSNIZK.DLINCommit.theorem_4 S)).2).2).2).2).2).1)
  | (apply GOSNIZK.DLINCommit.theorem_4 <;> first | assumption | infer_instance)

end GOSNIZK.DLINCommit
