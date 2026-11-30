-- Prove2me | solution 1 for Submission.rollUp_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T08:20:05.223343+00:00
-- url     : https://prove2.me/submissions/5d92968c-7ba4-4855-8cf1-2b11efbd0679

module
public import Definitions.hex_2f.hex_e3.Def_RamanujanNested
public import Definitions.hex_86.hex_ae.Def_RamanujanNested_Solution

set_option autoImplicit true
@[expose] public section

namespace Submission
theorem _root_.solution (a : ℕ → ℝ) (T : ℝ) (n : ℕ) :
    Submission.rollUp a T (n + 1) =
      Real.sqrt (1 + a 1 * Submission.rollUp (fun k => a (k + 1)) T n) := rfl
end Submission
