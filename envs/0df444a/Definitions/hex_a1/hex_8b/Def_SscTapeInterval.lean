-- Prove2me | Definitions.hex_a1.hex_8b.Def_SscTapeInterval
-- name    : SscTapeInterval
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:54:35.447208+00:00
-- url     : https://prove2.me/theorems/a18bbf64-85f6-5fab-a5df-5dfa2ec744f3
-- title:
--   Absolute cells and bounded subroutine calls
-- statement:
--   The callee sees a translated copy of a tape interval. The caller may store arbitrary symbols outside that interval.

import Definitions.hex_e6.hex_0f.Def_SscTapes

namespace Ssc

/-- Symbol at a fixed absolute address when the head is at the recorded position. -/
def cell {q : ℕ} (z : Cfg q × ℤ) (i : ℤ) : Symbol := z.1.Tape.nth (i-z.2)

/-- A call with an arbitrary outside tape. The caller stores the callee's interval at
offset base and enters the same finite-control state. -/
def SameInterval {q : ℕ} (base lo hi : ℤ) (source target : Cfg q × ℤ) : Prop :=
  target.1.q=source.1.q ∧ target.2=source.2+base ∧
  ∀ i, lo≤i → i≤hi → cell target (i+base)=cell source i

end Ssc


