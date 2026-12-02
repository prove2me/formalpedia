-- Prove2me | Definitions.hex_00.hex_a4.Def_HKOT23Verified_HKOT23NachtergaeleWindows
-- name    : HKOT23Verified_HKOT23NachtergaeleWindows
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:42:19.075039+00:00
-- url     : https://prove2.me/theorems/00a46d3d-b77b-58e8-9a6c-286af318634a
-- statement:
--   For an $N$-term sequence, width $w$, and index $i$, define the backward window $$W_i=\{j: j\le i<j+w\}.$$ The truncation at the left endpoint is included in this definition. It is the finite window used to localize the martingale argument and count overlap.
-- source:
--   HKOT23 Appendix C and its BHH16, Schur-Weyl, and exact gate-synthesis dependencies. Source-aligned local formalization: HKOT23NachtergaeleWindows.lean. https://arxiv.org/pdf/1208.0692v4

import Mathlib
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- The backward martingale window with exactly `width` possible sites. -/
def backwardWindow (N width : ℕ) (i : Fin N) : Finset (Fin N) :=
  Finset.univ.filter (fun j => j ≤ i ∧ i.val < j.val+width)







end HKOT23.BHH

end


