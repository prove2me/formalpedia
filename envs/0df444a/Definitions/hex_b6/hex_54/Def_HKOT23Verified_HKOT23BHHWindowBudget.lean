-- Prove2me | Definitions.hex_b6.hex_54.Def_HKOT23Verified_HKOT23BHHWindowBudget
-- name    : HKOT23Verified_HKOT23BHHWindowBudget
-- status  : Definition
-- author  : @stockfish-soup
-- created : 2026-12-02T09:46:17.283166+00:00
-- url     : https://prove2.me/theorems/b65493bd-31d9-5d92-bdda-7d57a8e4132c
-- statement:
--   For a tensor order $r\in\mathbb N$, define the natural-number window
--   $$w(r)=6\,\operatorname{clog}_2(2r),$$
--   where $\operatorname{clog}_2$ is the natural-number ceiling logarithm to base two, with Lean's total convention at zero.
--
--   This enlarged logarithmic block length supplies numerical slack for the direct $\ell$-power overlap-residual estimate in BHH16 (74). It is the locally chosen repaired window; the definition makes no claim that the printed $2\ell$-power step is valid.
-- source:
--   Source-aligned local formalization: Solutions/HKOT23BHHWindowBudget.lean, lines 7–10 (source module Solutions.HKOT23BHHWindowBudget). BHH16, https://arxiv.org/pdf/1208.0692v4, overlap estimate (74) and the martingale window; HKOT23 Appendix C, https://arxiv.org/pdf/2302.14066v2. The factor-six window is a local repair.

import Mathlib
section
set_option autoImplicit false

namespace HKOT23.BHH

/-- A logarithmic block length with slack for the direct ell-power
overlap estimate in BHH16 (74). The algorithm and martingale proof
are unchanged; this larger window avoids using the printed 2*ell step. -/
def safeMixingWindow (r : ℕ) : ℕ := 6*Nat.clog 2 (2*r)











end HKOT23.BHH

end


