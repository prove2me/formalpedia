-- Prove2me | Definitions.hex_ff.hex_91.Def_collatzStrictBoundedRunsPhase
-- name    : collatzStrictBoundedRunsPhase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-04T15:56:15.783146+00:00
-- url     : https://prove2.me/theorems/ff913b9b-6bd3-51d0-a50f-25a85a763af8
-- title:
--   The phase unit of a coprime clock pair modulo 2^K - 3^P
-- statement:
--   Extends `collatzStrictBoundedRunsFactors`. In namespace `StrictBoundedRuns.Christoffel`:
--
--   * `phaseClockD u v` $=2^{11u+16v}-3^{7u+10v}$ (truncated subtraction in $\mathbb N$), the cycle denominator of a word with $u$ letters $A$ and $v$ letters $B$.
--   * `phaseClockX D` $=2^{11}\cdot(3^{7})^{-1}$ and `phaseClockY D` $=2^{16}\cdot(3^{10})^{-1}$ in $\mathbb Z/D\mathbb Z$: the inverse slopes of the two letters, read modulo $D$ (the inverse is the one of `ZMod`, meaningful when $3$ is a unit).
--   * `phaseClockT D a b` $=X^{a}Y^{b}$, the phase unit when $ub-va=1$.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR14.lean, sha256 edb2bcb3ea8b04ca91d3e0ee26e83e676a8ee601fbed49353b1a4b7a2e3aada3. Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_c6.hex_5e.Def_collatzStrictBoundedRunsFactors

noncomputable section

namespace StrictBoundedRuns.Christoffel

abbrev phaseClockD (u v : ℕ) : ℕ :=
  2 ^ (11 * u + 16 * v) - 3 ^ (7 * u + 10 * v)

noncomputable def phaseClockX (D : ℕ) : ZMod D :=
  (2 : ZMod D) ^ 11 * ((3 : ZMod D) ^ 7)⁻¹

noncomputable def phaseClockY (D : ℕ) : ZMod D :=
  (2 : ZMod D) ^ 16 * ((3 : ZMod D) ^ 10)⁻¹

noncomputable def phaseClockT (D a b : ℕ) : ZMod D :=
  phaseClockX D ^ a * phaseClockY D ^ b

end StrictBoundedRuns.Christoffel

end


