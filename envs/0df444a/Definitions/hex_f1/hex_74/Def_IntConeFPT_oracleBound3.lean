-- Prove2me | Definitions.hex_f1.hex_74.Def_IntConeFPT_oracleBound3
-- name    : IntConeFPT_oracleBound3
-- status  : Definition
-- author  : @ohnesorgefelix
-- created : 2026-11-30T10:16:36.225133+00:00
-- url     : https://prove2.me/theorems/f1746621-8571-5d45-ad48-b5d6c6021b4e
-- title:
--   Oracle time bound $2^{C d^3}\cdot L^C$
-- statement:
--   The time bound $\mathrm{oracleBound3}(C,d,L)=2^{C d^3}\cdot L^C$ (real-valued), for a constant $C$, the dimension $d$ of the integer block and the input length $L$. It is the variant of `oracleBound` ($2^{C d^2\log_2(d+1)}\cdot L^C$) used when the integer pricing step of Jansen–Ohnesorge–Schumacher (Lemma 29) is implemented with an oracle Lenstra-type algorithm whose running time is $2^{O(n^3)}$ in the dimension $n$.
-- source:
--   Jansen–Ohnesorge–Schumacher, arXiv:2609.31328, Lemma 29, p.33 (time bound weakened); Koana–Kumabe, arXiv:2609.16923v2, Lemma 5, p.5

import Mathlib

namespace IntConeFPT

/-- **The weakened oracle time bound `2^{C d³} · L^C`.**
Variant of `oracleBound` (whose exponent is `C d² log₂(d+1)`) used when the integer pricing step is
carried out with an oracle Lenstra-type algorithm whose running time is `2^{O(n³)}` in the
dimension `n` (Koana–Kumabe, arXiv:2609.16923v2, Lemma 5, p.5). Here `C` is the constant, `d` the
dimension of the integer block and `L` the input length. -/
noncomputable def oracleBound3 (C d L : ℕ) : ℝ := (2 : ℝ) ^ ((C : ℝ) * (d : ℝ) ^ 3) * (L : ℝ) ^ C

end IntConeFPT


