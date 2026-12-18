-- Prove2me | Definitions.hex_e8.hex_20.Def_AlgoMonoculture_CoordinationGames
-- name    : AlgoMonoculture_CoordinationGames
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:03:45.479743+00:00
-- url     : https://prove2.me/theorems/e820b3a8-ffc8-5ab8-94b5-7028f40afd87
-- title:
--   The coordination game and the coordinated divergence game on the action set A
-- statement:
--   Let $A$ be the common action set of the two players (Section 2).
--
--   - In the **coordination game**, at the action profile $(a,b)$ both players get payoff $1$ if $a=b$ and $0$ otherwise.
--   - In the **coordinated divergence game**, both players get payoff $1$ if $a\ne b$ and $0$ otherwise.
--
--   Both are two-player games on $A$ in the sense of `AlgoMonoculture.TwoPlayerGame`. Each is symmetric and gives the two players a common payoff. Figure 2 of the paper shows both games for $n=5$.
-- source:
--   Gonzalo Ballestero, Hadi Hosseini, Samarth Khanna and Ran I. Shorrer, Strategic Algorithmic Monoculture: Experimental Evidence from Coordination Games, arXiv:2604.09502v3, Section 2, p. 7 (PDF 8); Figure 2, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_17.hex_05.Def_AlgoMonoculture_TwoPlayerGame

namespace AlgoMonoculture

variable (A : Type*) [DecidableEq A]

/-- The (pure) coordination game on the common action set `A` (arXiv:2604.09502v3, Section 2,
p. 7, PDF 8): at the action profile `(a, b)` both players get payoff `1` if `a = b` and `0`
otherwise. -/
def coordinationGame : TwoPlayerGame A where
  u := fun _ a b => if a = b then 1 else 0

/-- The (pure) coordinated divergence game on the common action set `A` (Section 2, p. 7, PDF 8):
at the action profile `(a, b)` both players get payoff `1` if `a ≠ b` and `0` otherwise. -/
def divergenceGame : TwoPlayerGame A where
  u := fun _ a b => if a = b then 0 else 1

end AlgoMonoculture


