-- Prove2me | Definitions.hex_a3.hex_df.Def_CutRankSched_Impl_Base
-- name    : CutRankSched_Impl_Base
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T14:57:03.740134+00:00
-- url     : https://prove2.me/theorems/a3dfaee9-6ecb-5c50-8b8d-4b6653a0d971
-- title:
--   Compacted input word and state-count bound for the cut-rank DP machine
-- statement:
--   Two auxiliary objects used by the machine-level proof of Theorem 5.2 (the cut-rank dynamic program).
--
--   1. **The compacted input word.** For bit strings $E$ (the encoding of an instance) and $w$ (the binary encoding of the budget $L$), let $h$ be the bit "$w$ has a one beyond position $|E|$" and let $w_{\le |E|}$ be the first $|E|$ bits of $w$. Then
--   $$\mathrm{compact}(E,w) \;=\; h \,\cdot\, \mathrm{frame}(w_{\le |E|}) \,\cdot\, E ,$$
--   where $\mathrm{frame}(b_1\cdots b_r)=1b_1\,1b_2\cdots 1b_r\,0$. This is the word left by the first (bit-level) phase of the machine: when $L$ has more bits than the instance encoding, only the flag $h=1$ is kept (then $L>n$ and the instance is trivially feasible), so the work space never depends on $\log L$ beyond $|E|$.
--
--   2. **The state-count bound.** For an instance $I$ with cut-rank $\kappa_\pi$ and residual frontier width $w^\circ$ and a budget $L$,
--   $$S_b(I,L) \;=\; 2^{\kappa_\pi(\kappa_\pi+1)/2}\,(L+1)^{\kappa_\pi}\,L^{w^\circ},$$
--   the bound on the number of DP states per cut given by Lemma 5.3 and the state-count step in the proof of Theorem 5.2.
--
--   **Formalization Note** Both live in the namespace `CutRankSched.Impl`; `Sb` uses the platform definitions `cutRank` and `width`.
-- source:
--   Zhao–Chen–Li–Kong–Peng–Yu–Yue, Cut-Rank Dynamic Programming for Fixed-Event Hardware-Constrained Pauli-Rotation Scheduling, Theorem 5.2 (p.10) and Lemma 5.3, Eq. (12)

import Mathlib
import Definitions.hex_a8.hex_e7.Def_SubexponentialSAT
import Definitions.hex_a0.hex_1f.Def_CutRankSched_cutRank
import Definitions.hex_d6.hex_2a.Def_CutRankSched_width
section
set_option autoImplicit false
namespace CutRankSched.Impl
open CutRankSched OAI.Algorithms.SubexponentialSAT
def compact (E Lw : List Bool) : List Bool :=
  (Lw.drop E.length).any id :: (Encoding.frame (Lw.take E.length) ++ E)
noncomputable def Sb (I : Instance) (L : ℕ) : ℕ :=
  2 ^ (cutRank I * (cutRank I + 1) / 2) * (L + 1) ^ cutRank I * L ^ width I
end CutRankSched.Impl
end


