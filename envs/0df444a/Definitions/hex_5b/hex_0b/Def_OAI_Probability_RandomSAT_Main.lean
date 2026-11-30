-- Prove2me | Definitions.hex_5b.hex_0b.Def_OAI_Probability_RandomSAT_Main
-- name    : OAI_Probability_RandomSAT_Main
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-10-15T04:47:45.17499+00:00
-- url     : https://prove2.me/theorems/5b0b00d0-9346-4565-b3b9-c35a56fe108b
-- title:
--   The limiting center: limit superior of the normalized centers
-- statement:
--   For a clause size $k$, the limiting center is
--   $$
--   \alpha_k=\limsup_{n\to\infty}c_k(n),
--   $$
--   where $c_k(n)$ is the normalized capped center: $1/n$ times the expected number of the first $2^{k+1}n$ uniformly random proper $k$-clauses on $n$ variables for which the corresponding prefix of the formula is still satisfiable.
--
--   For every $k\ge3$ the centers converge to $\alpha_k$, and $e^{-2}/16\le\alpha_k\le2^k+1$. The number $\alpha_k$ is the positive finite threshold in the main theorem: for every fixed real $c$ with $0\le c<\alpha_k$, a uniformly random formula of $\lfloor cn\rfloor$ proper $k$-clauses on $n$ variables is satisfiable with probability tending to $1$, and for every fixed $c>\alpha_k$ this probability tends to $0$. Nothing is asserted at $c=\alpha_k$.
--
--   **Formalization Note** `limitingCenter k` is `Filter.limsup (fun n => center n k) Filter.atTop` in $\mathbb{R}$. This is the genuine limit superior here because the centers are bounded (between $0$ and $2^{k+1}$); for an unbounded sequence Lean's real `limsup` would return a junk value.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/Probability/RandomSAT/Main.lean

-- Generated from openai/math@1581d4c lean/OAI/Probability/RandomSAT/Main.lean by skeleton subtraction
-- (upload_full_project.md Phase 3): Definitions bundle for the FixedClauseThreshold mission closure.
-- Kept: reachable definitions/instances and the theorems their bodies or the node statements cite.
-- Project imports rewritten to platform modules; otherwise byte-identical to the source.
import Mathlib
import Definitions.hex_01.hex_93.Def_FixedClauseThreshold
import Definitions.hex_54.hex_27.Def_OAI_Probability_RandomSAT_Clauses
import Definitions.hex_85.hex_0e.Def_OAI_Probability_RandomSAT_Replacement
import Definitions.hex_ad.hex_bb.Def_OAI_Probability_RandomSAT_FiniteMean
import Definitions.hex_c6.hex_b2.Def_OAI_Probability_RandomSAT_ClauseProcess
import Definitions.hex_9b.hex_ae.Def_OAI_Probability_RandomSAT_Binomial
import Definitions.hex_5a.hex_99.Def_OAI_Probability_RandomSAT_Forcing
import Definitions.hex_d6.hex_c0.Def_OAI_Probability_RandomSAT_Variance
import Definitions.hex_c6.hex_3a.Def_OAI_Probability_RandomSAT_Concentration
import Definitions.hex_8a.hex_fa.Def_OAI_Probability_RandomSAT_CenterBounds
import Definitions.hex_bf.hex_1c.Def_OAI_Probability_RandomSAT_Interpolation
import Definitions.hex_2f.hex_45.Def_OAI_Probability_RandomSAT_Transfer
import Definitions.hex_4f.hex_8c.Def_OAI_Probability_RandomSAT_CenterComparison
import Definitions.hex_fe.hex_bb.Def_OAI_Probability_RandomSAT_Convergence

namespace OAI

/-!
For every fixed clause size at least three, the proper-clause satisfiability
probability has a positive finite limiting threshold. No conclusion is asserted
at the critical density.
-/

namespace FixedClauseThreshold

open Finset

noncomputable section

attribute [local instance] Classical.propDecidable

def limitingCenter (k : ℕ) : ℝ := Filter.limsup (fun n : ℕ => center n k) Filter.atTop

end

end FixedClauseThreshold

end OAI


