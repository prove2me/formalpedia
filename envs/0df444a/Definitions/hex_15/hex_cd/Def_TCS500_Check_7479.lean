-- Prove2me | Definitions.hex_15.hex_cd.Def_TCS500_Check_7479
-- name    : TCS500_Check_7479
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:47.74716+00:00
-- url     : https://prove2.me/theorems/15cd6f92-c6a0-5a92-b94f-4fbf48613877
-- title:
--   TCS-7479 · Optimal prophet-secretary constant
-- statement:
--   Determine the optimal prophet-secretary constant $\alpha_{\mathrm{PS}}$ for independent nonnegative values arriving in a uniformly random order, with each value’s identity revealed on arrival.
--
--   ### Definitions and conventions
--
--   For $n\ge1$, let $X_1,\ldots,X_n$ be independent nonnegative real random variables with known Borel laws and $0<\mathbb E[\max_i X_i]<\infty$. An independent uniform permutation reveals the pairs $(i,X_i)$ sequentially. A policy knows $n$ and all the laws. It may accept one value irrevocably, receiving zero if it accepts none. Choices must be measurable functions of the observed history and independent private randomness. Computation is unrestricted, and the laws may have atoms.
--
--   For an instance $I$, write $v(I)$ for the supremum expected reward over these policies. Then $\alpha_{\mathrm{PS}}=\inf_I v(I)/\mathbb E[\max_i X_i]$, over all permitted $n$ and laws. The supremum need not be attained.
--
--   Shared definitions for this card include [Online cost and competitive ratio](https://vaclavrozhon.github.io/atlas/definitions.html#online), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply a real number a and a complete Lean-checked proof that its absolute distance from the defined optimal ratio is at most 1/100. Certified upper and lower bounds with gap at most 1/50 qualify via their midpoint. To certify a lower endpoint $L$, for every instance and every $\eta>0$ show that an allowed policy achieves expected reward at least $(L-\eta)\mathbb E[\max_i X_i]$. To certify an upper endpoint $U$, for every $\eta>0$ show that some instance limits every allowed policy to expected reward at most $(U+\eta)\mathbb E[\max_i X_i]$. Each policy may use the known laws.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `a : ℝ`. Import `Definitions.Def_TCS500_Check_7479` and use `TCS500_Check_7479 a` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7479, Optimal prophet-secretary constant. https://vaclavrozhon.github.io/atlas/index.html#TCS-7479
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Continuous.lean
--   Reference: Prophet Secretary and Matching: the Significance of the Largest Item Abstract and single-item prophet-secretary model. https://arxiv.org/abs/2411.01191

import Definitions.hex_f9.hex_6c.Def_TCS500_C_Word

def TCS500_Check_7479 (a : ℝ) : Prop :=
  Atlas500.GroupC.TCS7479 a


