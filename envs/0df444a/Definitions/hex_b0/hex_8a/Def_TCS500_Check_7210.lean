-- Prove2me | Definitions.hex_b0.hex_8a.Def_TCS500_Check_7210
-- name    : TCS500_Check_7210
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:30.880894+00:00
-- url     : https://prove2.me/theorems/b08a3ebb-d462-50d9-be90-d12c0aaa1ae0
-- title:
--   TCS-7210 · Capacity of the general two-user interference channel
-- statement:
--   Determine
--
--   $$
--   F_{\mathrm{IC}}(W,\lambda)=\sup_{(R_1,R_2)\in\mathcal C_{\mathrm{IC}}(W)}\bigl(\lambda R_1+(1-\lambda)R_2\bigr)
--   $$
--
--    for every finite-alphabet discrete memoryless two-user interference channel $W$ and every $\lambda\in[0,1]$, with independent private messages and no feedback.
--
--   ### Definitions and conventions
--
--   A channel has nonempty finite alphabets $\mathcal X_1,\mathcal X_2,\mathcal Y_1,\mathcal Y_2$ and arbitrary real probabilities $W(y_1,y_2\mid x_1,x_2)\ge0$, summing to one over outputs for each input pair. Conditional on input sequences, an $n$-use output sequence has law $\prod_{t=1}^n W(y_{1,t},y_{2,t}\mid x_{1,t},x_{2,t})$. Messages $M_1,M_2$ are independent and uniform on $[K_{1,n}]$ and $[K_{2,n}]$, where $[K]=\{1,\ldots,K\}$ and message counts are positive integers. Encoder $i$ is a deterministic map $[K_{i,n}]\to\mathcal X_i^n$; its decoder is a deterministic map $\mathcal Y_i^n\to[K_{i,n}]$. Error means at least one incorrectly decoded message, averaged over both messages and channel randomness. A pair $(R_1,R_2)\in\mathbb R_{\ge0}^2$ is achievable if there are codes with block lengths $n_j\to\infty$, error tending to zero, and $\liminf_{j\to\infty}n_j^{-1}\log_2K_{i,n_j}\ge R_i$ for both users. The capacity region $\mathcal C_{\mathrm{IC}}(W)$ is the closure of these achievable pairs. The channel and both codebooks are known to all terminals. There is no common message, feedback, terminal cooperation, input cost or computational bound. Predetermined time sharing is allowed. The region is compact, convex and downward closed, so all its nonnegative upper supporting values determine it. The function is measured in weighted bits per joint channel use. Channel laws and weights are mathematical real objects; no finite-precision input or algorithmic evaluation model is imposed.
--
--   Shared definitions for this card include [How to read the shared definitions](https://vaclavrozhon.github.io/atlas/definitions.html#conventions), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply an unambiguous real-valued function $g(W,\lambda)$ on the entire stated domain and a Lean proof of $|g(W,\lambda)-F_{\mathrm{IC}}(W,\lambda)|\le1/100$ for every channel and weight. The proof must control both sides of the error; exact determination also qualifies. The guarantee concerns the support value in bits per joint use, with the coding model unchanged. Sample values, a plot or a restatement of the defining optimization or limit are insufficient. No prescribed formula syntax or polynomial evaluation-time bound is required.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `g : TCS500.Full.D.Interference`. Import `Definitions.Def_TCS500_Check_7210` and use `TCS500_Check_7210 g` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7210, Capacity of the general two-user interference channel. https://vaclavrozhon.github.io/atlas/index.html#TCS-7210
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Information.lean
--   Reference: A New Achievable Rate Region for the Interference Channel Inner bound for the discrete memoryless interference channel; not a general matching capacity theorem. https://doi.org/10.1109/TIT.1981.1056307

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

def TCS500_Check_7210 (g : TCS500.Full.D.Interference) : Prop :=
  TCS500.Full.D.interferenceCapacity g


