-- Prove2me | Definitions.hex_3c.hex_97.Def_TCS500_Check_6665
-- name    : TCS500_Check_6665
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:53:34.76849+00:00
-- url     : https://prove2.me/theorems/3c97ed82-44d2-552f-890f-449a21557f3f
-- title:
--   TCS-6665 · Capacity of the general broadcast channel
-- statement:
--   Determine the function
--
--   $$
--   F(W,\lambda)=\sup_{(R_{1},R_{2})\in C(W)}\bigl(\lambda R_{1}+(1-\lambda)R_{2}\bigr)
--   $$
--
--   for every finite discrete memoryless broadcast channel $W$ with a rational transition table and every $\lambda\in\mathbb{Q}\cap[0,1]$. Here $C(W)$ is the capacity region for two independent private messages, deterministic codes, vanishing joint average decoding error, and no feedback, as defined below. The required accuracy is absolute $1/100$ bit per channel use throughout this entire domain.
--
--   ### Definitions and conventions
--
--   For a positive integer $m$, write $[m]=\{0,\ldots,m-1\}$. The domain contains all positive integers $a,b,c$, alphabets $\mathcal X=[a]$, $\mathcal Y=[b]$, $\mathcal Z=[c]$, and arrays $W(y,z\mid x)\in\mathbb Q_{\ge0}$ such that $\sum_{y\in\mathcal Y,z\in\mathcal Z}W(y,z\mid x)=1$ for every $x$. Alphabet sizes are unbounded, and zero transition probabilities are allowed. There is no conditional-independence requirement on the two outputs in a single use. For each block length $n\ge1$, the channel law is
--
--   $$
--   \Pr(Y^{n}=y^{n},Z^{n}=z^{n}\mid X^{n}=x^{n})=\prod_{t=1}^{n}W(y_{t},z_{t}\mid x_{t}).
--   $$
--
--   The table specifies the whole channel; it has no additional state or memory.
--
--   An $(n,K_{1},K_{2})$ code, with positive integer message sizes, consists of maps $f:[K_{1}]\times[K_{2}]\to\mathcal X^{n}$, $d_{1}:\mathcal Y^{n}\to[K_{1}]$, and $d_{2}:\mathcal Z^{n}\to[K_{2}]$. The messages $M_{1},M_{2}$ are independent and uniform, the encoder transmits $f(M_{1},M_{2})$, and the receivers output $d_{1}(Y^{n})$ and $d_{2}(Z^{n})$. Its joint average error is
--
--   $$
--   P_{e}=\Pr\bigl[d_{1}(Y^{n})\ne M_{1}\ \text{or}\ d_{2}(Z^{n})\ne M_{2}\bigr],
--   $$
--
--   where the probability averages over both messages and the specified channel randomness. No worst-case-over-messages error requirement is imposed. The encoder knows both messages; each decoder observes only its own output block. There is no common message, feedback, receiver communication, shared randomness, secrecy condition, or input-cost constraint. Codes are arbitrary deterministic maps with no uniform construction or complexity bound. Dependence among the transmitted symbols and deterministic time sharing are allowed.
--
--   All logarithms defining rates have base two; rates and the target function are measured in bits per channel use. A pair $(R_{1},R_{2})\in\mathbb R_{\ge0}^{2}$ is achievable if there is a sequence of such codes, indexed by $j\ge1$, with $n_{j}\to\infty$, $P_{e,j}\to0$, and $\liminf_{j\to\infty}\log_{2}(K_{i,j})/n_{j}\ge R_{i}$ for both $i=1,2$. Define $C(W)$ as the Euclidean closure of the achievable pairs. It is a nonempty compact convex downward-closed subset of $[0,\log_{2}b]\times[0,\log_{2}c]$; these properties and the endpoint weights make $F$ a finite real function, including when an alphabet has size one. A supremum in the definition does not require a finite code attaining a boundary rate. Its exact values at all rational weights determine the closed region; the benchmark below requires only their stated approximation.
--
--   If an answer is given as an algorithm, its finite input is the three alphabet sizes followed by the full table in lexicographic order and the weight, with integers in binary and rational numbers as reduced numerator/positive-denominator pairs separated by delimiters. All valid inputs in this encoding are included. No time bound or fixed grammar for a mathematical answer is imposed.
--
--   Shared definitions for this card include [How to read the shared definitions](https://vaclavrozhon.github.io/atlas/definitions.html#conventions), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply one unambiguous real-valued function $g$ on the entire domain above and a complete, mathematically correct proof checked in Lean that
--
--   $$
--   \forall W\ \forall\lambda\in\mathbb Q\cap[0,1],\qquad |g(W,\lambda)-F(W,\lambda)|\le\frac1{100}.
--   $$
--
--   The proof must match the code model, average error, limiting convention, units, and unbounded range of alphabet sizes. It must justify both sides of the error guarantee against the operational capacity definition. Certified bounds $L(W,\lambda)\le F(W,\lambda)\le U(W,\lambda)$ with $U-L\le1/50$ qualify through their midpoint. An exact determination also qualifies. Any submitted evaluation algorithm must terminate for every valid input and certify its returned value; a mathematical expression is not required to have a prescribed computational complexity. Sampled agreement, an uncertified numerical optimizer, a one-sided achievable or converse bound, and a renaming of the defining supremum or an unevaluated limiting characterization do not suffice. Resolving whether one particular inner bound is exact is not by itself the requested function, and an impossibility result for a different evaluation task does not replace this answer.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `g : TCS500.Full.D.Broadcast`. Import `Definitions.Def_TCS500_Check_6665` and use `TCS500_Check_6665 g` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6665, Capacity of the general broadcast channel. https://vaclavrozhon.github.io/atlas/index.html#TCS-6665
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Information.lean
--   Reference: A Coding Theorem for the Discrete Memoryless Broadcast Channel IEEE Transactions on Information Theory 25(3):306–311; §§I–II, pp. 306–307, private-message code and per-receiver average-error definitions https://www.seas.ucla.edu/csl/files/temp/DBCAchievability.pdf

import Definitions.hex_be.hex_0b.Def_TCS500_D_Interaction

def TCS500_Check_6665 (g : TCS500.Full.D.Broadcast) : Prop :=
  TCS500.Full.D.broadcastCapacity g


