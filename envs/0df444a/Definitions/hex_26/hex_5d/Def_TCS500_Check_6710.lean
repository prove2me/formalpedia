-- Prove2me | Definitions.hex_26.hex_5d.Def_TCS500_Check_6710
-- name    : TCS500_Check_6710
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:49:38.097935+00:00
-- url     : https://prove2.me/theorems/265d5923-9c0a-5d72-b0f5-b982a891fe30
-- title:
--   TCS-6710 · Fixed-player number-on-forehead disjointness exponent
-- statement:
--   For every fixed integer $k\ge2$, determine to absolute error at most $1/100$ the communication exponent
--
--   $$
--   x_{\mathrm{NOF}}(k)=\inf\{a\ge0:R(n,k)=O_k(n^a)\text{ as }n\to\infty\}.
--   $$
--
--    Here $R(n,k)$ is the minimum worst-case public-coin randomized communication for deciding whether $k$ subsets of $[n]$ have empty common intersection, with error at most $1/3$; player $i$ sees every set except the $i$-th. The full interactive broadcast model and asymptotic quantifiers are below.
--
--   ### Definitions and conventions
--
--   The universe $[n]$ is $\{1,\ldots,n\}$. Each $S_j$ is represented by its characteristic vector $x^{(j)}\in\{0,1\}^n$, where $x^{(j)}_t=1$ means $t\in S_j$. There is no restriction on set sizes, intersections, repeated sets, or the number of players relative to $n$. In particular, $k$ can exceed $n$. The predicate asks for an empty intersection of all sets, not pairwise disjointness. Equivalently, the complementary predicate asks whether some row of the $n$-by-$k$ incidence matrix is all ones; complementing the common output leaves the communication complexity unchanged.
--
--   All players know $n,k$, their labels and the protocol. Player $i$'s initial view is the ordered tuple $(x^{(1)},\ldots,x^{(i-1)},x^{(i+1)},\ldots,x^{(k)})$. No player initially sees its missing column. This is the number-on-forehead model; it is different from giving player $i$ only $S_i$.
--
--   A deterministic protocol is a finite binary tree. An internal node specifies which player broadcasts the next bit. That bit can be any function of that player's visible input and the preceding public transcript. The bit is written once on a blackboard and is seen by all players; broadcasting one bit costs one bit, not $k$ bits. Each leaf specifies a common output bit. The speaker and the decision to stop are determined by the public node, so they cannot transmit an uncharged input-dependent signal. The players may speak in any order prescribed by the tree and may return arbitrarily often; neither the number of rounds nor the number of messages is separately bounded.
--
--   A public-coin randomized protocol is a distribution over deterministic protocols, selected using shared randomness independent of the inputs. Its cost is the maximum depth of any tree in the support. This bound is over all inputs and all random outcomes, not an expectation. For every full input tuple, the probability that the common output equals $\operatorname{DISJ}_{n,k}$ must be at least $2/3$. No private communication, pre-shared secret or quantum resource is provided.
--
--   Local computation, storage and the complexity of the protocol description are free. Protocols may be chosen independently for each pair $(n,k)$; there is no uniform algorithm for generating them or local running-time requirement. The model therefore asks about communication alone.
--
--   Define $R(n,k)$ to be the least integer $d\ge0$ for which such a randomized protocol of cost at most $d$ exists. This set of costs is nonempty: one player can transmit a missing column to another, who can broadcast the answer, using at most $n+1$ bits. Both output values occur for every allowed $(n,k)$, so a zero-communication output independent of the input cannot attain error $1/3$ on all inputs. Thus $1\le R(n,k)\le n+1$.
--
--   For each fixed integer $k\ge2$, define
--
--   $$
--   x_{\mathrm{NOF}}(k)=\inf\{a\in\mathbb R_{\ge0}:\exists C>0\ \exists n_0\ge1\ \forall n\ge n_0,\ R(n,k)\le Cn^a\}.
--   $$
--
--    The constant and threshold may depend on $k$ and $a$. The elementary bounds above ensure $0\le x_{\mathrm{NOF}}(k)\le1$. The infimum need not be attained. The target does not require matching logarithmic factors, a uniform constant as $k$ grows with $n$, or a single protocol generator. Lower bounds must apply to all permitted randomized interactive protocols.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Uniform computation and bit cost](https://vaclavrozhon.github.io/atlas/definitions.html#bit-model), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply one explicitly described real-valued function $a$ on all integer player counts $k\ge2$. Prove in Lean that $|a(k)-x_{\mathrm{NOF}}(k)|\le1/100$ at every point of that domain. A pair of [certified bounding functions](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers) $L,U$ also qualifies if $L(k)\le x_{\mathrm{NOF}}(k)\le U(k)$ and $U(k)-L(k)\le1/50$ everywhere, with $a=(L+U)/2$. At each fixed player count use the specified public-coin, worst-case communication measure.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `answer : ℕ → ℝ`. Import `Definitions.Def_TCS500_Check_6710` and use `TCS500_Check_6710 answer` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-6710, Fixed-player number-on-forehead disjointness exponent. https://vaclavrozhon.github.io/atlas/index.html#TCS-6710
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupC/Games.lean
--   Reference: Communication Complexity (early author draft) Undated early draft; introduction, k-party Disjointness, printed/PDF p. 16 https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf

import Definitions.hex_36.hex_f5.Def_TCS500_C_Circuits

def TCS500_Check_6710 (answer : ℕ → ℝ) : Prop :=
  Atlas500.GroupC.TCS6710 answer


