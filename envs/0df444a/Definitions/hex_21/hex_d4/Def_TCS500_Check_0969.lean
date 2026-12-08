-- Prove2me | Definitions.hex_21.hex_d4.Def_TCS500_Check_0969
-- name    : TCS500_Check_0969
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:50:51.018479+00:00
-- url     : https://prove2.me/theorems/21d480d2-c60a-5929-b1ab-138c98446c2a
-- title:
--   TCS-0969 · One-pass memory for approximating the longest increasing subsequence
-- statement:
--   Determine, up to constant factors, the optimal randomized one-pass streaming space in bits for a factor-two estimate of the longest strictly increasing subsequence of a length-$n$ sequence over $\{1,\ldots,n\}$.
--
--   For every fixed input $x=(x_1,\ldots,x_n)\in\{1,\ldots,n\}^n$, let
--
--   $$
--   L(x)=\max\{r:\exists\,1\le i_1<\cdots<i_r\le n,\ x_{i_1}<\cdots<x_{i_r}\}.
--   $$
--
--   An admissible algorithm reads $x_1,\ldots,x_n$ once in this order and, after the final item, outputs an integer $\widehat L$ such that
--
--   $$
--   \Pr\bigl[L(x)/2\le\widehat L\le L(x)\bigr]\ge2/3.
--   $$
--
--   Find an explicit asymptotic function $f(n)$ admitting a uniform algorithm with $O(f(n))$ worst-case bit space and a matching $\Omega(f(n))$ lower bound for every admissible randomized algorithm. Logarithmic factors are part of the requested answer.
--
--   ### Definitions and conventions
--
--   The stream length $n\ge1$ is known before the stream begins. The input contains exactly $n$ integers, each in the ordered alphabet $\{1,\ldots,n\}$, represented in binary. Repetitions are allowed: the input is an arbitrary sequence and need not be a permutation. The asymptotic parameter is the number of items $n$, whereas memory is measured in bits, not in stored items or machine words. An explicit input list occupies $O(n\log(n+2))$ bits.
--
--   An increasing subsequence retains selected positions in their original order; the positions need not be consecutive. Both inequalities in its definition are strict. In particular, repeated equal values cannot both appear in such a subsequence. The strictly decreasing sequence has LIS length one, while $(1,2,\ldots,n)$ has LIS length $n$. The problem asks only for the length estimate. It does not require the positions or values of a witnessing subsequence.
--
--   A single pass gives sequential access to the items from first to last, with no rewind, rereading, permutation of the stream or random-access queries to earlier positions. The algorithm may retain information about previous items only in its working memory. Its output appears after the whole sequence has been processed. It need not approximate the LIS of every prefix or issue intermediate answers.
--
--   For each fixed valid sequence, the probability is taken over independent fair random bits used by the algorithm. The entire input is fixed independently of those bits. The guarantee is required separately for every sequence, including sequences with short LIS; there is no promise that the LIS contains a constant fraction of the input. The algorithm may fail on at most one third of its random executions for a particular sequence. No distribution on input sequences is imposed.
--
--   The output convention is an underestimate within a factor two, as in the later paper's multiplicative approximation definition. On successful executions it lies in $[L(x)/2,L(x)]$. This is not the wider interval $[L(x)/2,2L(x)]$. The output can be an integer: rounding up a real output in the chosen interval preserves both bounds because $L(x)$ is an integer. No additive error is allowed.
--
--   Use one finite uniform streaming program at all lengths. Its persistent state and temporary working storage are measured in bits; stored input values, counters, indices, retained random choices and output preparation all count. There is no external scratch storage, reusable random tape containing uncharged information, advice string or oracle. The stream itself is read-only sequential input. Fresh random bits may be consumed during computation; information about past bits can be reused only if it was retained within the counted memory.
--
--   Space is the maximum number of working bits used at any time, over every valid input of length $n$ and every random execution, including executions whose final answer is inaccurate. Call this quantity $s_A(n)$ for algorithm $A$. It is not expected space. The algorithm must terminate after processing its input, but the target imposes no separate update-time or total-time bound. Unlimited local computation does not permit additional storage or another pass. Knowing $n$ does not provide the input's LIS length or any statistic of the sequence.
--
--   The requested optimum means matching asymptotic upper and lower bounds in this model. There must be one admissible algorithm $A_*$, a constant $C>0$ and a threshold $n_0$ with $s_{A_*}(n)\le C f(n)$ for all $n\ge n_0$. For every admissible randomized algorithm $A$, there must be constants $c_A>0,n_A$ with $s_A(n)\ge c_A f(n)$ for all $n\ge n_A$. The constants are independent of the input and its random bits. The answer must state $f$ explicitly and establish both directions; merely defining $f$ to be the unknown optimum is not an answer.
--
--   All factors growing with $n$, including $\log n$, iterated logarithms or a slowly growing multiplier, must be retained. Determining only an exponent in $n$, or proving bounds that match only after hiding logarithmic factors, does not meet the selected precision. No numerical additive tolerance applies to an asymptotic space bound.
--
--   The white-box adversarial model is different: its input generator may inspect the algorithm's previous random choices and internal memory before selecting the next item. A lower bound against algorithms required to survive that stronger input generator need not hold when the sequence is fixed beforehand. Deterministic algorithms, multiple-pass algorithms, algorithms with reordered access and additive approximations are also separately specified variants. The original source mentions both one and constantly many passes; the formulation uses exactly one pass and the alphabet $\{1,\ldots,n\}$.
--
--   Shared definitions for this card include [Streaming passes and memory](https://vaclavrozhon.github.io/atlas/definitions.html#streaming), [BPP, RP and randomized guarantees](https://vaclavrozhon.github.io/atlas/definitions.html#randomization), [L, NL and PSPACE](https://vaclavrozhon.github.io/atlas/definitions.html#space), [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics).
--
--   ### Answer criterion
--
--   Give an explicit function $f(n)$ and complete Lean-checked proofs of the matching uniform upper and randomized lower space bounds defined above. The algorithm must meet the factor-two interval and success probability on every fixed input, using one pass and counted worst-case bit space. The lower bound must apply to randomized algorithms in this same fixed-input model and alphabet, not only to deterministic or white-box adversarial algorithms. A single improved bound without a matching other direction, an additive approximation, an algorithm for a larger approximation factor or bounds differing by a logarithmic factor do not complete the selected constant-factor determination.
--
--   Submit an independently described asymptotic function before supplying its upper- and lower-bound proofs. Values at finitely many input lengths may be chosen arbitrarily; both bounds refer to the same submitted function for all sufficiently large n.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `f : ℕ → ℝ`. Import `Definitions.Def_TCS500_Check_0969` and use `TCS500_Check_0969 f` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-0969, One-pass memory for approximating the longest increasing subsequence. https://vaclavrozhon.github.io/atlas/index.html#TCS-0969
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupA/Streams.lean
--   Reference: Problem 44: Approximating LIS Length in the Streaming Model Bertinoro 2011; revision 655, last modified 7 March 2013. Factor-two randomized space question, mentioning one pass and constant passes separately. https://sublinear.info/index.php?title=Open_Problems:44

import Definitions.hex_5e.hex_8f.Def_TCS500_A_Streams

def TCS500_Check_0969 (f : ℕ → ℝ) : Prop :=
  AtlasA.Stream.TCS0969 f


