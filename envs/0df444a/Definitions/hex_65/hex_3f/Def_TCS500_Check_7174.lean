-- Prove2me | Definitions.hex_65.hex_3f.Def_TCS500_Check_7174
-- name    : TCS500_Check_7174
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:44:26.335253+00:00
-- url     : https://prove2.me/theorems/653f6637-4eaa-540f-aa0b-36a8d3afb02d
-- title:
--   TCS-7174 · Logarithmic exponent of integer multiplication
-- statement:
--   For a uniform deterministic multitape Turing machine $M$ that exactly multiplies every pair of $n$-bit nonnegative binary integers, let $t_M(n)$ be its worst-case transition count. Determine to absolute error at most $1/100$ the logarithmic-overhead exponent
--
--   $$
--
--   \alpha_{\mathrm{mult}}=\inf\left\{a\in\mathbb R_{\ge0}:\exists M\ \exists C>0\ \exists n_0\in\mathbb N_{\ge1}\ \forall n\ge n_0,\quad t_M(n)\le Cn\bigl(\log_2(n+2)\bigr)^a\right\}.
--
--   $$
--
--   The machine model and quantifiers are specified below. The linear factor $n$ accounts for the bit scale of the input and output; the requested number describes the power of the logarithmic overhead. The output is the exact product, explicitly written in $2n$ bits. The exponent lies in $[0,1]$; attaining its infimum is not required.
--
--   ### Definitions and conventions
--
--   For every integer $n\ge 1$ the input consists of two length-n binary strings encoding integers a,b with $0\le a,b<2^{n}$; leading zeroes are allowed. The required output is the ordinary binary representation of ab, padded to length 2n. The machine has a fixed finite program, a fixed finite tape alphabet, and a fixed finite number of one-dimensional tapes with one head per tape. Each input string occupies its own read-only tape between a left and a right marker. The heads start on the left markers. The other tapes start blank, and the output must be written explicitly on a designated output tape. In one transition the machine reads and writes at most one cell per tape and moves each head by at most one cell. The cost is the number of transitions, including access, data movement and output. The same machine must halt correctly for every n and every input pair; its tape count and alphabet cannot grow with n. For a fixed correct machine M, let $t_{M}(n)$ be its maximum running time over the $2^{2n}$ pairs of n-bit strings. Bounds concern these fixed-machine functions as n tends to infinity. A fresh hardcoded machine for each n is not allowed. No random access, unit-cost arithmetic on arbitrarily long integers, advice, oracle or quantum operations are part of the model. Changing the padded output convention to ordinary unpadded binary changes the cost by only $O(n)$.
--
--   The infimum ranges over logarithmic powers attainable as upper bounds by correct machines in this model. For each candidate exponent $a$, the machine $M$, multiplicative constant $C$ and threshold $n_0$ may depend on $a$, but not on the input length or input values. One fixed machine must meet each asserted bound at every sufficiently large length and remain correct at all lengths. It is not permissible to minimize separately over a different hardcoded program for each $n$.
--
--   The explicit output requires $\Omega(n)$ transitions. The known $O(n\log n)$ algorithm makes the defining set nonempty and gives $0\le\alpha_{\mathrm{mult}}\le1$. This definition neither assumes an ordinary growth limit nor requires one machine to attain the infimum. Exponent zero does not by itself assert a linear-time algorithm: it allows separate upper bounds with arbitrarily small positive powers of $\log n$. Multiplicative constants and iterated-logarithmic factors are not part of the requested numerical accuracy.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Uniform computation and bit cost](https://vaclavrozhon.github.io/atlas/definitions.html#bit-model), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply an unambiguously specified real number $b$ and a complete, mathematically correct Lean-checked proof that $|b-\alpha_{\mathrm{mult}}|\le1/100$, in the stated uniform deterministic multitape model. A certified enclosing interval of width at most $1/50$ qualifies via its midpoint; both endpoints must be justified. An exact value also qualifies. Upper bounds must respect the order of quantifiers: each machine is fixed across all input lengths. A lower bound must cover every correct machine in the model. A lower bound on the infimum does not require an attained optimal time or an eventual matching lower bound at every input length. The answer concerns the logarithmic exponent after the linear factor $n$, not a polynomial exponent of $n$, a matching full running-time function, or a rounded estimate without a proved error bound.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `q : ℝ`. Import `Definitions.Def_TCS500_Check_7174` and use `TCS500_Check_7174 q` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-7174, Logarithmic exponent of integer multiplication. https://vaclavrozhon.github.io/atlas/index.html#TCS-7174
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupD/Arithmetic.lean
--   Reference: Integer multiplication in time \(O(n \log  n)\) Annals of Mathematics 193(2), pp. 563–617, 2021. Official publisher abstract specifies binary integers, O(n log n) bit operations and the multitape Turing model. The full paper was not fetched; the 2025 paper by the same authors independently states this bound. https://doi.org/10.4007/annals.2021.193.2.4

import Definitions.hex_72.hex_be.Def_TCS500_D_Foundations

def TCS500_Check_7174 (q : ℝ) : Prop :=
  TCS500.Full.D.intMulRate q


