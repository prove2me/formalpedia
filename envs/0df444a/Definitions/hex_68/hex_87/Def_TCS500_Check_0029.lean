-- Prove2me | Definitions.hex_68.hex_87.Def_TCS500_Check_0029
-- name    : TCS500_Check_0029
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:54:17.025651+00:00
-- url     : https://prove2.me/theorems/6887ec49-1300-5d81-8593-fddb1bd380f4
-- title:
--   TCS-0029 · Maximum randomized-versus-quantum gap for total functions
-- statement:
--   Determine the optimal polynomial separation exponent
--
--   $$
--   \alpha_{\mathrm{RQ}}=\inf\bigl\{a\ge0:\exists C>0\ \forall n\ge1\ \forall\text{ nonconstant }f:\{0,1\}^n\to\{0,1\},\ R(f)\le C\,Q(f)^a\bigr\}.
--   $$
--
--    Here $R(f)$ and $Q(f)$ are randomized and quantum bit-query complexities with worst-case error at most $1/3$. The constant $C$ must be independent of both $n$ and $f$. The known range is $3\le\alpha_{\mathrm{RQ}}\le4$. This card makes the source's maximum-gap question precise at the level of its polynomial exponent; logarithmic factors are not part of this numerical target.
--
--   ### Definitions and conventions
--
--   A total Boolean function assigns one output bit to every length-$n$ bit string, with no promise restricting the inputs. Nonconstant means that both output values occur. A deterministic decision tree adaptively chooses an input coordinate, receives its bit, and ultimately outputs a bit. Its depth is the maximum number of queries on a root-to-leaf path. A randomized query algorithm is a probability distribution over deterministic trees of depth at most $T$. It must output $f(x)$ with probability at least $2/3$ for each fixed input $x$. The least possible $T$ is $R(f)$; unlimited computation and storage between queries are free.
--
--   For an input $x\in\{0,1\}^n$, a quantum bit query is the unitary $O_x|i,b,z\rangle=|i,b\mathbin{\oplus}x_i,z\rangle$, where $i\in\{0,\ldots,n\}$, $b\in\{0,1\}$, $z$ is a work register, $\oplus$ denotes addition modulo two, and the dummy coordinate has $x_0=0$. A $T$-query algorithm starts in a fixed state, alternates at most $T$ calls to this oracle with input-independent unitary operations on a finite-dimensional workspace, and finally measures a designated output bit. Arbitrary finite workspace and unitary matrices are allowed. Only oracle calls are charged; all other computation is free. Intermediate measurements and classical random choices can equivalently be included by storing their outcomes coherently. Algorithms may depend on the function and input length, but their operations cannot depend on the unknown input except through oracle calls. No uniform circuit-generation or time bound is imposed. Write $Q(f)$ for the least integer $T$ that achieves error at most $1/3$ on every input in the domain of $f$. The query bound is a worst-case bound, not an expected number of calls.
--
--   Both complexities are positive integers for nonconstant functions and at most $n$. The infimum takes all real nonnegative exponents with a universal multiplicative bound. An exponent at the infimum need not itself admit such a bound: logarithmic factors may prevent attainment. Removing constant functions avoids zero-complexity conventions. The approximation tolerance for $\alpha_{\mathrm{RQ}}$ concerns the exponent itself, not a relative approximation to a query count.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Certified numerical answers and infimum exponents](https://vaclavrozhon.github.io/atlas/definitions.html#numerical-answers).
--
--   ### Answer criterion
--
--   Supply a real number $a_*$ and a complete mathematically correct Lean-checked proof that $|a_*-\alpha_{\mathrm{RQ}}|\le1/100$. A certified interval of width at most $1/50$ suffices via its midpoint. It must control the universal upper bound and the existence of sufficiently large separations to certify this accuracy; merely improving one currently known bound does not suffice. The benchmark does not require resolving logarithmic factors or proving that the infimum exponent is attained.
--
--   ### Using the answer checker
--
--   Specify your candidate separately and follow the mathematical answer criterion above. The Lean argument is `guess : ℝ`. Import `Definitions.Def_TCS500_Check_0029` and use `TCS500_Check_0029 guess` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-0029, Maximum randomized-versus-quantum gap for total functions. https://vaclavrozhon.github.io/atlas/index.html#TCS-0029
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/Query.lean
--   Reference: Open Problems Related to Quantum Query Complexity Section 4, Problem 4 asks for the maximum randomized-versus-quantum separation for total Boolean functions. https://www.scottaaronson.com/papers/open.pdf

import Definitions.hex_a5.hex_52.Def_TCS500_B_Query

def TCS500_Check_0029 (guess : ℝ) : Prop :=
  Atlas500.B.tcs0029 guess


