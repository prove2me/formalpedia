-- Prove2me | Definitions.hex_25.hex_cb.Def_TCS500_Check_5088
-- name    : TCS500_Check_5088
-- status  : Definition
-- author  : @vasek rozhon
-- created : 2026-12-08T04:51:54.369169+00:00
-- url     : https://prove2.me/theorems/25cbf5da-cb17-5001-b2ac-0e6b5eef3c6d
-- title:
--   TCS-5088 · Fully polynomial learning of halfspace intersections under Gaussian and uniform inputs
-- statement:
--   Resolve the following two distribution-specific questions, separately. For $D_n=\gamma_n=N(0,I_n)$ on $\mathbb R^n$, and for $D_n=U_n$, the uniform measure on $\{-1,+1\}^n$, does there exist a uniform randomized learner $A_D$ and constants $B_D,C_D\ge1$ such that, for all integers $n,k\ge1$, $t\ge3$, and all intersections $f$ of at most $k$ affine halfspaces, $A_D(n,k,t)$, using only independent examples $(x,f(x))$ with $x\sim D_n$, outputs a predictor $h$ satisfying
--
--   $$
--   \Pr\!\left[\Pr_{x\sim D_n}[h(x)\ne f(x)]\le\frac1t\right]\ge\frac23
--   $$
--
--    in total training, output-writing and evaluation cost at most $B_D(n+k+t)^{C_D}$? The Gaussian branch uses the explicit real-arithmetic convention below; the Boolean-cube branch uses bit computation. The learner may be improper. Both the number of halfspaces and inverse accuracy are variable parameters: a polynomial whose exponent depends on $k$ or $t$ does not answer either branch affirmatively. A full resolution reports an answer to each branch, rather than treating failure of one as a classification of both.
--
--   ### Definitions and conventions
--
--   An affine halfspace has Boolean value $+1$ when $\sum_{i=1}^n w_i x_i+b\ge0$, and value $-1$ otherwise, for arbitrary real $w_1,\ldots,w_n,b$. Its boundary is included in the positive side. An intersection has value $+1$ exactly when all its component inequalities hold; otherwise it has value $-1$. The intersection with no components is the constant positive function. All coefficients and the number of nonredundant inequalities are hidden; only the upper bound $k$ is supplied. No coefficient-size, margin, balance or homogeneity promise is added. On the cube, the function is simply the restriction of those inequalities to the finite domain; their real coefficients are not input strings whose sizes the learner must read.
--
--   $\gamma_n$ has independent standard normal coordinates, with joint density $(2\pi)^{-n/2}\exp(-\|x\|_2^2/2)$. Under $U_n$, each of the $2^n$ sign vectors has mass $2^{-n}$. The appropriate distribution is known to its learner, but the target is unknown. Each example is an independent draw with the exact noiseless target label. The learner cannot ask for labels at chosen points, inspect the target description, or query conditional distributions. The inner probability is disagreement on a fresh example; the outer probability includes training examples and the learner’s random coins. The error tolerance is $\varepsilon=1/t$, with integer $t$ supplied in unary together with $n,k$. These reciprocal tolerances define arbitrary requested accuracy up to a constant factor without introducing an uncounted rational encoding length. Confidence is fixed at $2/3$; neither branch promises perfect recovery of coefficients.
--
--   For the cube, $A_U$ is one probabilistic multitape Turing machine with a source of independent fair bits and an example tape. Writing a labeled example costs $n+1$ bit operations. The output is an ordinary finite acyclic Boolean circuit, using AND, OR and NOT gates and constants, evaluated on the input signs encoded as bits. Training, reading, output length, and worst-case output evaluation time are all counted. The polynomial bound must hold on every sample and coin history. The same program and constants must work for every $n,k,t,f$, with no advice depending on input length.
--
--   For the Gaussian branch, use one finite real-register program whose fixed constants are rational. Copying, addition, subtraction, multiplication, division with an explicit zero-denominator guard, comparison, branching, and generating a fair bit have unit cost; discrete control, register access and output writing are also charged. Loading one exact labeled Gaussian vector costs $n+1$ units. Integer control and the unary public parameters do not supply any infinite advice. There is no floor or digit extraction, optimization oracle, expectation oracle or oracle deciding general real-number properties. The output is a finite acyclic arithmetic-and-comparison circuit with constants computed during training and a total Boolean sign output. Every division must be guarded so evaluation is defined on every input. Its stored constants, instructions and worst-case evaluation operations are counted in the same polynomial bound; it requires no further target access. This permits any such efficiently evaluable predictor, including ones outside the intersection class. All these predictors are Borel measurable.
--
--   The real-arithmetic convention explicitly fills the source’s unspecified continuous-input cost interface. Exact Gaussian coordinates need not have finite binary representations, so this branch does not silently claim an equivalent finite-bit learning theorem. Conversely the discrete branch uses actual bit costs and Boolean outputs. A result stated in a different computational model must justify the transfer before it resolves the corresponding branch. Independent programs and constants for the two branches are allowed; each program must be uniform over its own parameters.
--
--   Shared definitions for this card include [Asymptotic bounds and quantifiers](https://vaclavrozhon.github.io/atlas/definitions.html#asymptotics), [Uniform computation and bit cost](https://vaclavrozhon.github.io/atlas/definitions.html#bit-model), [Boolean circuits and minimum circuit size](https://vaclavrozhon.github.io/atlas/definitions.html#boolean-circuits), [Learning error, examples and confidence](https://vaclavrozhon.github.io/atlas/definitions.html#learning).
--
--   ### Answer criterion
--
--   Give Lean proofs deciding the displayed uniform-existence proposition for each of $D=\gamma$ and $D=U$. A positive proof supplies one learner, universal polynomial constants, termination/resource bounds, a valid finite predictor and the learning guarantee for every parameter and target. A negative proof negates that full existence statement: for every candidate learner and polynomial constants, show a violating parameter/target or resource requirement. A conditional lower bound proves only the corresponding implication unless its assumption is also established. A restriction to statistical-query learners, proper hypotheses, fixed $k$, a positive margin or a different sample source does not by itself resolve these propositions. State the model transfer for any invoked bound. The answer is a pair of exact truth values; no numerical approximation or unspecified asymptotic exponent counts as a resolution.
--
--   ### Using the answer checker
--
--   Supply the two Boolean values in the indicated order. The Lean arguments are `gaussianAnswer : Bool`, `cubeAnswer : Bool`. Import `Definitions.Def_TCS500_Check_5088` and use `TCS500_Check_5088 gaussianAnswer cubeAnswer` with your actual answer in each argument position as the statement of a new theorem. Include the candidate's definition in a separately importable module if needed. A positive proof of that instantiated statement certifies the formal condition for the stated answer. Prove2Me accepts this proof on the candidate-specific theorem page. [Atlas answer submission instructions](https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/PLATFORM.md#admitting-a-proposed-answer)
-- source:
--   TCS-5088, Fully polynomial learning of halfspace intersections under Gaussian and uniform inputs. https://vaclavrozhon.github.io/atlas/index.html#TCS-5088
--   Lean: https://github.com/vaclavrozhon/atlas/blob/59bcdc22affdca1f5b84162a707ff9948f276023/Atlas500/GroupB/ExtendedArithmetic.lean
--   Reference: Learning Intersections of Two Margin Halfspaces under Factorizable Distributions COLT 2025, PMLR 291:1472–1530; §1.1, PDF p. 5, asks the Gaussian and uniform-Boolean-cube fully-polynomial question; the main theorem instead treats two margin halfspaces with factorizable inputs https://proceedings.mlr.press/v291/diakonikolas25a.html

import Definitions.hex_d0.hex_5e.Def_TCS500_B_Arithmetic

def TCS500_Check_5088 (gaussianAnswer : Bool) (cubeAnswer : Bool) : Prop :=
  Atlas500.B.Extended.halfspaceIntersections gaussianAnswer cubeAnswer


