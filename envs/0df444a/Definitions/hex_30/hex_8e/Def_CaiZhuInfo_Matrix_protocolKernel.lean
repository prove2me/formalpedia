-- Prove2me | Definitions.hex_30.hex_8e.Def_CaiZhuInfo_Matrix_protocolKernel
-- name    : CaiZhuInfo_Matrix_protocolKernel
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T00:53:07.679531+00:00
-- url     : https://prove2.me/theorems/308ebf9d-9e10-40ce-8291-013c5740f0b1
-- title:
--   Outcome kernel at a fixed public tape and finite information cost
-- statement:
--   Two auxiliary quantities used to compute the information cost of a protocol by first fixing its public randomness.
--
--   1. **Outcome kernel.** For a protocol $\Pi$ with public tape $R$ and private tapes $R_A,R_B$, inputs $(x,y)$ and a public tape value $r$, let
--   $$K_r(x,y,h)=\Pr_{R_A,R_B}\big[\text{the protocol tree, run on }(x,y,r,R_A,R_B),\text{ ends at the terminal history }h\big].$$
--   This is the conditional law of the (finite) terminal history $H$ given $X=x$, $Y=y$, $R=r$.
--
--   2. **Finite information cost.** For finite input sets $\mathcal X,\mathcal Y$, an input law $\mu$ on $\mathcal X\times\mathcal Y$ and a kernel $K(x,y,\cdot)$ on a finite set of outcomes,
--   $$\mathrm{fc}_\mu(K)=H(H\mid Y)+H(H\mid X)-2H(H\mid X,Y)=I(H;X\mid Y)+I(H;Y\mid X),$$
--   where $(X,Y)\sim\mu$ and $H\mid(X,Y)=(x,y)\sim K(x,y,\cdot)$; conditional entropies are averages of bit entropies of the conditional laws, and inputs of zero marginal mass contribute zero.
--
--   Conditioning on the public tape, the information cost $I(X;\Pi\mid Y)+I(Y;\Pi\mid X)$ of Cai–Zhu (1) is the average over $r$ of $\mathrm{fc}_\mu(K_r)$, because the public tape is independent of the inputs.
--
--   **Formalization Note.** `finiteCost` is written as $\sum_y \mu_Y(y)H(\cdot\mid y)+\sum_x\mu_X(x)H(\cdot\mid x)-2\sum_{x,y}\mu(x,y)H(K(x,y,\cdot))$, with the conditional laws given by explicit division by the marginal masses.
-- source:
--   Cai–Zhu, Information Complexity of Inner Product and Matrix Multiplication via Shannon-to-Min-Entropy Conversion, STOC 2027 submission #616, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/616.pdf, eq. (1) p.1 and Appendix E.1 (pp. 33–34)

import Mathlib
import Definitions.hex_7e.hex_b3.Def_CaiZhuInfo_Matrix_Protocol

open MeasureTheory
open scoped ENNReal

namespace CaiZhuInfo.Matrix
noncomputable section

namespace Protocol
variable {X Y Z : Type} (P : Protocol X Y Z)

/-- Conditional probability that the protocol ends at terminal history `h`, given the
inputs `(x, y)` and the public tape value `r`; both private tapes are integrated out. -/
def outcomeKernel (r : P.shared.Carrier) (x : X) (y : Y) (h : P.tree.Outcome) : ℝ :=
  ((P.privateA.law.prod P.privateB.law)
    {e | P.tree.executeOutcome (P.sendA x r e.1) (P.sendB y r e.2) [] = h}).toReal

end Protocol

/-- Finite information cost `I(H;X|Y) + I(H;Y|X)` of a finite variable `H` whose conditional
law given the inputs is `K x y`, under the input law `μ`; written as
`H(H|Y) + H(H|X) - 2 H(H|X,Y)`. Terms with zero marginal mass vanish. -/
def finiteCost {X Y H : Type} [Fintype X] [Fintype Y] [Fintype H]
    (μ : PMF (X × Y)) (K : X → Y → H → ℝ) : ℝ :=
  (∑ y, (∑ x, mass μ (x, y)) *
      FuchsVdGraaf.entropy (fun h => (∑ x, mass μ (x, y) * K x y h) / ∑ x, mass μ (x, y))) +
  (∑ x, (∑ y, mass μ (x, y)) *
      FuchsVdGraaf.entropy (fun h => (∑ y, mass μ (x, y) * K x y h) / ∑ y, mass μ (x, y))) -
  2 * ∑ x, ∑ y, mass μ (x, y) * FuchsVdGraaf.entropy (K x y)

end
end CaiZhuInfo.Matrix


