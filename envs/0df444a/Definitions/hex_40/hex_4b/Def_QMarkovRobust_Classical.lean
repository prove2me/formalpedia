-- Prove2me | Definitions.hex_40.hex_4b.Def_QMarkovRobust_Classical
-- name    : QMarkovRobust_Classical
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:32:54.551635+00:00
-- url     : https://prove2.me/theorems/404bac73-1597-5f25-b549-df44d511e489
-- title:
--   Classical Markov chains $X\to Y\to Z$, the minimiser $P_YP_{X|Y}P_{Z|Y}$, KL divergence and $I(X:Z|Y)$ in bits (Section II)
-- statement:
--   Joint distributions of $X,Y,Z$ on finite alphabets are functions $P:X\times Y\times Z\to\mathbb R$; a **distribution** is nonnegative with total mass $1$. The marginals are $P_{XY}$, $P_{YZ}$, $P_Y$.
--
--   - **Markov chain** $X\to Y\to Z$ (Eqs. (7), (13)): $Q=Q_YQ_{X|Y}Q_{Z|Y}$, written without conditionals as $Q(x,y,z)Q_Y(y)=Q_{XY}(x,y)Q_{YZ}(y,z)$ for all $x,y,z$.
--   - **The chain $Q^\star=P_YP_{X|Y}P_{Z|Y}$**: $Q^\star(x,y,z)=P_{XY}(x,y)P_{YZ}(y,z)/P_Y(y)$, and $0$ when $P_Y(y)=0$.
--   - **KL divergence** in bits: $D(P\|Q)=\sum P\log(P/Q)$, and $+\infty$ unless $Q_i=0\Rightarrow P_i=0$.
--   - **Conditional mutual information** (Eq. (8)): $I(X:Z|Y)=\sum P(x,y,z)\log\frac{P(x,y,z)P_Y(y)}{P_{XY}(x,y)P_{YZ}(y,z)}$, which is $\sum P\log\frac{P_{XZ|Y}}{P_{X|Y}P_{Z|Y}}$.
--
--   All use $0\log0=0$.
--
--   **Formalization Note.** The multiplicative Markov condition is equivalent to (13) for distributions: both sides vanish when $Q_Y(y)=0$, and otherwise dividing by $Q_Y(y)^2$ gives (13). A term with $P(x,y,z)=0$ of $I$ or $D$ is $0$. Where $P(x,y,z)>0$ every marginal is positive, so no division by zero enters.
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Section II, pp. 3-4, Eqs. (6)-(13)

import Mathlib

/-!
# Classical Markov chains, conditional mutual information and relative entropy (Section II)

Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Section II, pp. 3-4. Logarithms are binary
(PDF p. 1) and `0 log 0 = 0` (PDF p. 3). A joint distribution of `X, Y, Z` on finite alphabets is a
function `P : X × Y × Z → ℝ`.
-/

noncomputable section

namespace QMarkovRobust

variable {X Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z]

/-- `P` is a probability distribution: nonnegative with total mass `1`. -/
def IsDist {ι : Type} [Fintype ι] (P : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ P i) ∧ ∑ i, P i = 1

/-- `P_XY(x, y) = Σ_z P(x, y, z)`. -/
def cmargXY (P : X × Y × Z → ℝ) (x : X) (y : Y) : ℝ := ∑ z, P (x, y, z)

/-- `P_YZ(y, z) = Σ_x P(x, y, z)`. -/
def cmargYZ (P : X × Y × Z → ℝ) (y : Y) (z : Z) : ℝ := ∑ x, P (x, y, z)

/-- `P_Y(y) = Σ_{x,z} P(x, y, z)`. -/
def cmargY (P : X × Y × Z → ℝ) (y : Y) : ℝ := ∑ x, ∑ z, P (x, y, z)

/-- **Markov chain `X → Y → Z`** (Eqs. (7), (13)): `Q = Q_Y Q_{X|Y} Q_{Z|Y}`, written without
conditionals as `Q(x,y,z) Q_Y(y) = Q_XY(x,y) Q_YZ(y,z)` for all `x, y, z` (both sides vanish when
`Q_Y(y) = 0`; otherwise divide by `Q_Y(y)²`). -/
def IsMarkovChain (Q : X × Y × Z → ℝ) : Prop :=
  ∀ x y z, Q (x, y, z) * cmargY Q y = cmargXY Q x y * cmargYZ Q y z

/-- The Markov chain `Q⋆ = P_Y P_{X|Y} P_{Z|Y}` of Eq. (12) (corrected, see Eq. (11)'s item):
`Q⋆(x,y,z) = P_XY(x,y) P_YZ(y,z) / P_Y(y)`, and `0` when `P_Y(y) = 0`. -/
def markovProj (P : X × Y × Z → ℝ) : X × Y × Z → ℝ :=
  fun w => if cmargY P w.2.1 = 0 then 0
    else cmargXY P w.1 w.2.1 * cmargYZ P w.2.1 w.2.2 / cmargY P w.2.1

/-- The classical relative entropy (Kullback-Leibler divergence) in bits,
`D(P‖Q) = Σ P log (P/Q)` (`0 log 0 = 0`), `+∞` unless `Q i = 0 → P i = 0`. Valued in `EReal`. -/
def klDiv2 {ι : Type} [Fintype ι] (P Q : ι → ℝ) : EReal :=
  haveI := Classical.propDecidable
  if ∀ i, Q i = 0 → P i = 0 then ((∑ i, P i * Real.logb 2 (P i / Q i) : ℝ) : EReal) else ⊤

/-- **Classical conditional mutual information, Eq. (8)**, in bits:
`I(X:Z|Y) = Σ P(x,y,z) log [P_{XZ|Y}(xz|y) / (P_{X|Y}(x|y) P_{Z|Y}(z|y))]
          = Σ P(x,y,z) log [P(x,y,z) P_Y(y) / (P_XY(x,y) P_YZ(y,z))]`,
with `0 log 0 = 0` (a term with `P(x,y,z) = 0` is `0`; when `P(x,y,z) > 0` all marginals are
positive). -/
def classicalCMI (P : X × Y × Z → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, P (x, y, z) *
    Real.logb 2 (P (x, y, z) * cmargY P y / (cmargXY P x y * cmargYZ P y z))

end QMarkovRobust


