-- Prove2me | Definitions.hex_bd.hex_1f.Def_ScreeningTollsDamages_IsBoundaryOf
-- name    : ScreeningTollsDamages_IsBoundaryOf
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:15.872901+00:00
-- url     : https://prove2.me/theorems/bd1fe932-a7f9-5536-be3e-666409c14be3
-- title:
--   Good-specific indirect utilities, participation cutoffs, boundaries and the extended boundary $\hat z$
-- statement:
--   $U_A(a) = \max\{0, \sup_{y(a',b') = A} (x(a',b')a - c(a',b'))\}$ and $U_B(b) = \max\{0, \sup_{y(a',b') = B} (x(a',b')b - c(a',b'))\}$ (reports in $[0,1]^2$); the participation cutoffs $\underline a = \sup\{a : U_A(a) = 0\}$, $\underline b = \sup\{b : U_B(b) = 0\}$ (Definition 1). A **boundary** is a strictly increasing continuous $z : [\underline a, \bar a] \to [\underline b, \bar b]$ with $z(\underline a) = \underline b$, $z(\bar a) = \bar b$, $\bar a \le 1$, $\bar b \le 1$ and at least one equality; it is the boundary of the mechanism if it starts at the mechanism's cutoffs and $U_A(a) = U_B(z(a))$ on $[\underline a, \bar a]$ (equations (1), (13)). The extended boundary $\hat z$ is $0$ below $\underline a$, $z$ on $[\underline a, \bar a]$ and $1$ above $\bar a$; $\hat z^{-1}(b) = \sup\{a \in [0,1] : \hat z(a) \le b\}$ is its generalized inverse.
--
--   **Formalization Note** The supremum of an empty set of options is read as $0$, so $U_A = 0$ when no report gets $A$, as in the source; for a well-formed mechanism the option values are bounded by $1$.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Section 5, pp. 10-11 (Definition 1, equation (1)); Section 6, pp. 21-22

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

namespace ScreeningTollsDamages

open Mechanism

/-- The **A-indirect utility** (arXiv:2508.04456v6, p. 10):
`U_A(a) = max{0, sup_{(a',b') : y(a',b') = A} (x(a', b')·a − c(a', b'))}`, the supremum over
reports in `[0, 1]²`. (The set is bounded above for a well-formed mechanism; when no report gets
`A` the supremum of the empty set is read as `0`, so `U_A = 0`, as in the source.) -/
noncomputable def indA (M : Mechanism) (a : ℝ) : ℝ :=
  max 0 (sSup ((fun q => M.qual q * a - M.toll q) '' {q | q ∈ typeSquare 1 ∧ M.good q = some Good.A}))

/-- The **B-indirect utility** `U_B(b) = max{0, sup_{y(a',b') = B} (x(a', b')·b − c(a', b'))}`
(p. 10). -/
noncomputable def indB (M : Mechanism) (b : ℝ) : ℝ :=
  max 0 (sSup ((fun q => M.qual q * b - M.toll q) '' {q | q ∈ typeSquare 1 ∧ M.good q = some Good.B}))

/-- The **participation cutoff** `a̲ = sup{a ∈ [0, 1] : U_A(a) = 0}` (Definition 1, p. 10). -/
noncomputable def cutA (M : Mechanism) : ℝ :=
  sSup {a | a ∈ Set.Icc (0 : ℝ) 1 ∧ indA M a = 0}

/-- The **participation cutoff** `b̲ = sup{b ∈ [0, 1] : U_B(b) = 0}` (Definition 1, p. 10). -/
noncomputable def cutB (M : Mechanism) : ℝ :=
  sSup {b | b ∈ Set.Icc (0 : ℝ) 1 ∧ indB M b = 0}

/-- A **boundary** (Definition 1, p. 10): a strictly increasing, continuous function
`z : [a̲, ā] → [b̲, b̄]` with `z(a̲) = b̲`, `z(ā) = b̄`, `ā ≤ 1`, `b̄ ≤ 1`, and at least one of the
last two inequalities an equality. -/
def IsBoundary (alo blo ahi bhi : ℝ) (z : ℝ → ℝ) : Prop :=
  alo ≤ ahi ∧ StrictMonoOn z (Set.Icc alo ahi) ∧ ContinuousOn z (Set.Icc alo ahi) ∧
    z alo = blo ∧ z ahi = bhi ∧ ahi ≤ 1 ∧ bhi ≤ 1 ∧ (ahi = 1 ∨ bhi = 1)

/-- `z : [a̲, ā] → [b̲, b̄]` is **the boundary of the mechanism `M`**: it is a boundary
(Definition 1) starting at the mechanism's participation cutoffs `(a̲, b̲)`, along which the
good-specific indirect utilities are equal, `U_A(a) = U_B(z(a))` for all `a ∈ [a̲, ā]`
(Proposition 2, equation (1), p. 11; equation (13), p. 22). -/
def IsBoundaryOf (M : Mechanism) (ahi bhi : ℝ) (z : ℝ → ℝ) : Prop :=
  IsBoundary (cutA M) (cutB M) ahi bhi z ∧
    ∀ a ∈ Set.Icc (cutA M) ahi, indA M a = indB M (z a)

/-- The **extended boundary** `ẑ` (p. 21): `0` for `a < a̲`, `z(a)` on `[a̲, ā]`, `1` for `a > ā`. -/
noncomputable def zhat (alo ahi : ℝ) (z : ℝ → ℝ) (a : ℝ) : ℝ :=
  if a < alo then 0 else if a ≤ ahi then z a else 1

/-- The **generalized inverse** `ẑ⁻¹(b) = sup{a ∈ [0, 1] : ẑ(a) ≤ b}` of the extended boundary
(p. 21). On `(b̲, 1)` it is `z⁻¹(b)`. -/
noncomputable def zhatInv (alo ahi : ℝ) (z : ℝ → ℝ) (b : ℝ) : ℝ :=
  sSup {a | a ∈ Set.Icc (0 : ℝ) 1 ∧ zhat alo ahi z a ≤ b}

end ScreeningTollsDamages


