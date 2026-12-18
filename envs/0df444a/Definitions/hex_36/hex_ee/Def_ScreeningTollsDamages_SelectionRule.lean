-- Prove2me | Definitions.hex_36.hex_ee.Def_ScreeningTollsDamages_SelectionRule
-- name    : ScreeningTollsDamages_SelectionRule
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:58:10.471401+00:00
-- url     : https://prove2.me/theorems/36ee24bb-e9bd-5245-8bd6-8d3fdbbf592b
-- title:
--   Option set $\Omega$, option utility and toll, agent-optimal stochastic selection rules
-- statement:
--   With compact menus $M_A, M_B \subseteq [0,1] \times [0,1]$ of quality-toll pairs, $\Omega = \{\varnothing\} \cup (\{A\} \times M_A) \cup (\{B\} \times M_B)$; $u_{a,b}(\omega)$ is $ax - c$, $bx - c$ or $0$, and $\kappa(\omega)$ is $c$ or $0$. A selection rule is a measurable stochastic kernel $\sigma : [0,1]^2 \to \Delta(\Omega)$; it is agent-optimal if $\sigma_{a,b}(G(a,b)) = 1$ with $G(a,b) = \arg\max_{\omega \in \Omega} u_{a,b}(\omega)$, and it satisfies the supply constraints if $\int \sigma_{a,b}(\{A\} \times M_A)\,dF \le s_A$ and $\int \sigma_{a,b}(\{B\} \times M_B)\,dF \le s_B$.
--
--   **Formalization Note** An option is coded $(\ell, x, c) \in \mathrm{Fin}\,3 \times \mathbb R \times \mathbb R$ with label $\ell = 0, 1, 2$ for $\varnothing, A, B$ and $\varnothing = (0,0,0)$.
-- source:
--   Filip Tokarski, Screening with Tolls and Damages, arXiv:2508.04456v6, Appendix A, pp. 34-35

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism

open MeasureTheory ProbabilityTheory

namespace ScreeningTollsDamages

/-- A menu option `ω = (ℓ, x, c)`: the label `ℓ ∈ Fin 3` is `0` for the outside option `∅`, `1`
for good `A` and `2` for good `B`; `(x, c)` is the quality-toll pair (arXiv:2508.04456v6,
Appendix A, p. 34). -/
abbrev OptPt := Fin 3 × ℝ × ℝ

/-- The option set `Ω = {∅} ∪ ({A} × M_A) ∪ ({B} × M_B)` (p. 34); `∅` is coded `(0, 0, 0)`. -/
def OmegaSet (MA MB : Set (ℝ × ℝ)) : Set OptPt :=
  {((0 : Fin 3), (0 : ℝ), (0 : ℝ))} ∪ ({(1 : Fin 3)} ×ˢ MA) ∪ ({(2 : Fin 3)} ×ˢ MB)

/-- `u_{a,b}(ω)` (p. 35): `a x − c` for `ω = (A, x, c)`, `b x − c` for `ω = (B, x, c)`, `0` for
`∅`. -/
def optUtil (p : ℝ × ℝ) (ω : OptPt) : ℝ :=
  if ω.1 = 1 then p.1 * ω.2.1 - ω.2.2 else if ω.1 = 2 then p.2 * ω.2.1 - ω.2.2 else 0

/-- The toll `κ(ω)` (p. 35): `c` for `ω = (A, x, c)` or `(B, x, c)`, `0` for `∅`. -/
def optToll (ω : OptPt) : ℝ :=
  if ω.1 = 0 then 0 else ω.2.2

/-- `G(a, b) = argmax_{ω ∈ Ω} u_{a,b}(ω)` (p. 35). -/
def argmaxSet (MA MB : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Set OptPt :=
  {ω | ω ∈ OmegaSet MA MB ∧ ∀ ω' ∈ OmegaSet MA MB, optUtil p ω' ≤ optUtil p ω}

/-- A **selection rule** (p. 35): a measurable stochastic kernel `σ : [0, 1]² → Δ(Ω)`; `σ_{a,b}(E)`
is the probability that type `(a, b)` selects an option in `E`. -/
def IsSelectionRule (MA MB : Set (ℝ × ℝ)) (σ : Kernel (ℝ × ℝ) OptPt) : Prop :=
  IsMarkovKernel σ ∧ ∀ p ∈ typeSquare 1, σ p (OmegaSet MA MB) = 1

/-- `σ` is **agent-optimal** (p. 35): `σ_{a,b}(G(a, b)) = 1` for every `(a, b)`. -/
def IsAgentOptimal (MA MB : Set (ℝ × ℝ)) (σ : Kernel (ℝ × ℝ) OptPt) : Prop :=
  ∀ p ∈ typeSquare 1, σ p (argmaxSet MA MB p) = 1

/-- The extended mechanism **satisfies the supply constraints** (p. 35):
`∫ σ_{a,b}({A} × M_A) dF ≤ s_A` and `∫ σ_{a,b}({B} × M_B) dF ≤ s_B`. -/
def SelectionSupply (μ : Measure (ℝ × ℝ)) (sA sB : ℝ) (MA MB : Set (ℝ × ℝ))
    (σ : Kernel (ℝ × ℝ) OptPt) : Prop :=
  ∫⁻ p, σ p ({(1 : Fin 3)} ×ˢ MA) ∂μ ≤ ENNReal.ofReal sA ∧
    ∫⁻ p, σ p ({(2 : Fin 3)} ×ˢ MB) ∂μ ≤ ENNReal.ofReal sB

end ScreeningTollsDamages


