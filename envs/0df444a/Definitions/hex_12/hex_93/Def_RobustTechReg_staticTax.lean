-- Prove2me | Definitions.hex_12.hex_93.Def_RobustTechReg_staticTax
-- name    : RobustTechReg_staticTax
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:24.338212+00:00
-- url     : https://prove2.me/theorems/1293e037-1d47-524a-a475-cb284520fc26
-- title:
--   Static learning $\mathfrak F_s$, $\underline\mu$ and the static nonlinear tax $\varphi^s$
-- statement:
--   Online Appendix VII (pp. 27–28): static learning $\mathfrak F_s$ ($\mathcal F_l=\mathcal F_0$ for all $l$); $\underline\mu=\sup\{\mu:l^*_V(\mu)=0\}$; the tax $\varphi^s(l)=U((l^*_V)^{-1}(l),l)-\int_0^l(U(1,s)-U(0,s))\,d(l^*_V)^{-1}(s)$.
--
--   **Formalization Note** $(l^*_V)^{-1}$ is the generalized inverse $\mu^*_V$, extended by $0$ below the technology domain and $1$ above it so its Lebesgue–Stieltjes measure is defined on all of $\mathbb R$; unlike the weak-optimism threshold it does not force the inverse at the top level to equal $1$. The integral is over $(0,l)$.
-- source:
--   Koh, Sanguanmoo, Robust Technology Regulation, arXiv:2408.17398v2, Online Appendix VII, pp. 27–28

import Mathlib
import Definitions.hex_5f.hex_db.Def_RobustTechReg_Setting
import Definitions.hex_d3.hex_47.Def_RobustTechReg_InducesWeakOptimism

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter Topology

namespace RobustTechReg

variable {Ω : Type*} [MeasurableSpace Ω] {M : Model Ω} {L : TechSpace}

/-- **Static learning** `𝓕_s` (Online Appendix VII, p. 27): the agent learns only at level 0,
`F_l = F_0` for every `l ∈ L`. -/
def IsStaticLearning (S : Setting M L) (F : Learning S) : Prop := ∀ l, F.F l = F.F L.bot

/-- `µ̲ := sup {µ ∈ Δ(Θ) : l*_V(µ) = 0}`, the highest belief at which the principal does not want any
positive technology level (Online Appendix VII, p. 27). -/
noncomputable def lowBelief (v : StatePayoff) (L : TechSpace) : ℝ :=
  sSup {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ staticOpt v L μ = 0}

open Classical in
/-- The Lebesgue–Stieltjes measure `dψ` of a nondecreasing function `ψ : ℝ → ℝ` (the zero measure
if `ψ` is not monotone). -/
noncomputable def stieltjesOf (ψ : ℝ → ℝ) : Measure ℝ :=
  if h : Monotone ψ then h.stieltjesFunction.measure else 0

/-- The generalized inverse used in Online Appendix VII, extended by `0` below the technology
domain and by `1` above it so that it remains nondecreasing on all of `ℝ`. Unlike
`beliefThreshold`, this definition does not impose the Appendix-B weak-optimism convention that
the inverse at the top level is `1`. -/
noncomputable def staticBeliefInverse (v : StatePayoff) (L : TechSpace) (l : ℝ) : ℝ :=
  if l < 0 then 0
  else if L.top < l then 1
  else sInf {μ | μ ∈ Set.Icc (0 : ℝ) 1 ∧ l ≤ staticOpt v L μ}

/-- The **static nonlinear tax** `φ^s` (Online Appendix VII, p. 28):
`φ^s(l) = U((l*_V)^{−1}(l), l) − ∫_0^l (U(1,s) − U(0,s)) d(l*_V)^{−1}(s)`.

**Formalization Note** `(l*_V)^{−1}` is the generalized inverse `µ*_V(l) = min{µ : l*_V(µ) ≥ l}`.
It is extended constantly outside the technology domain to define its Lebesgue–Stieltjes measure
on `ℝ`; the integral is over `(0, l)`, as in the derivation. -/
noncomputable def staticTax (v u : StatePayoff) (L : TechSpace) : L.Lvl → Ω → EReal :=
  fun l _ => ((u.ind (staticBeliefInverse v L l) l -
    ∫ s in Set.Ioo (0 : ℝ) l, (u.good s - u.bad s) ∂(stieltjesOf (staticBeliefInverse v L)) : ℝ) : EReal)

end RobustTechReg


