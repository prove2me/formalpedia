-- Prove2me | Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum
-- name    : PersuasionStopping_Continuum
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:48:47.120538+00:00
-- url     : https://prove2.me/theorems/5b7ba9e7-c10f-52c5-9423-e1d9ac6caeb5
-- title:
--   The continuum-state framework: (R1), (MPS), the Lagrangian with Γ, (FOC-C), belief distributions and continuum strategies
-- statement:
--   **Continuum framework** (§5.1, p. 17). $\Theta=M=[0,1]$, prior $\mu_0$ a Borel probability measure on $[0,1]$, $T=[0,\bar T]$, and $U,V$ functions of the posterior mean $m$ and time. $\Delta_{\mu_0}$ is the set of probability measures $g$ on $M\times T$ with $\int m\,dg=E_{\mu_0}[\theta]$.
--
--   **(R1)**: maximize $\int V\,dg$ subject to (OC-C) in means, $\int_{y>t}U(m,y)\,g(dm,dy)\ge g(\tau>t)\,U(\hat m_t,t)$ with $\hat m_t=E_g[m\mid\tau>t]$, for $t\in T^\circ$, and (MPS), $\int_0^m(\mu_0([0,x])-g([0,x]\times T))\,dx\ge0$ for $m\in[0,1]$.
--
--   **Lagrangian** (p. 17). For $\Lambda\in B(T^\circ)$ and convex $\Gamma$ on $[0,1]$ with second-derivative measure $d^2\Gamma$, $L(g,\Lambda,\Gamma)=\int V\,dg+\int_{T^\circ}(\text{OC-C slack})\,d\Lambda+\int(\text{MPS slack})\,d^2\Gamma$, and
--   $$l_{g,\Lambda,\Gamma}(m,t)=V(m,t)+\Lambda(t)U(m,t)-\int_{\tau<t}[U(\hat m_\tau,\tau)+U'_m(\hat m_\tau,\tau)(m-\hat m_\tau)]\,d\Lambda(\tau)-\Gamma(m).$$
--   (FOC-C): $l_{g,\Lambda,\Gamma}\le0$ on $M\times T$ with equality on the support of $g$.
--
--   **Beliefs and strategies** (§A.3, pp. 31-32). A belief is a probability measure on $[0,1]$; $f$ over $\Delta([0,1])\times T$ has mean projection $g=\operatorname{law}(E_\mu[\theta],t)$ (Eq. (3)). Continuum strategies are càdlàg $\Delta([0,1])$-valued martingales with mean $\mu_0$; the simple recommendation of $f$ is defined as in Definition 2.
--
--   **Formalization Note.** $d^2\Gamma$ is a measure $\nu$ on $(0,1)$ with $\nu((a,b])=\Gamma'_+(b)-\Gamma'_+(a)$ (right derivatives), which exists and is unique for convex $\Gamma$. Where nothing continues, $\hat m_\tau$ may be any point of $[0,1]$. Beliefs live in `Measure ℝ` with its Giry σ-algebra; a measure-valued martingale is one with $t\mapsto\mu_t(B)$ a martingale for every Borel $B$, càdlàg in the weak topology (tested against bounded continuous functions); path properties hold almost surely. Integrability of the slack terms is part of complementary slackness.
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, §5.1, pp. 17-18; Appendix A.3, pp. 31-32

import Mathlib
import Definitions.hex_6a.hex_ba.Def_PersuasionStopping_Strategy

open MeasureTheory Set Filter Topology
open scoped ENNReal BoundedContinuousFunction

namespace PersuasionStopping

/-- The data of the continuum-state (linear persuasion) framework (arXiv:2406.12278v4, §5.1,
p. 17): state space `Θ = [0, 1]`, prior `μ0` a Borel probability measure on `[0, 1]`, time space
`T = [0, Tbar]`, and indirect utilities `U(m, t)`, `V(m, t)` of the posterior mean `m ∈ M = [0, 1]`
("the flow utilities are linear in the state, so U and V depend on a belief μ only through its
mean"). Properties are the separate predicate `ContModel.Standing`. -/
structure ContModel where
  /-- right end of the time space `T = [0, Tbar]` -/
  Tbar : ℝ
  /-- the prior, a Borel probability measure on `[0, 1]` -/
  μ0 : Measure ℝ
  /-- the agent's indirect utility of the posterior mean and the time -/
  U : ℝ → ℝ → ℝ
  /-- the principal's indirect utility of the posterior mean and the time -/
  V : ℝ → ℝ → ℝ

namespace ContModel

variable (C : ContModel)

/-- The time space `T = [0, Tbar]`. -/
def T : Set ℝ := Icc 0 C.Tbar

/-- `T° = [0, Tbar)`. -/
def Tint : Set ℝ := Ico 0 C.Tbar

/-- `M × T = [0, 1] × [0, Tbar]`. -/
def Dm : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ C.T

/-- Standing assumptions of §5.1 (p. 17) inherited from §2.1: `Tbar > 0`, `μ0` a Borel probability
measure on `[0, 1]`, `U` and `V` bounded and Borel on `M × T`, `U(·, t)` convex (an indirect utility
is a maximum of functions linear in the state) and `U(m, ·)` weakly decreasing. -/
structure Standing : Prop where
  Tbar_pos : 0 < C.Tbar
  prior_prob : IsProbabilityMeasure C.μ0
  prior_supp : C.μ0 (Icc 0 1)ᶜ = 0
  U_bdd : ∃ K : ℝ, ∀ p ∈ C.Dm, |C.U p.1 p.2| ≤ K
  V_bdd : ∃ K : ℝ, ∀ p ∈ C.Dm, |C.V p.1 p.2| ≤ K
  U_meas : Measurable (Function.uncurry C.U)
  V_meas : Measurable (Function.uncurry C.V)
  U_convex : ∀ t ∈ C.T, ConvexOn ℝ (Icc 0 1) (fun m => C.U m t)
  U_antitone : ∀ m ∈ Icc (0 : ℝ) 1, AntitoneOn (C.U m) C.T

/-- `g ∈ Δ_{μ0}` (p. 17): a Borel probability measure on `M × T` with `∫ m dg = E_{μ0}[θ]`. -/
def InDeltaMu0 (g : Measure (ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure g ∧ g C.Dmᶜ = 0 ∧ ∫ p, p.1 ∂g = ∫ θ, θ ∂C.μ0

/-- The obedience slack in posterior means (p. 17):
`∫_{y>t} U(m, y) g(dm, dy) − g(τ > t) · U(m̂_t, t)`, `m̂_t = ∫_{y>t} m dg / g(τ > t)`.

**Formalization Note.** When `g(τ > t) = 0` both terms vanish (the second is `0 · U(·, t)`), so the
value of `m̂_t` there is immaterial. -/
noncomputable def slack (g : Measure (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (∫ p in {p : ℝ × ℝ | t < p.2}, C.U p.1 p.2 ∂g) -
    g.real {p : ℝ × ℝ | t < p.2} *
      C.U ((∫ p in {p : ℝ × ℝ | t < p.2}, p.1 ∂g) / g.real {p : ℝ × ℝ | t < p.2}) t

/-- (OC-C) in posterior means (p. 17): the slack is nonnegative at every `t ∈ T°`. -/
def OCC (g : Measure (ℝ × ℝ)) : Prop :=
  ∀ t ∈ C.Tint, 0 ≤ C.slack g t

/-- The (MPS) slack (p. 17): `∫_0^m (μ0([0, x]) − g([0, x] × T)) dx`. -/
noncomputable def mpsSlack (g : Measure (ℝ × ℝ)) (m : ℝ) : ℝ :=
  ∫ x in (0 : ℝ)..m, (C.μ0.real (Icc 0 x) - g.real (Icc 0 x ×ˢ univ))

/-- The mean-preserving-spread constraint (MPS) (p. 17): the slack is nonnegative on `[0, 1]`. -/
def MPS (g : Measure (ℝ × ℝ)) : Prop :=
  ∀ m ∈ Icc (0 : ℝ) 1, 0 ≤ C.mpsSlack g m

/-- Feasibility in (R1) (p. 17). -/
def FeasibleR1 (g : Measure (ℝ × ℝ)) : Prop :=
  C.InDeltaMu0 g ∧ C.OCC g ∧ C.MPS g

/-- `g` solves (R1) (p. 17): feasible and `∫ V dg ≥ ∫ V dg'` for every feasible `g'`. -/
def SolvesR1 (g : Measure (ℝ × ℝ)) : Prop :=
  C.FeasibleR1 g ∧ ∀ g', C.FeasibleR1 g' → ∫ p, C.V p.1 p.2 ∂g' ≤ ∫ p, C.V p.1 p.2 ∂g

/-- The value of (R1), in `EReal`. -/
noncomputable def valueR1 : EReal :=
  ⨆ (g : Measure (ℝ × ℝ)) (_ : C.FeasibleR1 g), ((∫ p, C.V p.1 p.2 ∂g : ℝ) : EReal)

/-- `ν` is the second-derivative measure `d²Γ` of `Γ` on `(0, 1)`: it has no mass outside `(0, 1)`
and `ν((a, b]) = Γ'₊(b) − Γ'₊(a)` for `0 < a < b < 1`, `Γ'₊` the right derivative. For convex
`Γ` this measure exists and is unique (the Stieltjes measure of `Γ'₊`). -/
def IsSecondDerivMeasure (Γ : ℝ → ℝ) (ν : Measure ℝ) : Prop :=
  ν (Ioo 0 1)ᶜ = 0 ∧ ∀ a b : ℝ, 0 < a → a < b → b < 1 →
    ν (Ioc a b) = ENNReal.ofReal (derivWithin Γ (Ioi b) b - derivWithin Γ (Ioi a) a)

/-- The continuum Lagrangian (p. 17):
`L(g, Λ, Γ) := ∫ V dg + ∫_{T°} (OC-C slack)(t) dΛ(t) + ∫ (MPS slack)(m) d²Γ(m)`, with `ν = d²Γ`. -/
noncomputable def lagrangianC (g : Measure (ℝ × ℝ)) (Λ ν : Measure ℝ) : ℝ :=
  ∫ p, C.V p.1 p.2 ∂g + ∫ t, C.slack g t ∂Λ + ∫ m, C.mpsSlack g m ∂ν

/-- The complementary slackness condition `L(g, Λ, Γ) = E_g[V(m, τ)]` (Theorem 5, p. 18), with
the integrability of both slack terms (so that the integrals are the paper's). -/
def ComplSlackC (g : Measure (ℝ × ℝ)) (Λ ν : Measure ℝ) : Prop :=
  Integrable (C.slack g) Λ ∧ Integrable (C.mpsSlack g) ν ∧
    C.lagrangianC g Λ ν = ∫ p, C.V p.1 p.2 ∂g

/-- A selection of subgradients `U'_m(m̂_τ, τ)` (pp. 17-18): `m̂ : T° → [0, 1]` equals the
continuation mean `E_g[m | τ' > τ]` whenever `g(τ' > τ) > 0`, `s(τ)` is a subgradient of `U(·, τ)`
on `[0, 1]` at `m̂_τ`, and the terms of `l_{g,Λ,Γ}` are `Λ`-integrable.

**Formalization Note.** Where nothing continues the paper leaves `m̂_τ` undefined; any point of
`[0, 1]` is allowed there. -/
def IsSelectionC (g : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (mhat s : ℝ → ℝ) : Prop :=
  (∀ τ ∈ C.Tint, mhat τ ∈ Icc (0 : ℝ) 1 ∧
      (0 < g.real {p : ℝ × ℝ | τ < p.2} →
        mhat τ = (∫ p in {p : ℝ × ℝ | τ < p.2}, p.1 ∂g) / g.real {p : ℝ × ℝ | τ < p.2}) ∧
      ∀ m ∈ Icc (0 : ℝ) 1, C.U (mhat τ) τ + s τ * (m - mhat τ) ≤ C.U m τ) ∧
    Integrable (fun τ => C.U (mhat τ) τ) Λ ∧ Integrable s Λ ∧ Integrable (fun τ => s τ * mhat τ) Λ

/-- The derivative of the continuum Lagrangian (p. 17):
`l_{g,Λ,Γ}(m, t) := V(m, t) + Λ(t) U(m, t) − ∫_{τ < t} [U(m̂_τ, τ) + U'_m(m̂_τ, τ)(m − m̂_τ)] dΛ(τ)
  − Γ(m)`. -/
noncomputable def ellC (Λ : Measure ℝ) (Γ mhat s : ℝ → ℝ) (m t : ℝ) : ℝ :=
  C.V m t + cdf Λ t * C.U m t - (∫ τ in Iio t, (C.U (mhat τ) τ + s τ * (m - mhat τ)) ∂Λ) - Γ m

/-- (FOC-C) (p. 18): `l_{g,Λ,Γ}(m, t) ≤ 0` on `M × T`, with equality at every support point of `g`. -/
def FOCC (g : Measure (ℝ × ℝ)) (Λ : Measure ℝ) (Γ mhat s : ℝ → ℝ) : Prop :=
  (∀ p ∈ C.Dm, C.ellC Λ Γ mhat s p.1 p.2 ≤ 0) ∧
    ∀ p, InSupport g p → C.ellC Λ Γ mhat s p.1 p.2 = 0

/-- `Λ ∈ B(T°)`: a finite positive Borel measure on `[0, Tbar)`. -/
def IsMultiplier (Λ : Measure ℝ) : Prop :=
  IsFiniteMeasure Λ ∧ Λ C.Tintᶜ = 0

end ContModel

/-- A belief over `Θ = [0, 1]`: a Borel probability measure on `ℝ` carried by `[0, 1]`. Beliefs live
in `Measure ℝ` with its Giry σ-algebra. -/
def IsBelief (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ (Icc 0 1)ᶜ = 0

/-- The posterior mean `E_μ[θ]`. -/
noncomputable def meanOf (μ : Measure ℝ) : ℝ := ∫ θ, θ ∂μ

/-- The mean projection (3) (Lemma 7, p. 32): the law `g` of `(E_μ[θ], t)` when `(μ, t) ∼ f`. -/
noncomputable def meanProj (f : Measure (Measure ℝ × ℝ)) : Measure (ℝ × ℝ) :=
  f.map (fun p => (meanOf p.1, p.2))

/-- The continuation belief `E_f[μ | τ > s]` of a distribution `f` over `Δ([0, 1]) × T`, as a
measure (`0` on the `f`-null event that nothing continues). -/
noncomputable def contBeliefC (f : Measure (Measure ℝ × ℝ)) (s : ℝ) : Measure ℝ :=
  (f {p : Measure ℝ × ℝ | s < p.2})⁻¹ • (f.restrict {p : Measure ℝ × ℝ | s < p.2}).bind Prod.fst

/-- The belief path of the simple recommendation in the continuum (Definition 2 applied with
`Θ = [0, 1]`, Lemma 6's proof, p. 31): the continuation belief before `t`, the stopping belief `μ`
from `t` on. -/
noncomputable def simplePathC (f : Measure (Measure ℝ × ℝ)) (p : Measure ℝ × ℝ) (s : ℝ) :
    Measure ℝ :=
  if s < p.2 then contBeliefC f s else p.1

/-- The filtration of the continuum simple recommendation: generated by the belief path up to `s`
and the events `{τ^f ≤ r}`, `r ≤ s`. -/
@[reducible] def simpleFiltrationC (f : Measure (Measure ℝ × ℝ)) (s : ℝ) :
    MeasurableSpace (Measure ℝ × ℝ) :=
  MeasurableSpace.generateFrom
    ({A | ∃ r ≤ s, ∃ B : Set (Measure ℝ), MeasurableSet B ∧
        A = (fun ω => simplePathC f ω r) ⁻¹' B} ∪
      {A | ∃ r ≤ s, A = {ω : Measure ℝ × ℝ | ω.2 ≤ r}})

namespace ContModel

variable (C : ContModel)

/-- `f ∈ Δ_{μ0}` for distributions over `Δ([0, 1]) × T` (the problem (R) with `Θ = [0, 1]`,
Lemma 6's proof, p. 31): a probability measure, almost surely on beliefs over `[0, 1]` and times in
`T`, with `E_f[μ] = μ0` (`∫ μ(B) df = μ0(B)` for every Borel `B`). -/
def InDeltaMu0B (f : Measure (Measure ℝ × ℝ)) : Prop :=
  IsProbabilityMeasure f ∧ (∀ᵐ p ∂f, IsBelief p.1 ∧ p.2 ∈ C.T) ∧
    ∀ B : Set ℝ, MeasurableSet B → ∫ p, (p.1).real B ∂f = C.μ0.real B

/-- A feasible strategy in the continuum (§2.1 with `Θ = [0, 1]`): a càdlàg `Δ([0, 1])`-valued
martingale with mean `μ0` on a filtered probability space.

**Formalization Note.** A measure-valued martingale is one for which `t ↦ μ_t(B)` is a real
martingale for every Borel `B`; càdlàg refers to the weak topology, i.e. `t ↦ ∫ φ dμ_t` is càdlàg
for every bounded continuous `φ`. Path properties hold almost surely. -/
def IsFeasibleC {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) (ℱ : ℝ → MeasurableSpace Ω)
    (μ : ℝ → Ω → Measure ℝ) : Prop :=
  IsProbabilityMeasure P ∧ IsFiltration mΩ ℱ ∧
    (∀ᵐ ω ∂P, (∀ t ∈ C.T, IsBelief (μ t ω)) ∧
      ∀ φ : ℝ →ᵇ ℝ, IsCadlagOn C.Tbar (fun t => ∫ θ, φ θ ∂(μ t ω))) ∧
    (∀ t ∈ C.T, Measurable[ℱ t] (μ t)) ∧
    (∀ B : Set ℝ, MeasurableSet B → ∀ s t, 0 ≤ s → s ≤ t → t ≤ C.Tbar →
      P[fun ω => (μ t ω).real B | ℱ s] =ᵐ[P] fun ω => (μ s ω).real B) ∧
    ∀ B : Set ℝ, MeasurableSet B → ∫ ω, (μ 0 ω).real B ∂P = C.μ0.real B

/-- A `T`-valued stopping time. -/
def IsStopTimeC {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ℱ : ℝ → MeasurableSpace Ω)
    (τ : Ω → ℝ) : Prop :=
  (∀ᵐ ω ∂P, τ ω ∈ C.T) ∧ ∀ t, MeasurableSet[ℱ t] {ω | τ ω ≤ t}

/-- `E[U(E_{μ_τ}[θ], τ)]`. -/
noncomputable def stopValueUC {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : ℝ → Ω → Measure ℝ) (τ : Ω → ℝ) : ℝ :=
  ∫ ω, C.U (meanOf (μ (τ ω) ω)) (τ ω) ∂P

/-- `E[V(E_{μ_τ}[θ], τ)]`. -/
noncomputable def stopValueVC {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (μ : ℝ → Ω → Measure ℝ) (τ : Ω → ℝ) : ℝ :=
  ∫ ω, C.V (meanOf (μ (τ ω) ω)) (τ ω) ∂P

/-- Obedience (OC) in the continuum. -/
def IsObedientC {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (ℱ : ℝ → MeasurableSpace Ω)
    (μ : ℝ → Ω → Measure ℝ) (τ : Ω → ℝ) : Prop :=
  C.IsStopTimeC P ℱ τ ∧
    ∀ τ' : Ω → ℝ, C.IsStopTimeC P ℱ τ' → C.stopValueUC P μ τ' ≤ C.stopValueUC P μ τ

/-- The value of (P) in the continuum, in `EReal`. -/
noncomputable def valuePC : EReal :=
  sSup {v : EReal | ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω)
    (ℱ : ℝ → MeasurableSpace Ω) (μ : ℝ → Ω → Measure ℝ) (τ : Ω → ℝ),
    C.IsFeasibleC P ℱ μ ∧ C.IsObedientC P ℱ μ τ ∧ v = ((C.stopValueVC P μ τ : ℝ) : EReal)}

end ContModel

end PersuasionStopping


