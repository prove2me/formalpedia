-- Prove2me | Definitions.hex_06.hex_78.Def_PersuasionStopping_Model
-- name    : PersuasionStopping_Model
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:24.522579+00:00
-- url     : https://prove2.me/theorems/06784283-c11c-57c0-a115-efcb49fb8ef1
-- title:
--   The finite-state model, the relaxed problem (R), the Lagrangian, (FOC), the dual problem (D) and Assumptions 1-2
-- statement:
--   **Model** (§2.1, pp. 5-6). $\Theta$ is a finite set of states, $\mu_0\in\Delta(\Theta)$ the prior, $T=[0,\bar T]$ the time space, and $U,V:\Delta(\Theta)\times T\to\mathbb R$ the agent's and the principal's indirect utilities: bounded, $U$ convex in $\mu$ and weakly decreasing in $t$ (`Model.Standing`). $U$ is extended to $\mathbb R^\Theta_{\ge0}$ by degree-1 homogeneity: $U(x,t)=(\sum_\theta x_\theta)\,U(x/\sum_\theta x_\theta,t)$, $U(0,t)=0$. $D=\Delta(\Theta)\times T$ and $T^\circ=[0,\bar T)$.
--
--   **Relaxed problem (R)** (p. 6). $\Delta_{\mu_0}$ is the set of Borel probability measures $f$ on $D$ with $E_f[\mu]=\mu_0$. The obedience slack is
--   $$G(f)(t)=\int_{\tau>t}U(\mu,\tau)\,f(d\mu,d\tau)-U\Big(\int_{\tau>t}\mu\,f(d\mu,d\tau),t\Big),$$
--   (OC-C) is $G(f)(t)\ge0$ for all $t\in T^\circ$, and $f$ **solves (R)** if it is feasible ($f\in\Delta_{\mu_0}$ with (OC-C)) and $\int V\,df\ge\int V\,df'$ for every feasible $f'$.
--
--   **Lagrangian and (D)** (p. 7). $B(T^\circ)$ is the set of finite positive Borel measures on $T^\circ$, $\Lambda(t)=\Lambda([0,t))$, and $L(f,\Lambda)=\int V\,df+\int_{T^\circ}G(f)(t)\,d\Lambda(t)$. The dual problem (D) compares $\sup_f\inf_\Lambda L$ with $\inf_\Lambda\sup_f L$ (both in $\overline{\mathbb R}$); "$f,\Lambda$ solve (D)" means $f$ attains the outer supremum and $\Lambda$ the outer minimum.
--
--   **Derivative of the Lagrangian and (FOC)** (p. 7). For a selection $\gamma(\tau)$ of subgradients of $U(\cdot,\tau)$ at the continuation belief,
--   $$l_{f,\Lambda}(\mu,t)=V(\mu,t)+\Lambda(t)U(\mu,t)-\Big(\int_{\tau<t}\gamma(\tau)\,d\Lambda(\tau)\Big)\cdot\mu ,$$
--   and (FOC) is: $l_{f,\Lambda}(\mu,t)\le a\cdot\mu$ on $D$ with equality at every point of the support of $f$.
--
--   **Assumptions** (p. 7). Assumption 1: $E_{\mu_0}[U(\delta_\theta,t)]>U(\mu_0,t)$ for all $t\in T$. Assumption 2: $U$ continuous, $V$ upper semicontinuous on $D$, $\{V(\mu,\cdot)\}_\mu$ equicontinuous on $T$.
--
--   Also: $\bar t=\sup\{t:(\mu,t)\in\operatorname{supp}f\}$, $\underline t=\inf\{\dots\}$, and the continuation belief $\hat\mu_t=E_f[\mu\mid\tau>t]$.
--
--   **Formalization Note.** Beliefs are vectors `Θ → ℝ`; measures live on `(Θ → ℝ) × ℝ` with full mass on `D`. The continuation belief is kept unnormalized ($\int_{y>t}\mu\,df$), so no division by $f(\tau>t)$ occurs where nothing continues; the subgradient is taken for the homogeneous extension on the orthant, which by homogeneity has the same subgradients at $\hat\mu_t$ and at $f(\tau>t)\hat\mu_t$. Values of (D) are in `EReal`. Complementary slackness carries the integrability of $G(f)$ against $\Lambda$. $U,V$ are assumed Borel.
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, §2.1-2.3, pp. 5-7; Appendix A.2, p. 29

import Mathlib

open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace PersuasionStopping

/-- `p` is a point of the (topological) support of the measure `f`: every neighbourhood of `p`
has positive `f`-measure. This is "the support of f" in (FOC) (Koh, Sanguanmoo & Zhong,
*Persuasion and Optimal Stopping*, arXiv:2406.12278v4, Theorem 1, p. 7). -/
def InSupport {X : Type} [TopologicalSpace X] [MeasurableSpace X] (f : Measure X) (p : X) :
    Prop :=
  ∀ s ∈ 𝓝 p, 0 < f s

/-- The unnormalized continuation belief `∫_{y > t} μ f(dμ, dy) ∈ ℝ^Θ_{≥0}` (p. 6). -/
noncomputable def contBelief {Θ : Type} (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : Θ → ℝ :=
  fun θ => ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, p.1 θ ∂f

/-- The normalized continuation belief `μ̂_t = E_f[μ | τ > t]` (p. 7).

**Formalization Note.** It is used only at times `t < t̄`, where `f(τ > t) > 0`. -/
noncomputable def contBeliefN {Θ : Type} (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : Θ → ℝ :=
  (f.real {p : (Θ → ℝ) × ℝ | t < p.2})⁻¹ • contBelief f t

/-- The left-continuous cumulative function `Λ(t) := ∫_{s < t} dΛ(s) = Λ([0, t))` (p. 7); in
particular `Λ(0) = 0`. -/
noncomputable def cdf (Λ : Measure ℝ) (t : ℝ) : ℝ :=
  Λ.real (Iio t)

/-- The data of the finite-state dynamic persuasion model (arXiv:2406.12278v4, §2.1, pp. 5-6):
a finite state set `Θ` (the type), the right end `Tbar` of the time space `T = [0, Tbar]`, the
prior `μ0 ∈ Δ(Θ)` and the indirect utilities `U` (agent) and `V` (principal) of a belief
`μ ∈ Δ(Θ) ⊂ ℝ^Θ` and a time `t`.

**Formalization Note.** Beliefs are vectors `Θ → ℝ`; only their values on
`Δ(Θ) × T` (see `Model.D`) enter any statement. The properties the paper gives `U` and `V`
("bounded", "convex in μ and weakly decreasing in t") are the separate predicate
`Model.Standing`, so that concrete models (the binary environment) are plain data. -/
structure Model (Θ : Type) [Fintype Θ] where
  /-- right end of the time space `T = [0, Tbar]` -/
  Tbar : ℝ
  /-- the common prior `μ0 ∈ Δ(Θ)` -/
  μ0 : Θ → ℝ
  /-- the agent's indirect utility `U(μ, t)` -/
  U : (Θ → ℝ) → ℝ → ℝ
  /-- the principal's indirect utility `V(μ, t)` -/
  V : (Θ → ℝ) → ℝ → ℝ

namespace Model

variable {Θ : Type} [Fintype Θ] (M : Model Θ)

/-- The time space `T = [0, Tbar]`. -/
def T : Set ℝ := Icc 0 M.Tbar

/-- `T° = T \ sup T = [0, Tbar)`, the interim times at which (OC-C) is imposed (p. 6). -/
def Tint : Set ℝ := Ico 0 M.Tbar

/-- `D = Δ(Θ) × T`, the set of belief-time pairs (Appendix A.1, p. 26). -/
def D : Set ((Θ → ℝ) × ℝ) := stdSimplex ℝ Θ ×ˢ M.T

/-- The standing assumptions of §2.1 (pp. 5-6): `T = [0, Tbar]` with `Tbar > 0` (the body takes
`T` to be a compact interval), `μ0 ∈ Δ(Θ)`, `U` and `V` bounded on `Δ(Θ) × T` ("u and v are
bounded"), `U(·, t)` convex on `Δ(Θ)` and `U(μ, ·)` weakly decreasing on `T` ("By construction U
is convex in μ and weakly decreasing in t").

**Formalization Note.** Borel measurability of `U` and `V` (jointly) is added so that the
integrals `∫ V df` and `∫ U df` of the paper are Lebesgue integrals; it excludes no case in which
those integrals are defined. -/
structure Standing : Prop where
  Tbar_pos : 0 < M.Tbar
  prior_mem : M.μ0 ∈ stdSimplex ℝ Θ
  U_bdd : ∃ C : ℝ, ∀ p ∈ M.D, |M.U p.1 p.2| ≤ C
  V_bdd : ∃ C : ℝ, ∀ p ∈ M.D, |M.V p.1 p.2| ≤ C
  U_meas : Measurable (Function.uncurry M.U)
  V_meas : Measurable (Function.uncurry M.V)
  U_convex : ∀ t ∈ M.T, ConvexOn ℝ (stdSimplex ℝ Θ) (fun μ => M.U μ t)
  U_antitone : ∀ μ ∈ stdSimplex ℝ Θ, AntitoneOn (M.U μ) M.T

/-- The degree-1 homogeneous extension of `U` to `ℝ^Θ_{≥0}` (p. 6):
`U(x, t) := (Σ_θ x θ) · U(x / Σ_θ x θ, t)` for `x ≠ 0`, and `U(0, t) := 0`. -/
noncomputable def Uhom (x : Θ → ℝ) (t : ℝ) : ℝ :=
  if ∑ θ, x θ = 0 then 0 else (∑ θ, x θ) * M.U ((∑ θ, x θ)⁻¹ • x) t

/-- `f ∈ Δ_{μ0}` (p. 6 and Appendix A.1, p. 26): `f` is a Borel probability measure on
`D = Δ(Θ) × T` with `E_f[μ] = μ0`.

**Formalization Note.** `f` is a measure on `(Θ → ℝ) × ℝ` giving full mass to `D`. -/
def InDeltaMu0 (f : Measure ((Θ → ℝ) × ℝ)) : Prop :=
  IsProbabilityMeasure f ∧ f M.Dᶜ = 0 ∧ ∀ θ, ∫ p, p.1 θ ∂f = M.μ0 θ

/-- The continuation value `∫_{y > t} U(μ, y) f(dμ, dy)` (p. 6). -/
noncomputable def contValue (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : ℝ :=
  ∫ p in {p : (Θ → ℝ) × ℝ | t < p.2}, M.U p.1 p.2 ∂f

/-- The obedience slack (Appendix A.2, p. 29):
`G(f)(t) := ∫_{τ > t} U(μ, τ) f(dμ, dτ) − U(∫_{τ > t} μ f(dμ, dτ), t)`, with `U` the homogeneous
extension. -/
noncomputable def slack (f : Measure ((Θ → ℝ) × ℝ)) (t : ℝ) : ℝ :=
  M.contValue f t - M.Uhom (contBelief f t) t

/-- The conditional obedience constraint (OC-C) (p. 6): `G(f)(t) ≥ 0` for every `t ∈ T°`. -/
def OCC (f : Measure ((Θ → ℝ) × ℝ)) : Prop :=
  ∀ t ∈ M.Tint, 0 ≤ M.slack f t

/-- `f` is feasible in the relaxed problem (R) (p. 6): `f ∈ Δ_{μ0}` and `f` satisfies (OC-C). -/
def FeasibleR (f : Measure ((Θ → ℝ) × ℝ)) : Prop :=
  M.InDeltaMu0 f ∧ M.OCC f

/-- `f` solves (R) (p. 6): `f` is feasible and `∫ V df ≥ ∫ V df'` for every feasible `f'`. -/
def SolvesR (f : Measure ((Θ → ℝ) × ℝ)) : Prop :=
  M.FeasibleR f ∧ ∀ f', M.FeasibleR f' → ∫ p, M.V p.1 p.2 ∂f' ≤ ∫ p, M.V p.1 p.2 ∂f

/-- `Λ ∈ B(T°)` (p. 7): a finite positive Borel measure on `T° = [0, Tbar)`.

**Formalization Note.** `Λ` is a measure on `ℝ` with no mass outside `T°`; finiteness is the
reading of "positive Borel measures" under which the cumulative function `Λ(t)` is real. -/
def IsMultiplier (Λ : Measure ℝ) : Prop :=
  IsFiniteMeasure Λ ∧ Λ M.Tintᶜ = 0

/-- The Lagrangian (p. 7): `L(f, Λ) := ∫ V df + ∫_{T°} G(f)(t) dΛ(t)`. -/
noncomputable def lagrangian (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) : ℝ :=
  ∫ p, M.V p.1 p.2 ∂f + ∫ t, M.slack f t ∂Λ

/-- The complementary slackness condition `L(f, Λ) = E_f[V]` (Theorem 1, p. 8).

**Formalization Note.** The integrability of `G(f)` against `Λ` is part of the condition: it is
what makes `∫ G(f) dΛ` the paper's integral rather than Lean's default value `0`. -/
def ComplSlack (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) : Prop :=
  Integrable (M.slack f) Λ ∧ M.lagrangian f Λ = ∫ p, M.V p.1 p.2 ∂f

/-- `g` is a subgradient at `x ∈ ℝ^Θ_{≥0}` of the homogeneous extension `U(·, t)` on the
nonnegative orthant: `U(y, t) ≥ U(x, t) + g · (y − x)` for every `y ≥ 0`. -/
def IsHomSubgrad (x : Θ → ℝ) (t : ℝ) (g : Θ → ℝ) : Prop :=
  ∀ y : Θ → ℝ, (∀ θ, 0 ≤ y θ) → M.Uhom x t + g ⬝ᵥ (y - x) ≤ M.Uhom y t

/-- A selection of subgradients `γ(τ) = ∇_μ U(μ̂_τ, τ)` (p. 7): for every `τ ∈ T°`, `γ(τ)` is a
subgradient of the homogeneous extension `U(·, τ)` at the unnormalized continuation belief
`∫_{y > τ} μ f(dμ, dy)`, and `γ` is `Λ`-integrable (so that `∫_{τ < t} γ dΛ` exists).

**Formalization Note.** By degree-1 homogeneity, the subgradients at
`∫_{y > τ} μ df = f(τ' > τ) · μ̂_τ` are those at `μ̂_τ` whenever `f(τ' > τ) > 0`; when nothing
continues the point is `0` (the necessity proof, p. 33, uses `∇_μ U(0, t)`). The selection depends
on `τ` only, as in the definition of `l_{f,Λ}`. -/
def IsSelection (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (γ : ℝ → Θ → ℝ) : Prop :=
  (∀ θ, Integrable (fun s => γ s θ) Λ) ∧
    ∀ τ ∈ M.Tint, M.IsHomSubgrad (contBelief f τ) τ (γ τ)

/-- The derivative of the Lagrangian (p. 7):
`l_{f,Λ}(μ, t) := V(μ, t) + Λ(t) · U(μ, t) − (∫_{τ < t} ∇_μ U(μ̂_τ, τ) dΛ(τ)) · μ`,
with the subgradient selection `γ`. -/
noncomputable def ell (Λ : Measure ℝ) (γ : ℝ → Θ → ℝ) (μ : Θ → ℝ) (t : ℝ) : ℝ :=
  M.V μ t + cdf Λ t * M.U μ t - (fun θ => ∫ s in Iio t, γ s θ ∂Λ) ⬝ᵥ μ

/-- The first-order condition (FOC) (p. 7): `l_{f,Λ}(μ, t) ≤ a · μ` for every
`(μ, t) ∈ Δ(Θ) × T`, with equality at every point of the support of `f`. -/
def FOC (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) (γ : ℝ → Θ → ℝ) (a : Θ → ℝ) : Prop :=
  (∀ p ∈ M.D, M.ell Λ γ p.1 p.2 ≤ a ⬝ᵥ p.1) ∧
    ∀ p, InSupport f p → M.ell Λ γ p.1 p.2 = a ⬝ᵥ p.1

/-- Assumption 1 (information is strictly valuable, p. 7): `E_{μ0}[U(δ_θ, t)] > U(μ0, t)` for every
`t ∈ T`. -/
def Assumption1 [DecidableEq Θ] : Prop :=
  ∀ t ∈ M.T, M.U M.μ0 t < ∑ θ, M.μ0 θ * M.U (Pi.single θ 1) t

/-- Assumption 2 (continuity, p. 7): `U` is continuous in `(μ, t)`, `V` is upper semicontinuous in
`(μ, t)` (both on `Δ(Θ) × T`), and `{V(μ, ·)}_{μ ∈ Δ(Θ)}` is an equicontinuous family of functions
on `T`. -/
def Assumption2 : Prop :=
  ContinuousOn (Function.uncurry M.U) M.D ∧ UpperSemicontinuousOn (Function.uncurry M.V) M.D ∧
    EquicontinuousOn (fun μ : stdSimplex ℝ Θ => fun t => M.V μ t) M.T

/-- The inner value `inf_{Λ ∈ B(T°)} L(f, Λ)` of the dual problem (D) (p. 7), in `EReal` (it is
`−∞` when `f` violates (OC-C)). -/
noncomputable def innerInf (f : Measure ((Θ → ℝ) × ℝ)) : EReal :=
  ⨅ (Λ : Measure ℝ) (_ : M.IsMultiplier Λ), ((M.lagrangian f Λ : ℝ) : EReal)

/-- The dual function `sup_{f ∈ Δ_{μ0}} L(f, Λ)` (p. 7), in `EReal`. -/
noncomputable def outerSup (Λ : Measure ℝ) : EReal :=
  ⨆ (f : Measure ((Θ → ℝ) × ℝ)) (_ : M.InDeltaMu0 f), ((M.lagrangian f Λ : ℝ) : EReal)

/-- The primal value `sup_f inf_Λ L(f, Λ)` of (D). -/
noncomputable def primalValueD : EReal :=
  ⨆ (f : Measure ((Θ → ℝ) × ℝ)) (_ : M.InDeltaMu0 f), M.innerInf f

/-- The dual value `inf_Λ sup_f L(f, Λ)` of (D). -/
noncomputable def dualValueD : EReal :=
  ⨅ (Λ : Measure ℝ) (_ : M.IsMultiplier Λ), M.outerSup Λ

/-- `f` attains the outer supremum of (D): `f ∈ Δ_{μ0}` and `inf_Λ L(f, Λ) = sup_f inf_Λ L`. -/
def PrimalOptD (f : Measure ((Θ → ℝ) × ℝ)) : Prop :=
  M.InDeltaMu0 f ∧ M.innerInf f = M.primalValueD

/-- `Λ` attains the outer minimum of (D): `Λ ∈ B(T°)` and `sup_f L(f, Λ) = inf_Λ sup_f L`. -/
def DualOptD (Λ : Measure ℝ) : Prop :=
  M.IsMultiplier Λ ∧ M.outerSup Λ = M.dualValueD

/-- "`f`, `Λ` solve (D)" (pp. 7, 15): `f` attains the outer supremum and `Λ` the outer minimum
of (D). -/
def SolvesD (f : Measure ((Θ → ℝ) × ℝ)) (Λ : Measure ℝ) : Prop :=
  M.PrimalOptD f ∧ M.DualOptD Λ

/-- `t̄ = sup{t : (μ, t) ∈ supp f}` (Appendix A.1, p. 26; Theorem 3, p. 15).

**Formalization Note.** For `f ∈ Δ_{μ0}` the set is nonempty (a probability measure on a second
countable space has a support point) and contained in `T`, so the real `sSup` is the paper's. -/
noncomputable def supTime (f : Measure ((Θ → ℝ) × ℝ)) : ℝ :=
  sSup {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)}

/-- `t̲ = inf{t : (μ, t) ∈ supp f}` (Theorem 4, p. 15); nonempty and bounded as for `supTime`. -/
noncomputable def infTime (f : Measure ((Θ → ℝ) × ℝ)) : ℝ :=
  sInf {t : ℝ | ∃ μ : Θ → ℝ, InSupport f (μ, t)}

end Model

end PersuasionStopping


