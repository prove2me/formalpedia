-- Prove2me | Definitions.hex_e4.hex_4d.Def_ScreeningFrontiers_Mechanisms
-- name    : ScreeningFrontiers_Mechanisms
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:59:07.583488+00:00
-- url     : https://prove2.me/theorems/e44d0ab8-7c4a-5ad4-bf4b-7c19d23196de
-- title:
--   Mechanisms, IC/IR, objective, optimal menus and the main model (§2)
-- statement:
--   A (direct) mechanism maps a report $t$ to an allocation and a payment. Given a value $u(x,t)$ and a type set $T$: **IC** means $u(x(t),t)-p(t)\ge u(x(\hat t),t)-p(\hat t)$ for all $t,\hat t\in T$; **downward IC** keeps only $\hat t<t$; **IR** means $u(x(t),t)-p(t)\ge0$. The principal's objective is $E_\mu[\lambda(t)(u(x(t),t)-p(t))+p(t)]$; the generalized quasilinear objective is $E_\mu[V(x(t),t)+W(t)p(t)]$. A feasible mechanism is measurable (with integrable value and payment), maps $T$ into the allocation set, and is IC and IR. A stochastic mechanism assigns lotteries $a(t)\in\Delta(X)$, valued by expected utility $u(a,t)=E_{x\sim a}u(x,t)$. A menu $Y$ is **optimal** if some feasible mechanism using only $Y$ attains the maximum over all feasible mechanisms into $X$; it is **optimal among stochastic mechanisms** if some feasible deterministic mechanism using only $Y$ is at least as good as every feasible stochastic mechanism into $\Delta(X)$. $V(Y)$ and $V(\Delta(Y))$ are the corresponding suprema (in $\overline{\mathbb R}$). Redistributive weights: $\lambda$ continuous, nonnegative, nonincreasing on $T$, $E[\lambda]\le1$. Admissible type distributions: a continuous positive density $f$ on $[\underline t,\overline t]$, $\underline t<\overline t$. The main model (`IsScreeningModel`): the allocation space contains an isolated outside option $o$ with $v(o,\cdot)=0$; $v$ is continuous on $X\times T$, differentiable in $t$ with continuous derivative $v_t$, and strictly increasing in $t$ for $x\ne o$.
-- source:
--   Frank Yang, Screening Frontiers, arXiv:2602.20087v2, Section 2, pp. 10–11; Section 4, pp. 22, 27; Appendix A.1.5, p. 56; A.2.2, p. 62

import Mathlib

open MeasureTheory Set

namespace ScreeningFrontiers

/-- A direct-revelation mechanism (Frank Yang, *Screening Frontiers*, arXiv:2602.20087v2, Section 2,
p. 10): a report `t` is mapped to an allocation `alloc t` and a payment `pay t`. A stochastic
mechanism is a mechanism whose allocation type is `Measure A` (a lottery over allocations).

**Formalization Note.** Both maps are defined on all of `ℝ`; only their values on the type space
matter. -/
structure Mech (A : Type*) where
  /-- the allocation assigned to a report -/
  alloc : ℝ → A
  /-- the payment charged to a report -/
  pay : ℝ → ℝ

variable {A : Type*}

/-- Incentive compatibility on the type space `T` (arXiv:2602.20087v2, p. 10):
`u(x(t),t) − p(t) ≥ u(x(t̂),t) − p(t̂)` for all `t, t̂ ∈ T`. -/
def IC (u : A → ℝ → ℝ) (T : Set ℝ) (m : Mech A) : Prop :=
  ∀ t ∈ T, ∀ s ∈ T, u (m.alloc s) t - m.pay s ≤ u (m.alloc t) t - m.pay t

/-- Downward incentive compatibility (arXiv:2602.20087v2, Section 4, p. 22): only the constraints
of a type `t` mimicking a lower type `t̂ < t`. -/
def DownwardIC (u : A → ℝ → ℝ) (T : Set ℝ) (m : Mech A) : Prop :=
  ∀ t ∈ T, ∀ s ∈ T, s < t → u (m.alloc s) t - m.pay s ≤ u (m.alloc t) t - m.pay t

/-- Individual rationality (arXiv:2602.20087v2, p. 10): `u(x(t),t) − p(t) ≥ 0` for all `t ∈ T`. -/
def IR (u : A → ℝ → ℝ) (T : Set ℝ) (m : Mech A) : Prop :=
  ∀ t ∈ T, 0 ≤ u (m.alloc t) t - m.pay t

/-- The principal's objective (arXiv:2602.20087v2, p. 11): the weighted sum of welfare and revenue
`E[λ(t)(u(x(t),t) − p(t))] + E[p(t)]` under the type distribution `μ`. -/
noncomputable def objective (u : A → ℝ → ℝ) (μ : Measure ℝ) (lam : ℝ → ℝ) (m : Mech A) : ℝ :=
  ∫ t, (lam t * (u (m.alloc t) t - m.pay t) + m.pay t) ∂μ

/-- The generalized quasilinear objective (arXiv:2602.20087v2, Section 4.3, p. 27):
`E[V(x(t),t) + W(t)·p(t)]` for an ex post objective `V(x,t) + W(t)·p`. For a stochastic mechanism
take `U := lotteryValue V`, i.e. `E_t E_{x∼a(t)}[V(x,t)] + E_t[W(t)p(t)]`. -/
noncomputable def genObjective (U : A → ℝ → ℝ) (W : ℝ → ℝ) (μ : Measure ℝ) (m : Mech A) : ℝ :=
  ∫ t, (U (m.alloc t) t + W t * m.pay t) ∂μ

/-- Measurability of a mechanism (arXiv:2602.20087v2, p. 10: "a measurable map") together with
integrability of the agent's value and of the payment under `μ`.

**Formalization Note.** The integrability clauses make the objective a genuine Lebesgue integral.
They hold for every mechanism the paper considers: for a mechanism satisfying IR and downward IC
with `u` nondecreasing in `t`, the indirect utility is monotone and bounded, hence the payment is
bounded. -/
def Regular [MeasurableSpace A] (u : A → ℝ → ℝ) (μ : Measure ℝ) (m : Mech A) : Prop :=
  Measurable m.alloc ∧ Measurable m.pay ∧ Integrable (fun t => u (m.alloc t) t) μ ∧
    Integrable m.pay μ

/-- The mechanism only assigns allocations in `X` to types in `T`. -/
def RangeIn (T : Set ℝ) (X : Set A) (m : Mech A) : Prop :=
  ∀ t ∈ T, m.alloc t ∈ X

/-- A feasible deterministic mechanism with allocations in `X`: regular, IC and IR on `T`
(arXiv:2602.20087v2, p. 10). -/
def Feasible [MeasurableSpace A] (u : A → ℝ → ℝ) (T : Set ℝ) (X : Set A) (μ : Measure ℝ)
    (m : Mech A) : Prop :=
  Regular u μ m ∧ RangeIn T X m ∧ IC u T m ∧ IR u T m

/-- A type distribution on `T`: a (Borel) probability measure on `ℝ` concentrated on `T`. -/
def IsTypeDistribution (T : Set ℝ) (μ : Measure ℝ) : Prop :=
  IsProbabilityMeasure μ ∧ μ Tᶜ = 0

/-- Redistributive welfare weights (arXiv:2602.20087v2, p. 11): `λ` is continuous and nonnegative
on `T`, nonincreasing in `t`, and `E[λ(t)] ≤ 1`. -/
def IsRedistributive (T : Set ℝ) (μ : Measure ℝ) (lam : ℝ → ℝ) : Prop :=
  ContinuousOn lam T ∧ (∀ t ∈ T, 0 ≤ lam t) ∧ AntitoneOn lam T ∧ ∫ t, lam t ∂μ ≤ 1

/-- The admissible type distributions of the main model (arXiv:2602.20087v2, p. 10): types lie in
`T = [t̲, t̄]` with `t̲ < t̄` and have a continuously differentiable CDF `F` with a positive density
`f`; i.e. `f` is continuous and positive on `[t̲, t̄]` and integrates to one. -/
def IsAdmissibleDensity (tl th : ℝ) (f : ℝ → ℝ) : Prop :=
  tl < th ∧ ContinuousOn f (Icc tl th) ∧ (∀ t ∈ Icc tl th, 0 < f t) ∧
    ∫ t in Icc tl th, f t = 1

/-- The type distribution with density `f` on `[t̲, t̄]`. -/
noncomputable def densityMeasure (tl th : ℝ) (f : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc tl th)).withDensity (fun t => ENNReal.ofReal (f t))

/-- The CDF `F(t) = ∫_{t̲}^{t} f` of the density `f`. -/
noncomputable def densityCDF (tl : ℝ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∫ s in tl..t, f s

/-- The inverse CDF `F⁻¹(s)`: a type `t ∈ [t̲, t̄]` with `F(t) = s` (unique for `s ∈ [0,1]` because
`F` is a continuous, strictly increasing bijection `[t̲, t̄] → [0,1]` when `f` is admissible). -/
noncomputable def cdfInv (tl th : ℝ) (f : ℝ → ℝ) (s : ℝ) : ℝ :=
  Function.invFunOn (densityCDF tl f) (Icc tl th) s

/-- The value of a lottery under expected utility (arXiv:2602.20087v2, p. 11 and Lemma 1, p. 24):
`u(a,t) := E_{x∼a}[u(x,t)]`. -/
noncomputable def lotteryValue [MeasurableSpace A] (u : A → ℝ → ℝ) (a : Measure A) (t : ℝ) : ℝ :=
  ∫ x, u x t ∂a

/-- `a ∈ ∆(X)`: a probability measure concentrated on `X`. -/
def IsLotteryOn [MeasurableSpace A] (X : Set A) (a : Measure A) : Prop :=
  IsProbabilityMeasure a ∧ a Xᶜ = 0

/-- A feasible stochastic mechanism `T → ∆(X) × ℝ` (arXiv:2602.20087v2, p. 11): regular, IC and IR
under expected utility, with every assigned lottery in `∆(X)`. -/
def StochFeasible [MeasurableSpace A] (u : A → ℝ → ℝ) (T : Set ℝ) (X : Set A) (μ : Measure ℝ)
    (m : Mech (Measure A)) : Prop :=
  Regular (lotteryValue u) μ m ∧ (∀ t ∈ T, IsLotteryOn X (m.alloc t)) ∧
    IC (lotteryValue u) T m ∧ IR (lotteryValue u) T m

/-- `Y` is an optimal menu (arXiv:2602.20087v2, p. 11): some feasible mechanism using only
allocations in `Y` attains the maximum of the objective over all feasible mechanisms into the
allocation space `X`. Existence of the maximizer is part of the definition. -/
def OptimalMenu [MeasurableSpace A] (u : A → ℝ → ℝ) (T : Set ℝ) (X : Set A) (μ : Measure ℝ)
    (lam : ℝ → ℝ) (Y : Set A) : Prop :=
  ∃ m : Mech A, Feasible u T (Y ∩ X) μ m ∧
    ∀ m' : Mech A, Feasible u T X μ m' → objective u μ lam m' ≤ objective u μ lam m

/-- `Y` is optimal among stochastic mechanisms (arXiv:2602.20087v2, p. 11): some feasible
deterministic mechanism using only allocations in `Y` is optimal among all feasible stochastic
mechanisms `T → ∆(X) × ℝ`. -/
def OptimalAmongStochastic [MeasurableSpace A] (u : A → ℝ → ℝ) (T : Set ℝ) (X : Set A)
    (μ : Measure ℝ) (lam : ℝ → ℝ) (Y : Set A) : Prop :=
  ∃ m : Mech A, Feasible u T (Y ∩ X) μ m ∧
    ∀ m' : Mech (Measure A), StochFeasible u T X μ m' →
      objective (lotteryValue u) μ lam m' ≤ objective u μ lam m

/-- The optimal value `V(Y) := sup_{(x,p) IC, IR, Ran(x) ⊆ Y} Objective(x,p)`
(arXiv:2602.20087v2, Appendix A.1.5, p. 56), computed in `EReal` (`⊥` for no feasible mechanism,
`⊤` if unbounded). -/
noncomputable def menuValue [MeasurableSpace A] (u : A → ℝ → ℝ) (T : Set ℝ) (μ : Measure ℝ)
    (lam : ℝ → ℝ) (Y : Set A) : EReal :=
  ⨆ (m : Mech A) (_ : Feasible u T Y μ m), ((objective u μ lam m : ℝ) : EReal)

/-- The stochastic optimal value `V(∆(Y)) := sup_{(a,p) IC, IR, Ran(a) ⊆ ∆(Y)} Objective(a,p)`
(arXiv:2602.20087v2, Appendix A.2.2, p. 62), in `EReal`. -/
noncomputable def stochMenuValue [MeasurableSpace A] (u : A → ℝ → ℝ) (T : Set ℝ) (μ : Measure ℝ)
    (lam : ℝ → ℝ) (Y : Set A) : EReal :=
  ⨆ (m : Mech (Measure A)) (_ : StochFeasible u T Y μ m),
    ((objective (lotteryValue u) μ lam m : ℝ) : EReal)

/-- The standing assumptions of the main model (arXiv:2602.20087v2, Section 2, p. 10) on the value
`v : X → ℝ → ℝ` of the (augmented) allocation space `X`: types form `T = [t̲, t̄]` with `t̲ < t̄`;
the outside option `o` (the paper's `∅`) is an isolated point of `X` with value `0`; `v` is
continuous on `X × T`; `v` is differentiable in `t` with derivative `v_t = vt` continuous on
`X × T` (one-sided at the endpoints); and `v(x,·)` is strictly increasing for `x ≠ ∅`.

**Formalization Note.** Compactness and metrizability of `X` are instance arguments of the
theorems. `X` here already contains the outside option. -/
def IsScreeningModel {X : Type*} [TopologicalSpace X] (tl th : ℝ) (o : X)
    (v vt : X → ℝ → ℝ) : Prop :=
  tl < th ∧ IsOpen ({o} : Set X) ∧ (∀ t, v o t = 0) ∧
    ContinuousOn (fun z : X × ℝ => v z.1 z.2) (univ ×ˢ Icc tl th) ∧
    ContinuousOn (fun z : X × ℝ => vt z.1 z.2) (univ ×ˢ Icc tl th) ∧
    (∀ x, ∀ t ∈ Icc tl th, HasDerivWithinAt (v x) (vt x t) (Icc tl th) t) ∧
    (∀ x, x ≠ o → StrictMonoOn (v x) (Icc tl th))

end ScreeningFrontiers


