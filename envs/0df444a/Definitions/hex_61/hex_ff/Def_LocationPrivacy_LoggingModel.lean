-- Prove2me | Definitions.hex_61.hex_ff.Def_LocationPrivacy_LoggingModel
-- name    : LocationPrivacy_LoggingModel
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:57:30.564636+00:00
-- url     : https://prove2.me/theorems/61ff610b-20f9-5267-b9ed-75986f684124
-- title:
--   Logged impressions, click reward, Assumptions 1–3, the Step 6 click-mean premise and the IPS estimator (§5.2–§5.3, App. C.1)
-- statement:
--   On a probability space, impression $i$ carries covariates $X_i$, latent type $\omega_i$, logged action $A_i$ and binary potential clicks $Y_i(a)$; the observed click is $Y_i=Y_i(A_i)$. `IsLoggingDGP` says the records are i.i.d., $A\mid X\sim\pi^D(\cdot\mid X)$ for the logging kernel $\pi^D$, clicks are in $\{0,1\}$, and $c(a,\omega)$ is a version of $\Pr(Y(a)=1\mid\omega)$; the click reward is $r(a,\omega)=v(a)c(a,\omega)$. Conditional independence is defined through conditional expectations of indicators. Overlap: $\pi^D(\pi(x)\mid x)>0$ for all $x$; Unconfoundedness: $Y(a)\perp A\mid X$ for all $a$; optimality under $X$: $\pi(x)$ maximizes $E_{\omega\sim q_x}[r(a,\omega)]$ for $p_X$-a.e. $x$; Step 6 identity (`ClickMeanThroughType`): $E[Y(a)\mid X]=E[c(a,\omega)\mid X]$ a.s. for every $a$ with $v(a)\ne0$. The IPS estimator is $\hat V_N(\pi)=\frac1N\sum_{i<N}\mathbb 1[A_i=\pi(X_i)]/\pi^D(A_i\mid X_i)\cdot v(A_i)Y_i$.
-- source:
--   Mosaffa and Rafieian, The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization, arXiv:2603.12374v1, §5.2, p. 16; §5.3, pp. 18–19; Assumptions 1–3, p. 19; App. C.1, pp. xi–xii (PDF 16, 18–19, 47–48)

import Mathlib
import Definitions.hex_8d.hex_2a.Def_LocationPrivacy_DecisionProblem

open MeasureTheory ProbabilityTheory

namespace LocationPrivacy

/-! # Logged impressions, click rewards and the IPS estimator (§5.2–§5.3, App. C.1)

Mosaffa and Rafieian, *The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization*,
arXiv:2603.12374v1, §5.2 (p. 16), §5.3 (pp. 18–19) and Web Appendix C.1 (pp. xi–xii, PDF 47–48).

On a probability space `(S, P)` impression `i` (indexed from `0`; the paper's impression `i + 1`)
carries the covariates `X i`, the latent user type `W i` (the paper's `ω_i`), the logged action
`Act i` (the paper's `A_i`) and the potential click outcomes `Yp i · a = Y_i(a) ∈ {0, 1}`, `a ∈ A`.
The observed click is `Y_i = Y_i(A_i)` (consistency, Step 5). The records
`(X_i, ω_i, A_i, (Y_i(a))_a)` are i.i.d. (Step 1), the logged action follows the logging policy
`π^D`, a Markov kernel from `𝒳` to `A`: `A | X ∼ π^D(· | X)`. The click reward of §5.2 is
`r(a, ω) = v(a) · Pr(Y(a) = 1 | ω)`, `v(a) ≥ 0` the per-click value; the click function `c a ω` is a
version of `Pr(Y(a) = 1 | ω)`.

**Formalization Note.**
* `Pr(Y = 1 | A = a, ω)` (PDF 16) is read through potential outcomes as `Pr(Y(a) = 1 | ω)`, which
  is how Step 6 (PDF 47) uses it.
* Conditional independence `U ⊥ V | m` is stated through conditional expectations of indicators
  (`CondIndepGiven`): for all measurable `B, C`,
  `P(U ∈ B, V ∈ C | m) = P(U ∈ B | m) · P(V ∈ C | m)` a.s., together with `m ≤` the ambient
  σ-algebra (so that the conditional expectations are not Mathlib's junk value `0`). This is the
  textbook definition and agrees with Mathlib's `CondIndepFun` when the latter is available
  (standard Borel sample spaces); it needs no condition on `S`.
* The IPS weight `𝕀[A_i = π(X_i)] / π^D(A_i | X_i)` is written with Lean's `x / 0 = 0`; every
  theorem using it assumes overlap (Assumption 1), so the division by `0` never occurs on a term
  whose indicator is `1`. -/

variable {S 𝒳 Ω A : Type*} [MeasurableSpace S] [MeasurableSpace 𝒳] [MeasurableSpace Ω]
  [MeasurableSpace A]

/-- Conditional independence of `f` and `g` given the σ-algebra `m` under `P`:
`m` is a sub-σ-algebra and `P(f ∈ B, g ∈ C | m) = P(f ∈ B | m) P(g ∈ C | m)` a.s. for all
measurable `B, C`. -/
def CondIndepGiven {S' β γ : Type*} {mS : MeasurableSpace S'} [MeasurableSpace β]
    [MeasurableSpace γ] (m : MeasurableSpace S') (f : S' → β) (g : S' → γ) (P : @Measure S' mS) :
    Prop :=
  m ≤ mS ∧
    ∀ B : Set β, ∀ C : Set γ, MeasurableSet B → MeasurableSet C →
      condExp m P ((f ⁻¹' B ∩ g ⁻¹' C).indicator (fun _ => (1 : ℝ))) =ᵐ[P]
        condExp m P ((f ⁻¹' B).indicator (fun _ => (1 : ℝ))) *
          condExp m P ((g ⁻¹' C).indicator (fun _ => (1 : ℝ)))

/-- The record `(X_i, ω_i, A_i, (Y_i(a))_{a ∈ A})` of impression `i`. -/
def record (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ) (i : ℕ)
    (s : S) : 𝒳 × Ω × A × (A → ℝ) :=
  (X i s, W i s, Act i s, Yp i s)

/-- The observed click `Y_i = Y_i(A_i)` (consistency, Step 5, PDF 47). -/
def obsOutcome (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ) (i : ℕ) (s : S) : ℝ :=
  Yp i s (Act i s)

/-- The joint law `p` of `(X, ω)` (that of impression `0`; all impressions share it). -/
noncomputable def jointLaw (P : Measure S) (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) : Measure (𝒳 × Ω) :=
  P.map fun s => (X 0 s, W 0 s)

/-- The logging propensity `π^D(a | x)` of the logging kernel `π^D`. -/
noncomputable def propensity (πD : Kernel 𝒳 A) (x : 𝒳) (a : A) : ℝ :=
  (πD x {a}).toReal

/-- The click reward `r(a, ω) = v(a) · Pr(Y(a) = 1 | ω)` (§5.2, PDF 16), from a click function
`c a ω = Pr(Y(a) = 1 | ω)`. -/
def clickReward (v : A → ℝ) (c : A → Ω → ℝ) (a : A) (ω : Ω) : ℝ :=
  v a * c a ω

/-- The data-generating process of the logged impressions (§5.3 and App. C.1, Steps 1 and 5,
PDF 19, 47), with logging kernel `π^D` and click function `c`:
* `P` is a probability measure and every `X i`, `W i`, `Act i`, `Yp i` is measurable;
* the records `(X_i, ω_i, A_i, (Y_i(a))_a)` are independent and identically distributed;
* `π^D` is a Markov kernel and `A | X ∼ π^D(· | X)`: the law of `(X_0, A_0)` is `P_{X_0} ⊗ π^D`;
* the potential clicks are binary, `Y_i(a) ∈ {0, 1}`;
* for each `a`, `c a` is measurable and `c a (ω_0)` is a version of `Pr(Y_0(a) = 1 | ω_0)`. -/
structure IsLoggingDGP (P : Measure S) (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) (Act : ℕ → S → A)
    (Yp : ℕ → S → A → ℝ) (πD : Kernel 𝒳 A) (c : A → Ω → ℝ) : Prop where
  isProb : IsProbabilityMeasure P
  measurable_X : ∀ i, Measurable (X i)
  measurable_W : ∀ i, Measurable (W i)
  measurable_Act : ∀ i, Measurable (Act i)
  measurable_Yp : ∀ i, Measurable (Yp i)
  indep : iIndepFun (fun i => record X W Act Yp i) P
  identDistrib : ∀ i, IdentDistrib (record X W Act Yp i) (record X W Act Yp 0) P P
  markov : IsMarkovKernel πD
  logging : P.map (fun s => (X 0 s, Act 0 s)) = (P.map (X 0)).compProd πD
  binary : ∀ i s a, Yp i s a = 0 ∨ Yp i s a = 1
  click : ∀ a, Measurable (c a) ∧
    (fun s => c a (W 0 s)) =ᵐ[P] P[fun s => Yp 0 s a | MeasurableSpace.comap (W 0) inferInstance]

/-- **Assumption 1 (Overlap)** (PDF 19) for a deterministic target policy `π`, whose propensity is
`π(a | x) = 𝕀[a = π(x)]`: for all `x`, `π^D(π(x) | x) > 0`. -/
def Overlap (πD : Kernel 𝒳 A) (π : 𝒳 → A) : Prop :=
  ∀ x, 0 < propensity πD x (π x)

/-- **Assumption 2 (Unconfoundedness)** (PDF 19): `Y(a) ⊥ A | X` for all `a ∈ A`. -/
def Unconfounded (P : Measure S) (X : ℕ → S → 𝒳) (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ) :
    Prop :=
  ∀ a, CondIndepGiven (MeasurableSpace.comap (X 0) inferInstance) (fun s => Yp 0 s a) (Act 0) P

/-- The identity of Step 6 of the proof of Proposition 1 (PDF 47), as a premise: for every action
`a` with `v(a) ≠ 0`, `E[Y(a) | X] = E[c(a, ω) | X]` almost surely, i.e.
`v(a) E[Y(a) | X = x] = v(a) ∑_ω Pr(Y = 1 | a, ω) q_x(ω)`: given the covariates, the mean click of
action `a` is the posterior average of the type-level click probability. It holds in particular
when clicks depend on the covariates only through the latent type (`Y(a) ⊥ X | ω`). The paper
asserts it without a hypothesis that implies it; it is the source correction of this mission. -/
def ClickMeanThroughType (P : Measure S) (X : ℕ → S → 𝒳) (W : ℕ → S → Ω) (Yp : ℕ → S → A → ℝ)
    (v : A → ℝ) (c : A → Ω → ℝ) : Prop :=
  ∀ a, v a ≠ 0 →
    P[fun s => Yp 0 s a | MeasurableSpace.comap (X 0) inferInstance] =ᵐ[P]
      P[fun s => c a (W 0 s) | MeasurableSpace.comap (X 0) inferInstance]

/-- **Assumption 3 (Policy optimality under X)**, its conclusion (the part Step 8, PDF 48, uses):
for `p_X`-almost every `x`, `π(x)` maximizes the posterior expected reward
`a ↦ E_{ω∼q_x}[r(a, ω)]`. -/
def OptimalUnderX (p : Measure (𝒳 × Ω)) (q : Kernel 𝒳 Ω) (r : A → Ω → ℝ) (π : 𝒳 → A) : Prop :=
  ∀ᵐ x ∂p.fst, ∀ a, postReward q r a x ≤ postReward q r (π x) x

open Classical in
/-- The IPS summand of impression `i`: `𝕀[A_i = π(X_i)] / π^D(A_i | X_i) · v(A_i) Y_i`. -/
noncomputable def ipsTerm (π : 𝒳 → A) (πD : Kernel 𝒳 A) (v : A → ℝ) (X : ℕ → S → 𝒳)
    (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ) (i : ℕ) (s : S) : ℝ :=
  (if Act i s = π (X i s) then (1 : ℝ) else 0) / propensity πD (X i s) (Act i s) *
    v (Act i s) * obsOutcome Act Yp i s

/-- The **IPS estimator** (PDF 19; App. C.1, PDF 47) from the first `N` logged impressions:
`V̂(π) = (1/N) ∑_{i=1}^{N} 𝕀[A_i = π(X_i)] / π^D(A_i | X_i) · v(A_i) Y_i`
(here the impressions are indexed `0, …, N − 1`). -/
noncomputable def ipsEstimator (π : 𝒳 → A) (πD : Kernel 𝒳 A) (v : A → ℝ) (X : ℕ → S → 𝒳)
    (Act : ℕ → S → A) (Yp : ℕ → S → A → ℝ) (N : ℕ) (s : S) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ipsTerm π πD v X Act Yp i s

end LocationPrivacy


