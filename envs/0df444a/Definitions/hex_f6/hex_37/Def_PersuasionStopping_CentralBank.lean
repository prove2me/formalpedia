-- Prove2me | Definitions.hex_f6.hex_37.Def_PersuasionStopping_CentralBank
-- name    : PersuasionStopping_CentralBank
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:50:21.911828+00:00
-- url     : https://prove2.me/theorems/f637a3d4-929c-5018-af2f-fbbeaa673a4b
-- title:
--   The central-bank–investor problem, tail-censorship policies and the ODE systems (2) and (8)
-- statement:
--   **Central-bank–investor problem** (§5.2, p. 18). $U(m,t)=e^{-rt}\max\{m,1/2\}$, $r>0$; $V(m,t)=(m-\underline\theta)\,t$; the prior has density $\mu$ on $[0,1]$ and CDF $M$.
--
--   **Tail-censorship** (p. 19). For thresholds $\alpha$ (nonincreasing) and $\beta$ (nondecreasing) on $[0,T^*]$ with $\alpha\le1/2\le\beta$, $\alpha(T^*)=0$, $\beta(T^*)=1$, the state is revealed at $t(\theta)=\min\{t:\alpha(t)\le\theta\le\beta(t)\}$, when the investor stops with posterior mean $\theta$; $g_{\alpha,\beta}$ is the law of $(\theta,t(\theta))$.
--
--   **ODE (2)** (p. 19): $\alpha'=-\frac{M(\alpha)+1-M(\beta)}{\mu(\alpha)(1/2-\alpha)}\,r\beta$, $\beta'=\frac{\beta-\alpha}{1/2-\alpha}\,r\beta$, with $\alpha(T^*)=0$, $\beta(T^*)=1$, $\beta(0)=\beta_0$.
--
--   **ODE (8)** (p. 45): $a'=x(a,b)=\frac{M(a)+1-M(b)}{\mu(a)(0.5-a)}\,rb$, $b'=y(a,b)=-\frac{b-a}{0.5-a}\,rb$, $a(0)=0$, $b(0)=1$, on $E=(-\epsilon,0.5)\times(0.5,1+\epsilon)$; a maximal solution on $[0,T_0)$ admits no extension in $E$.
--
--   **Formalization Note.** Densities are continuous and positive on $[0,1]$ (`IsRegularDensity`), as Lemma 8's proof uses ("µ is still continuous and bounded away from 0", p. 45); $\mu$ is extended by $\mu(0)$, $\mu(1)$ outside $[0,1]$ in (8), as in that proof. (2) is required on $(0,T^*)$ where $\alpha<1/2$, so that its division by $1/2-\alpha$ never takes Lean's value $x/0=0$.
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, §5.2, pp. 18-19; Appendix D.2, Lemma 8, p. 45

import Mathlib
import Definitions.hex_5b.hex_7b.Def_PersuasionStopping_Continuum

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

namespace CentralBank

/-- The prior CDF `M(x) = ∫_0^x μ(y) dy` of a prior with density `μ` on `[0, 1]` (p. 18). -/
noncomputable def cdfOf (dens : ℝ → ℝ) (x : ℝ) : ℝ := ∫ y in (0 : ℝ)..x, dens y

/-- The prior with density `dens` on `[0, 1]`. -/
noncomputable def priorOf (dens : ℝ → ℝ) : Measure ℝ :=
  (volume.restrict (Icc 0 1)).withDensity (fun x => ENNReal.ofReal (dens x))

/-- `dens` is a probability density on `[0, 1]` that is continuous and positive on `[0, 1]` (hence
bounded away from `0`), the regularity used in Lemma 8's proof (p. 45: "µ is still continuous and
bounded away from 0"). -/
def IsRegularDensity (dens : ℝ → ℝ) : Prop :=
  ContinuousOn dens (Icc 0 1) ∧ (∀ x ∈ Icc (0 : ℝ) 1, 0 < dens x) ∧ ∫ x in (0 : ℝ)..1, dens x = 1

/-- The central-bank–investor problem (§5.2, p. 18) on the time space `[0, Tbar]`: the investor's
`U(m, t) = e^{−rt} max{m, 1/2}` and the central bank's `V(m, t) = (m − θ̲) · t`, with prior density
`dens`. -/
noncomputable def model (Tbar r θlow : ℝ) (dens : ℝ → ℝ) : ContModel where
  Tbar := Tbar
  μ0 := priorOf dens
  U := fun m t => exp (-(r * t)) * max m (1 / 2)
  V := fun m t => (m - θlow) * t

/-- The revelation time `t(θ) = min{t ∈ [0, T*] : α(t) ≤ θ ≤ β(t)}` of a tail-censorship policy
(p. 19): the first time the state enters the expanding interval `[α(t), β(t)]`.

**Formalization Note.** For `α(T*) = 0`, `β(T*) = 1` and `θ ∈ [0, 1]` the set is nonempty and
bounded below, so `sInf` is the minimum (attained for continuous monotone thresholds). -/
noncomputable def revTime (α β : ℝ → ℝ) (Tstar θ : ℝ) : ℝ :=
  sInf {t ∈ Icc 0 Tstar | α t ≤ θ ∧ θ ≤ β t}

/-- The posterior-mean/time distribution `g_{α,β}` of the tail-censorship policy (p. 19): the state
is revealed at `t(θ)` and the investor stops then, with posterior mean `θ`; so `g` is the law of
`(θ, t(θ))` for `θ ∼ μ0`. -/
noncomputable def tailCensor (dens : ℝ → ℝ) (α β : ℝ → ℝ) (Tstar : ℝ) : Measure (ℝ × ℝ) :=
  (priorOf dens).map (fun θ => (θ, revTime α β Tstar θ))

/-- The right-hand side of `α'` in the ODE (2) (p. 19):
`−(M(α) + 1 − M(β))/(μ(α)(1/2 − α)) · r · β`. -/
noncomputable def alphaRHS (dens : ℝ → ℝ) (r a b : ℝ) : ℝ :=
  -((cdfOf dens a + 1 - cdfOf dens b) / (dens a * (1 / 2 - a))) * r * b

/-- The right-hand side of `β'` in the ODE (2) (p. 19): `(β − α)/(1/2 − α) · r · β`. -/
noncomputable def betaRHS (r a b : ℝ) : ℝ := (b - a) / (1 / 2 - a) * r * b

/-- `(α, β)` are tail-censorship thresholds on `[0, T*]` solving the ODE pair (2) (p. 19) with
terminal conditions `α(T*) = 0`, `β(T*) = 1` and initial condition `β(0) = β0`: `α` nonincreasing
and `β` nondecreasing, continuous, `α ≤ 1/2 ≤ β`, and (2) holds on `(0, T*)`, where `α < 1/2`.

**Formalization Note.** (2) divides by `1/2 − α(t)`; requiring `α(t) < 1/2` on `(0, T*)` keeps that
division from taking Lean's value `x / 0 = 0`. At `t = 0` the proof's Case 2 has `α(0) = 1/2`, so (2)
is imposed on the open interval. -/
def IsODE2Solution (dens : ℝ → ℝ) (r Tstar β0 : ℝ) (α β : ℝ → ℝ) : Prop :=
  ContinuousOn α (Icc 0 Tstar) ∧ ContinuousOn β (Icc 0 Tstar) ∧
    AntitoneOn α (Icc 0 Tstar) ∧ MonotoneOn β (Icc 0 Tstar) ∧
    (∀ t ∈ Icc 0 Tstar, α t ≤ 1 / 2 ∧ 1 / 2 ≤ β t) ∧
    (∀ t ∈ Ioo 0 Tstar, α t < 1 / 2 ∧
      HasDerivAt α (alphaRHS dens r (α t) (β t)) t ∧ HasDerivAt β (betaRHS r (α t) (β t)) t) ∧
    α Tstar = 0 ∧ β Tstar = 1 ∧ β 0 = β0

/-- The extension of the prior density outside `[0, 1]` used in Lemma 8's proof (p. 45):
`μ(m) = μ(0)` for `m < 0` and `μ(1)` for `m > 1`. -/
noncomputable def densExt (dens : ℝ → ℝ) (m : ℝ) : ℝ := dens (max 0 (min m 1))

/-- `x(a, b) = (M(a) + 1 − M(b))/(μ(a)(0.5 − a)) · r b`, the right-hand side of `a'` in (8)
(p. 45), with the extended density. -/
noncomputable def x8 (dens : ℝ → ℝ) (r a b : ℝ) : ℝ :=
  (cdfOf (densExt dens) a + 1 - cdfOf (densExt dens) b) / (densExt dens a * (0.5 - a)) * r * b

/-- `y(a, b) = −(b − a)/(0.5 − a) · r b`, the right-hand side of `b'` in (8) (p. 45). -/
noncomputable def y8 (r a b : ℝ) : ℝ := -((b - a) / (0.5 - a)) * r * b

/-- `(a, b)` solves the time-reversed system (8) (p. 45) with `a(0) = 0`, `b(0) = 1` on `[0, Tmax)`,
staying in the open set `E = (−ε, 0.5) × (0.5, 1 + ε)` of the proof. -/
def IsSol8 (dens : ℝ → ℝ) (r ε : ℝ) (a b : ℝ → ℝ) (Tmax : ℝ) : Prop :=
  a 0 = 0 ∧ b 0 = 1 ∧
    ∀ t ∈ Ico 0 Tmax, (-ε < a t ∧ a t < 0.5 ∧ 0.5 < b t ∧ b t < 1 + ε) ∧
      HasDerivWithinAt a (x8 dens r (a t) (b t)) (Ici 0) t ∧
      HasDerivWithinAt b (y8 r (a t) (b t)) (Ici 0) t

/-- `(a, b)` on `[0, Tmax)` is a maximal solution of (8) in `E` (p. 45: "Let the maximal solution of
the system of ODE with initial conditions b(0) = 1 and a(0) = 0 be defined on an interval I"):
it solves (8) and no solution in `E` on a longer interval `[0, T')` extends it. -/
def IsMaxSol8 (dens : ℝ → ℝ) (r ε : ℝ) (a b : ℝ → ℝ) (Tmax : ℝ) : Prop :=
  0 < Tmax ∧ IsSol8 dens r ε a b Tmax ∧
    ∀ T' > Tmax, ∀ a' b' : ℝ → ℝ, (∀ t ∈ Ico 0 Tmax, a' t = a t ∧ b' t = b t) →
      ¬ IsSol8 dens r ε a' b' T'

end CentralBank

end PersuasionStopping


