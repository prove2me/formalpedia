-- Prove2me | Definitions.hex_5c.hex_d2.Def_PersuasionStopping_Binary
-- name    : PersuasionStopping_Binary
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:58.023075+00:00
-- url     : https://prove2.me/theorems/5cd295a3-691e-5c29-aa26-ee0a978ff951
-- title:
--   The binary persuasion environment and the Suspense belief-time distributions
-- statement:
--   **Binary environment** (§3.1, p. 9). States $\{L,R\}$, belief $\mu=P(\theta=R)$, prior $\mu_0\in(0,1/2)$, agent utility $U(\mu,t)=\max\{\mu,1-\mu\}-t$, principal payoff $v_\ell+h_\ell(t)$ from action $\ell$ and $v_r+h_r(t)$ from $r$, so $V(\mu,t)=v_r+h_r(t)$ for $\mu>1/2$, $v_\ell+h_\ell(t)$ for $\mu<1/2$ and the larger at $\mu=1/2$. $h_\ell,h_r$ are strictly increasing, twice differentiable on $[0,\infty)$ (derivatives $h',h''$ given as functions), $h_\ell(0)=h_r(0)=0$; $\Delta v=v_r-v_\ell$, $\Delta h=h_r-h_\ell$.
--
--   **Building blocks** (pp. 10-11). $\Psi(t,t_2)=\int_t^{t_2}e^{t-s}h'_\ell(s)\,ds+e^{t-t_2}h'_r(t_2)$ (Eq. (1)); $\mu^*_{t_1}(t)=\frac{\mu_0}{2\mu_0-t_1}e^{t-t_1}$, reaching $1$ at $t_1+\log\frac{2\mu_0-t_1}{\mu_0}$; $\mu^\dagger_{t_1}(t)=1-(1-\mu^L_{t_1})e^{t-t_1}$ with $\mu^L_{t_1}=\frac{\mu_0-t_1}{1-t_1}$, reaching $0$ at $t_1+\log\frac{1-t_1}{1-\mu_0}$.
--
--   **Belief-time distributions** (pp. 10, 36, 40). With $e^{t_1-t}\,dt$ on $(t_1,t_2)$ the targeting-stage stopping density:
--   - $f^\ell_{t_1,t_2}=(1-(2\mu_0-t_1))\delta_{(0,t_1)}+(2\mu_0-t_1)e^{t_1-t}dt\otimes\delta_0+(2\mu_0-t_1)e^{t_1-t_2}\delta_{(\mu^*_{t_1}(t_2),t_2)}$ (Suspense$^{t_1}$-$\ell^{t_2}$);
--   - $f^r_{t_1,t_2}=t_1\delta_{(1,t_1)}+(1-t_1)e^{t_1-t}dt\otimes\delta_1+(1-t_1)e^{t_1-t_2}\delta_{(\mu^\dagger_{t_1}(t_2),t_2)}$ (Suspense$^{t_1}$-$r^{t_2}$);
--   - $f^{I\ell}_{t_1,t_2}=(1-p_+)\delta_{(\mu^L_{t_1},t_1)}+p_+e^{t_1-t}dt\otimes\delta_0+p_+e^{t_1-t_2}\delta_{(1,t_2)}$ with $p_+=t_1/(2e^{-t_2+t_1}-1)$ and $\mu^L_{t_1}=\frac12\frac{2\mu_0-t_1-p_+}{1-p_+}$ (footnote 11; Suspense$^{t_1}$-Inconclusive-$\ell^{t_2}$);
--   - $f^{Ir}_{t_1,t_2}=(1-q)\delta_{(\mu^R_{t_1},t_1)}+q\,e^{t_1-t}dt\otimes\delta_1+q\,e^{t_1-t_2}\delta_{(0,t_2)}$ with $q=\frac{1-2\mu_0+t_1}{2e^{-t_2+t_1}-1}$ and $\mu^R_{t_1}=\frac{\mu_0-q(1-e^{-t_2+t_1})}{1-q}$ (Suspense$^{t_1}$-Inconclusive-$r^{t_2}$).
--
--   **Formalization Note.** States are `Bool` (`true` = R) and a belief $\mu$ is the vector $(1-\mu,\mu)$. Each strategy enters only through its belief-time distribution, which is what (R) optimizes. The masses of $f^r$, $f^{Ir}$ are derived from Bayes plausibility ($E_f[\mu]=\mu_0$) and, for $f^{Ir}$, the agent's indifference at time $0$ (mirroring footnote 11); $f^{Ir}$ is "defined analogously" in the paper (p. 40, Figure 7). At $t_1=t_2=0$, $f^\ell_{0,0}$ and $f^{Ir}_{0,0}$ are the static split of the prior into beliefs $0$ and $1/2$. Masses use `ENNReal.ofReal`, which never truncates under the theorems' parameter ranges.
-- source:
--   A. Koh, S. Sanguanmoo, W. Zhong, Persuasion and Optimal Stopping, arXiv:2406.12278v4, §3.1-3.2, pp. 9-12; Appendix C.1, p. 36; Appendix C.5, pp. 40-41 and footnotes 10-11

import Mathlib
import Definitions.hex_06.hex_78.Def_PersuasionStopping_Model

open MeasureTheory Set Filter Topology Real
open scoped ENNReal

namespace PersuasionStopping

namespace Binary

/-- The belief vector of the binary environment (§3.1, p. 9): states `Θ = {L, R}` are `Bool`
with `true = R`, and the belief `μ = P(θ = R) ∈ [0, 1]` is the vector `(L ↦ 1 − μ, R ↦ μ)`. -/
def bvec (μ : ℝ) : Bool → ℝ := fun b => if b then μ else 1 - μ

/-- The binary persuasion model (§3.1, p. 9) with time space `[0, Tbar]`, prior `μ0 = μ0(R)`,
action payoffs `v_ℓ + h_ℓ(t)` and `v_r + h_r(t)` for the principal. The agent's indirect utility
is `U(μ, t) = max{μ, 1 − μ} − t` (matching the state with delay cost `c(t) = t`). The principal's
indirect utility is `V(μ, t) = v_r + h_r(t)` if `μ > 1/2`, `v_ℓ + h_ℓ(t)` if `μ < 1/2`, and the
larger of the two at `μ = 1/2`, where the agent is indifferent (definition of `V`, p. 6). -/
noncomputable def model (Tbar μ0 vl vr : ℝ) (hl hr : ℝ → ℝ) : Model Bool where
  Tbar := Tbar
  μ0 := bvec μ0
  U := fun x t => max (x true) (x false) - t
  V := fun x t =>
    if 1 / 2 < x true then vr + hr t
    else if x true < 1 / 2 then vl + hl t
    else max (vr + hr t) (vl + hl t)

/-- The standing assumptions of the binary environment (§3.1, p. 9; footnote 4) other than the
normalization `v_r ≥ v_ℓ` (a separate hypothesis of each theorem): `μ0(R) ∈ (0, 1/2)`, `h_ℓ, h_r` strictly increasing on `[0, ∞)` with `h_ℓ(0) = h_r(0) = 0`, and
differentiable twice, with first derivatives `hl1, hr1` (`h'_ℓ, h'_r`) and second derivatives
`hl2, hr2` (`h''_ℓ, h''_r`).

**Formalization Note.** Derivatives are one-sided at `0` (within `[0, ∞)`). The paper prints
"differentiable"; the second derivatives `h''` appear in conditions (c) and (d) of Theorem 2, which
presuppose them. -/
structure Env (μ0 : ℝ) (hl hr hl1 hr1 hl2 hr2 : ℝ → ℝ) : Prop where
  prior_pos : 0 < μ0
  prior_lt : μ0 < 1 / 2
  hl_mono : StrictMonoOn hl (Ici 0)
  hr_mono : StrictMonoOn hr (Ici 0)
  hl_zero : hl 0 = 0
  hr_zero : hr 0 = 0
  hl_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hl (hl1 t) (Ici 0) t
  hr_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hr (hr1 t) (Ici 0) t
  hl1_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hl1 (hl2 t) (Ici 0) t
  hr1_deriv : ∀ t, 0 ≤ t → HasDerivWithinAt hr1 (hr2 t) (Ici 0) t

/-- `Ψ(t, t2) := ∫_t^{t2} e^{t−s} h'_ℓ(s) ds + e^{t−t2} h'_r(t2)`, Eq. (1) (p. 11). -/
noncomputable def psiL (hl1 hr1 : ℝ → ℝ) (t t2 : ℝ) : ℝ :=
  (∫ s in t..t2, exp (t - s) * hl1 s) + exp (t - t2) * hr1 t2

/-- The `Ψ` of Corollary 2.1 (p. 12):
`Ψ(t1, t2) = ∫_{t1}^{t2} e^{−s+t1} h'_r(s) ds + e^{−t2+t1} h'_ℓ(t2)`. -/
noncomputable def psiR (hl1 hr1 : ℝ → ℝ) (t1 t2 : ℝ) : ℝ :=
  (∫ s in t1..t2, exp (-s + t1) * hr1 s) + exp (-t2 + t1) * hl1 t2

/-- The continuing belief of the `ℓ`-targeting stage, `μ*_{t1}(t) = μ^R_{t1} e^{t−t1}` with
`μ^R_{t1} = μ0 / (2μ0 − t1)` (p. 10). -/
noncomputable def muStar (μ0 t1 t : ℝ) : ℝ := μ0 / (2 * μ0 - t1) * exp (t - t1)

/-- `μ*_{t1}⁻¹(1) = t1 + log((2μ0 − t1)/μ0)`, the time at which `μ*_{t1}` reaches `1`
(Proposition 3's proof, p. 42). -/
noncomputable def muStarInv (μ0 t1 : ℝ) : ℝ := t1 + log ((2 * μ0 - t1) / μ0)

/-- The continuing belief of the `r`-targeting stage, `μ†_{t1}(t) = 1 − (1 − μ^L_{t1}) e^{t−t1}` with
`μ^L_{t1} = (μ0 − t1)/(1 − t1)` (p. 10). -/
noncomputable def muDag (μ0 t1 t : ℝ) : ℝ := 1 - (1 - (μ0 - t1) / (1 - t1)) * exp (t - t1)

/-- `μ†_{t1}⁻¹(0) = t1 + log((1 − t1)/(1 − μ0))`, the time at which `μ†_{t1}` reaches `0`. -/
noncomputable def muDagInv (μ0 t1 : ℝ) : ℝ := t1 + log ((1 - t1) / (1 - μ0))

/-- The stopping-time density `e^{t1−t} dt` on `(t1, t2)` of the targeting stage. -/
noncomputable def stopDensity (t1 t2 : ℝ) : Measure ℝ :=
  (volume.restrict (Ioo t1 t2)).withDensity (fun t => ENNReal.ofReal (exp (t1 - t)))

/-- The belief-time distribution `f^ℓ_{t1,t2}` of the `Suspense^{t1}-ℓ^{t2}` strategy (pp. 10, 36):
mass `1 − (2μ0 − t1)` at `(0, t1)` (L revealed at the end of suspense); density
`(2μ0 − t1) e^{t1−t}` on belief `0` for `t ∈ (t1, t2)` (L revealed during `ℓ`-targeting); mass
`(2μ0 − t1) e^{t1−t2}` at `(μ*_{t1}(t2), t2)` (stop with `r`). -/
noncomputable def fL (μ0 t1 t2 : ℝ) : Measure ((Bool → ℝ) × ℝ) :=
  ENNReal.ofReal (1 - (2 * μ0 - t1)) • Measure.dirac (bvec 0, t1) +
    ENNReal.ofReal (2 * μ0 - t1) • (stopDensity t1 t2).map (fun t => (bvec 0, t)) +
    ENNReal.ofReal ((2 * μ0 - t1) * exp (t1 - t2)) • Measure.dirac (bvec (muStar μ0 t1 t2), t2)

/-- The belief-time distribution `f^r_{t1,t2}` of the `Suspense^{t1}-r^{t2}` strategy (p. 10), by
Bayes plausibility: mass `t1` at `(1, t1)` (R revealed at the end of suspense); density
`(1 − t1) e^{t1−t}` on belief `1` for `t ∈ (t1, t2)`; mass `(1 − t1) e^{t1−t2}` at
`(μ†_{t1}(t2), t2)` (stop with `ℓ`). -/
noncomputable def fR (μ0 t1 t2 : ℝ) : Measure ((Bool → ℝ) × ℝ) :=
  ENNReal.ofReal t1 • Measure.dirac (bvec 1, t1) +
    ENNReal.ofReal (1 - t1) • (stopDensity t1 t2).map (fun t => (bvec 1, t)) +
    ENNReal.ofReal ((1 - t1) * exp (t1 - t2)) • Measure.dirac (bvec (muDag μ0 t1 t2), t2)

/-- `p₊ = t1 / (2 e^{−t2+t1} − 1)`, the continuing mass at `t1` of `Suspense^{t1}-Inconclusive-ℓ^{t2}`
(footnote 11, p. 40). -/
noncomputable def pPlus (t1 t2 : ℝ) : ℝ := t1 / (2 * exp (-t2 + t1) - 1)

/-- `μ^L_{t1} = ½ (2μ0 − t1 − p₊)/(1 − p₊)`, the stopping belief at `t1` of
`Suspense^{t1}-Inconclusive-ℓ^{t2}` (footnote 11, p. 40). -/
noncomputable def muLIncl (μ0 t1 t2 : ℝ) : ℝ :=
  (2 * μ0 - t1 - pPlus t1 t2) / (2 * (1 - pPlus t1 t2))

/-- The belief-time distribution `f^{Iℓ}_{t1,t2}` of `Suspense^{t1}-Inconclusive-ℓ^{t2}` (§C.5, p. 40):
mass `1 − p₊` at `(μ^L_{t1}, t1)` (stop with `ℓ`); the rest continues at `μ^R_{t1} = e^{−t2+t1}`, L is
revealed on `(t1, t2)` with density `p₊ e^{t1−t}` on belief `0`, and mass `p₊ e^{t1−t2}` stops at
`(1, t2)` (R fully revealed). -/
noncomputable def fIL (μ0 t1 t2 : ℝ) : Measure ((Bool → ℝ) × ℝ) :=
  ENNReal.ofReal (1 - pPlus t1 t2) • Measure.dirac (bvec (muLIncl μ0 t1 t2), t1) +
    ENNReal.ofReal (pPlus t1 t2) • (stopDensity t1 t2).map (fun t => (bvec 0, t)) +
    ENNReal.ofReal (pPlus t1 t2 * exp (t1 - t2)) • Measure.dirac (bvec 1, t2)

/-- The continuing mass at `t1` of `Suspense^{t1}-Inconclusive-r^{t2}`,
`q = (1 − 2μ0 + t1)/(2 e^{−t2+t1} − 1)`, from the agent's indifference at time `0` (the mirror of
footnote 11). -/
noncomputable def qPlus (μ0 t1 t2 : ℝ) : ℝ := (1 - 2 * μ0 + t1) / (2 * exp (-t2 + t1) - 1)

/-- The stopping belief at `t1` of `Suspense^{t1}-Inconclusive-r^{t2}`, from Bayes plausibility:
`(μ0 − q (1 − e^{−t2+t1}))/(1 − q)`. -/
noncomputable def muRIncl (μ0 t1 t2 : ℝ) : ℝ :=
  (μ0 - qPlus μ0 t1 t2 * (1 - exp (-t2 + t1))) / (1 - qPlus μ0 t1 t2)

/-- The belief-time distribution `f^{Ir}_{t1,t2}` of `Suspense^{t1}-Inconclusive-r^{t2}` ("defined
analogously", §C.5, p. 40, Figure 7), keeping `μ0(R) < 1/2`: mass `1 − q` stops with `r` at
`(μ^R_{t1}, t1)`; the rest continues at `μ^L_{t1} = 1 − e^{−t2+t1}`, R is revealed on `(t1, t2)` with
density `q e^{t1−t}` on belief `1`, and mass `q e^{t1−t2}` stops at `(0, t2)` (L fully revealed). -/
noncomputable def fIR (μ0 t1 t2 : ℝ) : Measure ((Bool → ℝ) × ℝ) :=
  ENNReal.ofReal (1 - qPlus μ0 t1 t2) • Measure.dirac (bvec (muRIncl μ0 t1 t2), t1) +
    ENNReal.ofReal (qPlus μ0 t1 t2) • (stopDensity t1 t2).map (fun t => (bvec 1, t)) +
    ENNReal.ofReal (qPlus μ0 t1 t2 * exp (t1 - t2)) • Measure.dirac (bvec 0, t2)

end Binary

end PersuasionStopping


