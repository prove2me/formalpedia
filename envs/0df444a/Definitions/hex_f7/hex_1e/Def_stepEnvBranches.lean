-- Prove2me | Definitions.hex_f7.hex_1e.Def_stepEnvBranches
-- name    : stepEnvBranches
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-08T20:03:07.896488+00:00
-- url     : https://prove2.me/theorems/f71ee3bd-0d6a-594c-9363-375912558441
-- title:
--   Branches of the patience-two envelope integrand
-- statement:
--   The two branches and a mixture of the envelope integrand `stepEnvIntegrand` for the patience-two step lemma.
--
--   **Notation.** As in `stepEnvIntegrand`, fix the largest edge $(a,p)$, the totals $K,R$ and $v\in[0,1]$. Put $\kappa=a/(1-pa/2)$, $K_r=K-\kappa$, $R_r=R-(1-p)\kappa$ and $\bar a=\min\{a,K_r\}$. Let $Q_{\mathrm{lo}},Q_{\mathrm{hi}}$ be the survival envelopes, $h_\ell,h_1,h_u$ the hazard envelopes, and
--   $$\alpha=(1-p)(a-\kappa e^{-v\kappa}),\qquad\beta=1-va-e^{-v\kappa}.$$
--
--   **Definitions.**
--   1. The coupled branch is $\mathcal E_1=\min\{Q_{\mathrm{lo}}g_1,\,Q_{\mathrm{hi}}g_1\}$, where $g_1=\alpha+R_r\min\{h_\ell\beta,h_1\beta\}$.
--   2. The decoupled branch is $\mathcal E_2=\min\{Q_{\mathrm{lo}}\alpha,\,Q_{\mathrm{hi}}\alpha\}+R_r\min\{Q_{\mathrm{lo}}h_\ell\beta,\,Q_{\mathrm{hi}}h_u\beta\}$.
--   3. Given a reference value $R_{\mathrm{ref}}$, the mixture equals $\mathcal E_1(R)$ at those $v$ with $v\bar a\le 0.99$ and $\mathcal E_2(R_{\mathrm{ref}})\le\mathcal E_1(R_{\mathrm{ref}})$, and equals $\mathcal E_2(R)$ at all other $v$.
--
--   The envelope integrand is $\max\{\mathcal E_1,\mathcal E_2\}$, recorded by the lemma `stepEnvIntegrand_eq_max`.
--
--   **Role.** Only $R_r$ depends on $R$; all other ingredients depend only on $(a,p,K,v)$. Hence $\mathcal E_1$ is concave in $R$, $\mathcal E_2$ is affine in $R$, and the mixture (whose branch choice does not depend on $R$) is concave in $R$. This is what allows the four-parameter envelope inequality to be reduced to the endpoints of the admissible $R$-range.
-- source:
--   Brubach, Grammel, Ma, Srinivasan 2021, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Theorem 1 (attenuation analysis of the patience-two side probability); branches of the envelope integrand stepEnvIntegrand introduced for this formalization

import Mathlib
import Definitions.hex_3f.hex_55.Def_stepEnvIntegrand

namespace OfflineStochMatch.Attenuation

/-- First (coupled) branch of `stepEnvIntegrand`. -/
noncomputable def stepEnvB1 (a p K R v : ℝ) : ℝ :=
  let κ := a / (1 - p * a / 2)
  let Kr := K - κ
  let Rr := R - (1 - p) * κ
  let ab := min a Kr
  let m := v + Real.log (1 - v * ab) / ab
  let M := v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4
  let Qlo := Real.exp (-(v * Kr) + m * Kr)
  let Qhi := Real.exp (-(v * Kr) + M * Kr)
  let hl := min 1 ((1 - ab / 2) / (1 - v * ab))
  let hu1 := 1 / (1 - v * ab)
  let α := (1 - p) * (a - κ * Real.exp (-(v * κ)))
  let β := 1 - v * a - Real.exp (-(v * κ))
  let g1 := α + Rr * min (hl * β) (hu1 * β)
  min (Qlo * g1) (Qhi * g1)

/-- Second (decoupled) branch of `stepEnvIntegrand`. -/
noncomputable def stepEnvB2 (a p K R v : ℝ) : ℝ :=
  let κ := a / (1 - p * a / 2)
  let Kr := K - κ
  let Rr := R - (1 - p) * κ
  let ab := min a Kr
  let m := v + Real.log (1 - v * ab) / ab
  let M := v * ab / 2 * (1 - v) + v ^ 2 * ab ^ 2 / 4
  let Qlo := Real.exp (-(v * Kr) + m * Kr)
  let Qhi := Real.exp (-(v * Kr) + M * Kr)
  let hl := min 1 ((1 - ab / 2) / (1 - v * ab))
  let hu1 := 1 / (1 - v * ab)
  let hu := min hu1 (Real.exp (max (v - M) 0 * (ab / (1 - ab / 2))))
  let α := (1 - p) * (a - κ * Real.exp (-(v * κ)))
  let β := 1 - v * a - Real.exp (-(v * κ))
  min (Qlo * α) (Qhi * α) + Rr * min (Qlo * hl * β) (Qhi * hu * β)

/-- Mixture used on `1 < R`: the first branch where it beats the second at the reference
value `Rm` and `v · min a (K - κ) ≤ 99/100`, the second branch elsewhere. -/
noncomputable def stepEnvMix (a p K R Rm v : ℝ) : ℝ :=
  if v * min a (K - a / (1 - p * a / 2)) ≤ 99 / 100 ∧ stepEnvB2 a p K Rm v ≤ stepEnvB1 a p K Rm v
  then stepEnvB1 a p K R v else stepEnvB2 a p K R v

theorem stepEnvIntegrand_eq_max (a p K R v : ℝ) :
    stepEnvIntegrand a p K R v = max (stepEnvB1 a p K R v) (stepEnvB2 a p K R v) := rfl

end OfflineStochMatch.Attenuation


