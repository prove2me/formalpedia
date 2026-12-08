-- Prove2me | Definitions.hex_3f.hex_55.Def_stepEnvIntegrand
-- name    : stepEnvIntegrand
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-08T19:20:16.62531+00:00
-- url     : https://prove2.me/theorems/3f555896-ade9-5834-913a-4e3c94afbaa9
-- title:
--   Envelope integrand for the patience-two step lemma
-- statement:
--   Envelope lower bound for the integrand of the patience-two Poissonization step lemma (the Δ-form of `side_lc_two_step_ibp`).
--
--   **Parameters.** The largest edge has weight $a$ and patience parameter $p$; $K$ and $R$ are the total masses of the configuration, and $v\in[0,1]$ is the integration variable. Put
--   $$\kappa=\frac{a}{1-pa/2},\qquad K_r=K-\kappa,\qquad R_r=R-(1-p)\kappa,\qquad \bar a=\min\{a,K_r\},$$
--   so $K_r$ and $R_r$ are the masses of the *rest* of the configuration and $\bar a$ bounds every remaining edge weight.
--
--   **Survival envelope.** With
--   $$m(v)=v+\frac{\log(1-v\bar a)}{\bar a},\qquad M(v)=\frac{v\bar a(1-v)}{2}+\frac{v^2\bar a^2}{4},$$
--   set $Q_{\mathrm{lo}}=e^{-vK_r+m(v)K_r}$ and $Q_{\mathrm{hi}}=e^{-vK_r+M(v)K_r}$. These bracket the survival function $e^{-vK_c}\prod_{g\ne f}(1-va_g)$ of the rest.
--
--   **Hazard envelope.** Set
--   $$h_\ell=\min\Big\{1,\frac{1-\bar a/2}{1-v\bar a}\Big\},\qquad h_1=\frac{1}{1-v\bar a},\qquad h_u=\min\Big\{h_1,\ \exp\Big(\max\{v-M(v),0\}\frac{\bar a}{1-\bar a/2}\Big)\Big\}.$$
--
--   **Integrand.** With $\alpha=(1-p)(a-\kappa e^{-v\kappa})$, $\beta=1-va-e^{-v\kappa}$ and $g_1=\alpha+R_r\min\{h_\ell\beta,h_1\beta\}$, the value is
--   $$\max\Big\{\min\{Q_{\mathrm{lo}}g_1,\,Q_{\mathrm{hi}}g_1\},\ \min\{Q_{\mathrm{lo}}\alpha,\,Q_{\mathrm{hi}}\alpha\}+R_r\min\{Q_{\mathrm{lo}}h_\ell\beta,\ Q_{\mathrm{hi}}h_u\beta\}\Big\}.$$
--
--   The point of the definition is that it depends on the configuration only through the four numbers $(a,p,K,R)$, yet it lies below the true integrand $Q\alpha+Q_H\beta$ of the step lemma for every configuration with these totals. The hard case of the patience-two step lemma therefore reduces to a four-parameter inequality about this function.
--
--   **Formalization Note.** Lean's conventions $\log 0=0$ and $x/0=0$ only matter at the single point $v=1$, $\bar a=1$, which does not affect integrals.
-- source:
--   Brubach, Grammel, Ma, Srinivasan 2021, Improved Guarantees for Offline Stochastic Matching via new Ordered Contention Resolution Schemes, arXiv:2106.06892v3, Section 5 (attenuation analysis, patience-two edges); envelope device introduced for this formalization

import Mathlib

namespace OfflineStochMatch.Attenuation

/-- Envelope lower bound for the integrand of the patience-two Poissonization step lemma.
Parameters: the largest edge `(a, p)`, the totals `K`, `R`, and the integration variable `v`. -/
noncomputable def stepEnvIntegrand (a p K R v : ℝ) : ℝ :=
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
  let g1 := α + Rr * min (hl * β) (hu1 * β)
  max (min (Qlo * g1) (Qhi * g1)) (min (Qlo * α) (Qhi * α) + Rr * min (Qlo * hl * β) (Qhi * hu * β))

end OfflineStochMatch.Attenuation


