-- Prove2me | Definitions.hex_8f.hex_a4.Def_PriorAgnosticAgg_avgCert
-- name    : PriorAgnosticAgg_avgCert
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T00:42:27.259032+00:00
-- url     : https://prove2.me/theorems/8fa4fbf9-1933-5b58-8d0d-ea7e0f8d80e4
-- title:
--   Certificate conditions for simple averaging at prior $\lambda$
-- statement:
--   **Certificate conditions for simple averaging at prior $\lambda$.** Fix a prior $\lambda=\Pr[\theta=\theta_2]$ and coefficients $\alpha,\gamma$. Let $s=\lambda(1-\lambda)$ and
--   $$R(x,y)=\tfrac1{16}+\alpha(x+y)+\gamma xy ,$$
--   where $x,y\in[-\lambda,1-\lambda]$ are the two experts' posteriors of the high state minus the prior. The predicate $\mathrm{avgCert}(\lambda,\alpha,\gamma)$ is the conjunction of three conditions.
--
--   1. For all $r\in[0,1]$: $r(1-r)^2\le4\lambda\,R(1-\lambda,\,r-\lambda)$. This is the target inequality when expert 1 reveals the high state.
--   2. For all $r\in[0,1]$: $r^2(1-r)\le4(1-\lambda)\,R(-\lambda,\,r-\lambda)$. This is the target inequality when expert 1 reveals the low state.
--   3. For all $w\in[0,1]$, with $v=\lambda^2+w(1-2\lambda)$:
--   $$\bigl((v+s)(v-s)-(1-2\lambda)v\bigr)^2\le s\,(s+v)\Bigl(\tfrac1{16}+2\alpha(v+s)+\gamma v\Bigr).$$
--   This is the target inequality on the chord $x+y=2(xy+s)$.
--
--   By concavity in $x+y$, these three one-parameter families imply the per-profile bound $D^2\le s(s+xy)R(x,y)$ on the whole square ([the reduction](p2m:theorem/32a0cbe6-68ae-5c10-a327-ba7f9f67e2e1)). That bound in turn gives the simple-averaging regret bound $(\theta_2-\theta_1)^2/16$ at prior $\lambda$.
-- source:
--   arXiv:2604.24517v2, Table 2 and Table 4 (Simple Averaging, worst-case regret 0.0625); proof of Theorem 3.2 (binary-signal regret L(f | Θ, π))

import Mathlib

namespace PriorAgnosticAgg

/-- The three one-parameter conditions that certify the per-profile bound for simple averaging at
prior `l` with certificate `R(x,y) = 1/16 + α (x + y) + γ x y`: (A) expert 1 reveals the high
state, (B) expert 1 reveals the low state, (C) the chord `x + y = 2 (x y + l (1 - l))`, parametrized
by `x y = l² + w (1 - 2 l)`. -/
def avgCert (l α γ : ℝ) : Prop :=
  (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      r * (1 - r)^2 ≤ 4 * l * (1/16 + α * ((1 - l) + (r - l)) + γ * ((1 - l) * (r - l)))) ∧
  (∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      r^2 * (1 - r) ≤ 4 * (1 - l) * (1/16 + α * (-l + (r - l)) + γ * (-l * (r - l)))) ∧
  (∀ w : ℝ, 0 ≤ w → w ≤ 1 →
      ((l^2 + w*(1-2*l) + l*(1-l)) * (l^2 + w*(1-2*l) - l*(1-l)) - (1 - 2*l) * (l^2 + w*(1-2*l)))^2
        ≤ l*(1-l) * (l*(1-l) + (l^2 + w*(1-2*l))) *
          (1/16 + α * (2 * ((l^2 + w*(1-2*l)) + l*(1-l))) + γ * (l^2 + w*(1-2*l))))


end PriorAgnosticAgg


