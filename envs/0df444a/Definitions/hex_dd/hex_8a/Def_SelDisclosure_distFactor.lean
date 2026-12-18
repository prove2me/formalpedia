-- Prove2me | Definitions.hex_dd.hex_8a.Def_SelDisclosure_distFactor
-- name    : SelDisclosure_distFactor
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:27.112684+00:00
-- url     : https://prove2.me/theorems/dd8a600d-d48d-56d9-a44a-4a773ac5949c
-- title:
--   Distinguishability factor r_j(k) = max_d f_k(d)/f_j(d)
-- statement:
--   The **distinguishability factor** is $r_j(k)=\max_{d\in\mathcal D}f_k(d)/f_j(d)\in[1,\infty]$: under state $\theta_j$ a sender needs $r_j(k)$ times as much data to imitate $\mu f_k$ as under $\theta_k$, and $\mu/r_j(k)$ is the largest mass of the distribution $f_k$ that the type $\mu f_j$ can send.
--
--   **Formalization Note** Valued in $[0,\infty]$: a term with $f_j(d)=0<f_k(d)$ is $+\infty$ and a term with $f_k(d)=0$ is $0$; no full support is assumed. $\mu/\infty=0$.
-- source:
--   Ying Gao, Inference from Selectively Disclosed Data, arXiv:2204.07191v3, Section 3, p. 13 (PDF 14)

import Mathlib
import Definitions.hex_68.hex_dd.Def_SelDisclosure_Game

open scoped ENNReal

namespace SelDisclosure

variable {J : ℕ} {D : Type*} [Fintype D]

/-- The distinguishability factor `r_j(k) = max_{d ∈ 𝒟} f_k(d) / f_j(d)` (Gao,
arXiv:2204.07191v3, Section 3, p. 13 (PDF 14)), valued in `[0, ∞]`: a term with
`f_j(d) = 0 < f_k(d)` is `+∞`, a term with `f_k(d) = 0` is `0`. No full support is assumed. -/
noncomputable def distFactor (f : Fin J → D → ℝ) (j k : Fin J) : ℝ≥0∞ :=
  ⨆ d, ENNReal.ofReal (f k d) / ENNReal.ofReal (f j d)

/-- `μ / r_j(k)`: the largest mass of the distribution `f_k` that the type `μ f_j` can send
(Section 3, p. 14 (PDF 15)); it is `0` when `r_j(k) = ∞`. -/
noncomputable def imitMass (G : Game J D) (j k : Fin J) (μ : ℝ) : ℝ :=
  (ENNReal.ofReal μ / distFactor G.f j k).toReal

end SelDisclosure


