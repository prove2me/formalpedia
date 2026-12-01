-- Prove2me | Definitions.hex_9f.hex_cb.Def_MLLangevin_ConvexA2_Canonical
-- name    : MLLangevin_ConvexA2_Canonical
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T02:19:00.360092+00:00
-- url     : https://prove2.me/theorems/9fcb422b-073a-5b4b-a9d3-a084c7dfa966
-- title:
--   Canonical noise space for the Euler scheme
-- statement:
--   Canonical-space objects for the Euler scheme of the Langevin SDE $dX_t = b(X_t)\,dt + \sigma\,dW_t$ in $\mathbb R^d$.
--
--   1. **Euler recursion driven by a noise sequence.** For a drift $b:\mathbb R^d\to\mathbb R^d$, constants $\sigma,h\in\mathbb R$, a start point $x$ and a sequence $z=(z_k)_{k\ge0}$ in $\mathbb R^d$,
--   $$\bar X_0 = x,\qquad \bar X_{n+1} = \bar X_n + h\,b(\bar X_n) + \sigma z_n .$$
--   When $z_k = W_{(k+1)h}-W_{kh}$ this is exactly the Euler scheme with step $h$ (eq. (5) of the source).
--
--   2. **Gaussian increment law.** $\mathcal N(0,h I_d)$ on $\mathbb R^d$ (for $h\le 0$ it is the Dirac mass at $0$), built as the product of $d$ one-dimensional centred Gaussians of variance $h$.
--
--   3. **Noise law.** The law of an i.i.d. sequence of $\mathcal N(0,hI_d)$ vectors, i.e. the infinite product measure $\mathcal N(0,hI_d)^{\otimes\mathbb N}$.
--
--   4. **Splicing.** For $m\in\mathbb N$ and sequences $z,z'$, the sequence $\operatorname{splice}_m(z,z')_k = z_k$ for $k<m$ and $z'_{k-m}$ for $k\ge m$ (concatenate the first $m$ terms of $z$ with $z'$).
--
--   These objects let one transfer every statement about the Euler scheme driven by a Brownian motion to the canonical product space, where the Markov property of the scheme becomes the identity $\bar X^{x}_{m+n}(\operatorname{splice}_m(z,z')) = \bar X^{\bar X^x_m(z)}_n(z')$.
--
--   **Formalization Note** The Gaussian $\mathcal N(0,hI_d)$ is the push-forward of `Measure.pi (fun _ => gaussianReal 0 h.toNNReal)` under `WithLp.toLp 2`, and the noise law is `Measure.infinitePi`.
-- source:
--   Egéa–Panloup, Multilevel-Langevin pathwise average for Gibbs approximation, arXiv:2109.07753v2, eq. (5) (Euler scheme with step γ driven by Brownian increments)

import Mathlib
import Definitions.hex_94.hex_f8.Def_EthierKurtz_SDEState

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace MLLangevin.ConvexA2

open EthierKurtz

/-- The Euler scheme driven by a deterministic sequence of increments `z`:
`X̄_0 = x`, `X̄_{n+1} = X̄_n + h b(X̄_n) + σ z_n`. With `z_k = W_{(k+1)h} − W_{kh}` it is the
additive Euler scheme (2) at the grid times `nh`. -/
noncomputable def eulerSeq {d : ℕ} (b : SDEState d → SDEState d) (σ h : ℝ) (x : SDEState d)
    (z : ℕ → SDEState d) : ℕ → SDEState d
  | 0 => x
  | n + 1 => eulerSeq b σ h x z n + h • b (eulerSeq b σ h x z n) + σ • z n

/-- The centered Gaussian law `𝒩(0, h I_d)` on `ℝ^d` (independent `𝒩(0, h)` coordinates). -/
noncomputable def gaussInc (d : ℕ) (h : ℝ) : Measure (SDEState d) :=
  (Measure.pi (fun _ : Fin d => gaussianReal 0 h.toNNReal)).map (WithLp.toLp 2)

/-- The law `⊗_{k ∈ ℕ} 𝒩(0, h I_d)` of an i.i.d. sequence of Brownian increments on the grid `hℕ`. -/
noncomputable def noiseLaw (d : ℕ) (h : ℝ) : Measure (ℕ → SDEState d) :=
  Measure.infinitePi (fun _ : ℕ => gaussInc d h)

/-- Concatenation of the first `m` terms of `z` with the sequence `z'`. -/
def splice {E : Type*} (m : ℕ) (z z' : ℕ → E) : ℕ → E :=
  fun k => if k < m then z k else z' (k - m)

instance gaussInc.isProbabilityMeasure (d : ℕ) (h : ℝ) : IsProbabilityMeasure (gaussInc d h) :=
  Measure.isProbabilityMeasure_map (by fun_prop)

instance noiseLaw.isProbabilityMeasure (d : ℕ) (h : ℝ) : IsProbabilityMeasure (noiseLaw d h) := by
  unfold noiseLaw; infer_instance

end MLLangevin.ConvexA2


