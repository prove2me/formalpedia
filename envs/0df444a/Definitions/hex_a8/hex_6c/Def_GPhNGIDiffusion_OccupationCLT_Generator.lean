-- Prove2me | Definitions.hex_a8.hex_6c.Def_GPhNGIDiffusion_OccupationCLT_Generator
-- name    : GPhNGIDiffusion_OccupationCLT_Generator
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-01T07:37:07.619787+00:00
-- url     : https://prove2.me/theorems/a86c9a92-1268-550c-b284-8b21298e45cb
-- title:
--   Generator $\mathcal A$ of the limiting diffusion
-- statement:
--   The infinitesimal generator of the limiting diffusion
--   $$dX_t = g(X_t)\,dt + \sigma\,dB_t$$
--   of the $G/Ph/n+GI$ queue in the Halfin–Whitt regime. For a function $f:\mathbb R^d\to\mathbb R$ and a point $y\in\mathbb R^d$,
--   $$\mathcal A f(y) = \langle \nabla f(y), g(y)\rangle + \tfrac12\,\langle \sigma\sigma', \nabla^2 f(y)\rangle_{\mathrm{HS}} = \nabla f(y)\cdot g(y) + \frac12\sum_{i,i',j=1}^d \partial_i\partial_{i'} f(y)\,\sigma_{ij}\sigma_{i'j}.$$
--   Here $g(y) = -\beta p - Ry + (R-\alpha I)p\,(e'y)^+$ is the drift of (1.1), and $\sigma$ is the diffusion matrix of the model.
--
--   The generator appears in the Lyapunov condition $\mathcal A V \le -c_1 V + \breve c_1$ of Appendix A, and in Itô/Dynkin formulas for $f(X_t)$.
--
--   **Formalization Note** $\nabla f(y)$ and $\nabla^2 f(y)$ are the Fréchet derivatives `fderiv ℝ f y` and `fderiv ℝ (fderiv ℝ f) y`, evaluated on the standard basis vectors. The expression is meaningful for $f \in C^2$.
-- source:
--   Jin, Pang, Xu, Xu (2022), arXiv:2209.07361v1, Section 1.4 (Notations), eq. (1.4) (generator A)

import Mathlib
import Definitions.hex_9a.hex_ff.Def_GPhNGIDiffusion_OccupationCLT_Model

namespace GPhNGIDiffusion.OccupationCLT

variable {d : ℕ}

/-- The generator (2.1) of the limiting diffusion `dX_t = g(X_t) dt + σ dB_t`:
`𝒜f(y) = ⟨∇f(y), g(y)⟩ + ½ ⟨σσ′, ∇²f(y)⟩_HS`, written in coordinates as
`∇f(y)·g(y) + ½ ∑_{i,i',j} ∂_i∂_{i'} f(y) σ_{ij} σ_{i'j}`. -/
noncomputable def Model.gen (M : Model d) (f : E d → ℝ) (y : E d) : ℝ :=
  fderiv ℝ f y (M.g y) + (1 / 2) * ∑ i, ∑ i', ∑ j,
    fderiv ℝ (fderiv ℝ f) y (EuclideanSpace.single i 1) (EuclideanSpace.single i' 1) *
      M.σ i j * M.σ i' j

end GPhNGIDiffusion.OccupationCLT


