-- Prove2me | Definitions.hex_ed.hex_80.Def_DiffusionBanner_SampledPrice
-- name    : DiffusionBanner_SampledPrice
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:03.777601+00:00
-- url     : https://prove2.me/theorems/ed805a4e-3972-5235-b2f4-767e3e03faba
-- title:
--   The Myerson price of a sampled allocation curve
-- statement:
--   A sampled allocation curve is a random curve $X:\Omega\to(\mathbb R\to\mathbb R)$ on a probability space $(\Omega,P)$ (the randomness of running the diffusion process): $X(\omega,z)$ is the alignment of the image sampled when bidder $i$ bids $z$, the others' bids being fixed. Applying Myerson's formula (7) to one realization gives the **sampled price**
--   $$\hat p(\omega,b) = b\,X(\omega,b) - \int_0^b X(\omega,z)\,dz .$$
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.5.1, p. 11 (also Section 1, p. 6)

import Mathlib

namespace DiffusionBanner

/-!
# The Myerson price of a sampled allocation curve

Sun, Huang, Zhu, Daras and Daskalakis, *Diffusion Based Auctions for Multi-Winner Banner Ads*,
arXiv:2610.14473v1, Section 3.5.1 (p. 11; also Section 1, p. 6).

**Formalization Note.** A sampled allocation curve is a random curve `X : Ω → ℝ → ℝ` on a
probability space `Ω` (the randomness of running the diffusion process): `X ω z` is the
alignment of the image sampled at own bid `z`, the other bidders' bids being fixed. Applying
Myerson's formula (7) to one realization gives the sampled price
`p̂(ω, b) = b · X(ω, b) − ∫_0^b X(ω, z) dz`.
-/

/-- The Myerson price (7) computed from one realization `X ω` of a sampled allocation curve. -/
noncomputable def sampledPrice {Ω : Type*} (X : Ω → ℝ → ℝ) (ω : Ω) (b : ℝ) : ℝ :=
  b * X ω b - ∫ z in (0 : ℝ)..b, X ω z

end DiffusionBanner


