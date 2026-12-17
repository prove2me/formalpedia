-- Prove2me | Definitions.hex_e9.hex_4a.Def_DiffusionBanner_TwoAgentScore
-- name    : DiffusionBanner_TwoAgentScore
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:29:08.59138+00:00
-- url     : https://prove2.me/theorems/e94a5774-0718-5aef-a5d1-f8f89a5a46ae
-- title:
--   The two-agent composite score, Eq. (5)
-- statement:
--   For two bids $b_1\ge b_2$ (bidder 1 the higher bidder, w.l.o.g.) and two conditional scores $s_{12}=s_t(x\mid c,c_{1,2})$ (base prompt and both bidders' prompts) and $s_1=s_t(x\mid c,c_1)$ (base prompt and bidder 1's prompt), elements of a real vector space:
--
--   - normalized bid $b_1^{(1)} = \dfrac{b_1}{b_1+b_2}$,
--   - weight $w^{(1)} = 2b_1^{(1)}-1$,
--   - composite score (5): $s_t^{(1,2)}(x) = (1-w^{(1)})\,s_{12} + w^{(1)}\,s_1$.
--
--   **Formalization Note** The normalized bid is undefined at $b_1=b_2=0$ (Lean's junk value $0/0=0$ there is excluded by every statement). Scores at a fixed image $x$ and time $t$ are vectors of a real module (e.g. functions $\mathcal X\to\mathbb R^d$).
-- source:
--   Sun, Huang, Zhu, Daras and Daskalakis, Diffusion Based Auctions for Multi-Winner Banner Ads, arXiv:2610.14473v1, Section 3.4, Eq. (5), p. 10

import Mathlib

namespace DiffusionBanner

/-!
# The two-agent composite score, Eq. (5)

Sun, Huang, Zhu, Daras and Daskalakis, *Diffusion Based Auctions for Multi-Winner Banner Ads*,
arXiv:2610.14473v1, Section 3.4, Eq. (5) (p. 10).

**Formalization Note.**
* Bids `b₁ ≥ b₂` (bidder 1 the higher bidder, w.l.o.g., p. 10). The normalized bid
  `b₁⁽¹⁾ = b₁ / (b₁ + b₂)` is undefined at `b₁ = b₂ = 0`; Lean's `x / 0 = 0` gives a junk value
  there, which every statement excludes by `0 < b₁ + b₂`.
* A conditional score `s_t(x | ·)` at a fixed image `x` and diffusion time `t` is treated as an
  element of a real module `E` (e.g. `E = 𝓧 → ℝ^d` for the whole score field), so (5) is a linear
  combination: `s12 = s_t(x | c, c_{1,2})` (concatenated prompt of both bidders and the base
  prompt) and `s1 = s_t(x | c, c_1)` (base prompt and bidder 1's prompt).
-/

/-- Bidder 1's normalized bid `b₁⁽¹⁾ = b₁ / (b₁ + b₂)` (p. 10). -/
noncomputable def twoAgentNormalizedBid (b₁ b₂ : ℝ) : ℝ := b₁ / (b₁ + b₂)

/-- Bidder 1's weight `w⁽¹⁾ = 2 b₁⁽¹⁾ − 1` (p. 10). -/
noncomputable def twoAgentWeight (b₁ b₂ : ℝ) : ℝ := 2 * twoAgentNormalizedBid b₁ b₂ - 1

/-- The composite score (5): `s_t^{(1,2)}(x) = (1 − w⁽¹⁾) s_t(x | c, c_{1,2}) + w⁽¹⁾ s_t(x | c, c_1)`. -/
noncomputable def twoAgentCompositeScore {E : Type*} [AddCommGroup E] [Module ℝ E]
    (b₁ b₂ : ℝ) (s12 s1 : E) : E :=
  (1 - twoAgentWeight b₁ b₂) • s12 + twoAgentWeight b₁ b₂ • s1

end DiffusionBanner


