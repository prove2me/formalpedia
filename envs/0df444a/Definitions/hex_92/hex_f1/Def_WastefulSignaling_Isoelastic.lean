-- Prove2me | Definitions.hex_92.hex_f1.Def_WastefulSignaling_Isoelastic
-- name    : WastefulSignaling_Isoelastic
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:16:30.290191+00:00
-- url     : https://prove2.me/theorems/92f1e88e-c2fc-59ad-8599-a94c8f329bc7
-- title:
--   Isoelastic strain θ^(−σ)
-- statement:
--   An **isoelastic environment** has $B(\theta)=\theta^\beta$ and $S(\theta)=\theta^{-\sigma}$ with $\beta,\sigma>0$. `isoStrain σ θ` $=\theta^{-\sigma}$ for $\theta>0$ and $=\infty$ at $\theta=0$.
--
--   **Formalization Note** Computed as the extended-real power $(\mathrm{ofReal}\,\theta)^{-\sigma}$, which is $\infty$ at $0$ for $\sigma>0$.
-- source:
--   Frankel and Kartik, How Wasteful is Signaling?, arXiv:2601.14454v3, Definition 2, pp. 6–7 (PDF pp. 7–8)

import Mathlib

open scoped ENNReal

namespace WastefulSignaling

/-!
# Isoelastic strain

Frankel and Kartik, *How Wasteful is Signaling?*, arXiv:2601.14454v3, Definition 2, pp. 6–7
(PDF pp. 7–8).

An isoelastic environment has `B(θ) = θ^β` and `S(θ) = θ^{−σ}` with `β, σ > 0` (and any
difficulty `D`). The benefit is the real power `fun θ => θ ^ β`.

**Formalization Note.** `isoStrain σ θ = (ofReal θ)^{−σ}` in `ℝ≥0∞`, so `isoStrain σ 0 = ∞` for
`σ > 0` (type 0 faces prohibitive costs, `S(0) = lim_{θ→0} θ^{−σ} = ∞`, p. 6), and
`isoStrain σ θ = θ^{−σ}` for `θ > 0`.
-/

/-- The isoelastic strain `S(θ) = θ^{−σ}` of Definition 2, with `S(0) = ∞`. -/
noncomputable def isoStrain (σ : ℝ) : ℝ → ℝ≥0∞ :=
  fun θ => (ENNReal.ofReal θ) ^ (-σ)

end WastefulSignaling


