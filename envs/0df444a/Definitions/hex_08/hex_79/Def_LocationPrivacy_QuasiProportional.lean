-- Prove2me | Definitions.hex_08.hex_79.Def_LocationPrivacy_QuasiProportional
-- name    : LocationPrivacy_QuasiProportional
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:56:06.075143+00:00
-- url     : https://prove2.me/theorems/087903ac-4301-56af-a981-800f6148669b
-- title:
--   Quasi-proportional allocation $\pi^D(a\mid x_i)=b_aq_a/\sum_{j\in\mathcal A_i}b_jq_j$ (§5.3.1)
-- statement:
--   For an impression with eligible ad set $\mathcal A_i$, bids $b_a$ and quality scores $q_a$, the probability that an eligible ad $a$ is shown is $\pi^D(a\mid x_i)=b_aq_a/\sum_{j\in\mathcal A_i}b_jq_j$.
-- source:
--   Mosaffa and Rafieian, The Privacy–Utility Trade-Off of Location Tracking in Ad Personalization, arXiv:2603.12374v1, §5.3.1, p. 20 (PDF 20)

import Mathlib

namespace LocationPrivacy

/-- **Quasi-proportional allocation** (Mosaffa and Rafieian, arXiv:2603.12374v1, §5.3.1, p. 20, PDF 20). For an
impression with eligible ad set `E = A_i ⊆ A`, bids `b_a` and quality scores `q_a`, the probability
that the eligible ad `a ∈ E` wins the auction and is shown is
`π^D(a | x_i) = b_a q_a / ∑_{j ∈ A_i} b_j q_j`.

**Formalization Note.** The formula is the source's, for `a ∈ E`; the bids and quality scores of
one impression are the functions `b, qs : A → ℝ`, and the eligible set is a `Finset`. -/
noncomputable def quasiPropensity {A : Type*} (E : Finset A) (b qs : A → ℝ) (a : A) : ℝ :=
  b a * qs a / ∑ j ∈ E, b j * qs j

end LocationPrivacy


