-- Prove2me | Definitions.hex_74.hex_9a.Def_CCProphetSec_pTauFam
-- name    : CCProphetSec_pTauFam
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T20:16:22.483942+00:00
-- url     : https://prove2.me/theorems/749aa0dc-38ae-5850-bbc8-5656dbda9d19
-- title:
--   Stopping probability p_τ(t, F₁, …, Fₘ) of several rewards
-- statement:
--   $$p_\tau(t,F_1,\dots,F_m)=1-\prod_{i=1}^m\big(1-p_\tau(t,F_i)\big).$$
-- source:
--   Ezra and Garbuz, The Competition Complexity of Prophet Secretary, arXiv:2411.10892v1, Section 2.1, p. 8

import Mathlib
import Definitions.hex_78.hex_7d.Def_CCProphetSec_pTau

open scoped NNReal

namespace CCProphetSec

/-- **The stopping probability `p_τ(t, F_1, …, F_m)` of several independent rewards.**

Ezra and Garbuz, *The Competition Complexity of Prophet Secretary*, arXiv:2411.10892v1, Section 2.1, p. 8 (PDF 8): "for multiple distributions, it holds that
`p_τ(t, F_1, …, F_n) = 1 − ∏_{i=1}^n (1 − p_τ(t, F_i))`."

**Formalization Note.** The rewards are given by their CDFs `G : Fin m → (ℝ≥0 → ℝ)` (0-based). -/
noncomputable def pTauFam {m : ℕ} (τ : ℝ → ℝ≥0) (t : ℝ) (G : Fin m → ℝ≥0 → ℝ) : ℝ :=
  1 - ∏ i, (1 - pTau τ t (G i))

end CCProphetSec


