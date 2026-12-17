-- Prove2me | Definitions.hex_ba.hex_65.Def_BKMultiUnit_compComplexity
-- name    : BKMultiUnit_compComplexity
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:54.140271+00:00
-- url     : https://prove2.me/theorems/ba658599-30b5-54dc-b073-d27572e53dc3
-- title:
--   Competition complexity $\mathrm{CC}(m,n,\mathcal F,\Gamma)$ (Definition 2.2)
-- statement:
--   **Definition 2.2 (Competition complexity).**
--   $$\mathrm{CC}(m,n,\mathcal F,\Gamma)\triangleq\min\{k\in\mathbb N:\ \forall F\in\mathcal F,\ \mathrm{RevVCG}_{m:n+k}(F)\ge\Gamma\cdot\mathrm{RevOPT}_{m:n}(F)\},$$
--   and $\infty$ if no finite $k$ satisfies the condition. The balanced, full-optimality case is $\mathrm{CC}(n,\mathcal F)\triangleq\mathrm{CC}(n,n,\mathcal F,1)$.
--
--   The value lies in $\mathbb N\cup\{\infty\}$ ($k=0$ allowed); revenues are compared in $[0,\infty]$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definition 2.2, p. 10

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- The **competition complexity** of the VCG Auction (Babaioff, Feng and Luo, arXiv:2602.11959v1,
Definition 2.2, p. 10 (PDF p. 10)):
`CC(m, n, 𝓕, Γ) ≜ min {k ∈ ℕ : ∀ F ∈ 𝓕, RevVCG_{m:n+k}(F) ≥ Γ · RevOPT_{m:n}(F)}`, and `∞` if no
finite `k` satisfies the condition. The balanced, full-optimality case is
`CC(n, 𝓕) ≜ CC(n, n, 𝓕, 1)`.

Formalization Note. Valued in `ℕ∞`: the infimum over `k ∈ ℕ` (including `k = 0`) satisfying the
condition, which is the minimum when some `k` works and `⊤ = ∞` when none does. Revenues are
compared in `ℝ≥0∞`, with `Γ` entering as `ENNReal.ofReal Γ` (the paper's `Γ ∈ (0, 1]`). A class is a
set of measures on `ℝ`. `CC(n, 𝓕)` is written `compComplexity n n 𝓕 1`. -/
noncomputable def compComplexity (m n : ℕ) (cls : Set (Measure ℝ)) (Γ : ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ μ ∈ cls, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG m (n + k) μ), (k : ℕ∞)

end BKMultiUnit


