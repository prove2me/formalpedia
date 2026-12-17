-- Prove2me | Definitions.hex_1f.hex_bc.Def_BKMultiUnit_ccSL
-- name    : BKMultiUnit_ccSL
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:42.880388+00:00
-- url     : https://prove2.me/theorems/1fbc1a23-03b2-5085-b688-ae31a025a0e2
-- title:
--   Competition complexity of the Supply-Limiting VCG Auction $\mathrm{CC}^{SL}(m,n,\mathcal F,\Gamma)$ (Definition 5.2)
-- statement:
--   **Definitions 5.1–5.2.** The Supply-Limiting VCG Auction with supply $s\in[m]=\{1,\dots,m\}$ runs the VCG Auction to sell $s$ units, and
--   $$\mathrm{CC}^{SL}(m,n,\mathcal F,\Gamma)\triangleq\min\{k\in\mathbb N:\ \exists s\in[m],\ \forall F\in\mathcal F,\ \mathrm{RevVCG}_{s:n+k}(F)\ge\Gamma\cdot\mathrm{RevOPT}_{m:n}(F)\},$$
--   and $\infty$ if no finite $k$ satisfies the condition. The supply is chosen before the distribution (prior-independently). The value lies in $\mathbb N\cup\{\infty\}$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Definitions 5.1–5.2, pp. 25–26

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- The **competition complexity of the Supply-Limiting VCG Auction** (Babaioff, Feng and Luo,
arXiv:2602.11959v1, Definitions 5.1 and 5.2, pp. 25–26 (PDF pp. 25–26)):
`CC^SL(m, n, 𝓕, Γ) ≜ min {k ∈ ℕ : ∃ s ∈ [m], ∀ F ∈ 𝓕, RevVCG_{s:n+k}(F) ≥ Γ · RevOPT_{m:n}(F)}`,
`∞` if no finite `k` satisfies the condition; `[m] = {1, …, m}`.

Formalization Note. Valued in `ℕ∞` (infimum over `k ∈ ℕ`, `⊤` when empty); the supply `s` is
chosen before the distribution (prior-independently), as printed: `∃ s` precedes `∀ F`. -/
noncomputable def ccSL (m n : ℕ) (cls : Set (Measure ℝ)) (Γ : ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∃ s : ℕ, 1 ≤ s ∧ s ≤ m ∧
      ∀ μ ∈ cls, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n + k) μ), (k : ℕ∞)

end BKMultiUnit


