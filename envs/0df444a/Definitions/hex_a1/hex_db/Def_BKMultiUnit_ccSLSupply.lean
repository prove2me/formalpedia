-- Prove2me | Definitions.hex_a1.hex_db.Def_BKMultiUnit_ccSLSupply
-- name    : BKMultiUnit_ccSLSupply
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:23:42.880387+00:00
-- url     : https://prove2.me/theorems/a1db6bda-3143-5e61-b7d9-5b80ac32485c
-- title:
--   Supply-Limiting VCG competition complexity with a fixed supply $s$
-- statement:
--   The competition complexity of the Supply-Limiting VCG Auction **with a fixed supply $s$**, defined in the proof of Proposition 5.1 "with a slight abuse of notation":
--   $$\mathrm{CC}^{SL}(s,m,n,\mathcal F,\Gamma)\triangleq\min\{k\in\mathbb N:\ \forall F\in\mathcal F,\ \mathrm{RevVCG}_{s:n+k}(F)\ge\Gamma\cdot\mathrm{RevOPT}_{m:n}(F)\},$$
--   and $\infty$ if no $k$ works. The Supply-Limiting VCG Auction with supply $s$ runs the VCG Auction selling $s$ units (Definition 5.1). Used to state the supply $s=\lceil\Gamma\lceil\alpha n\rceil\rceil$ of Theorem 5.2.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, proof of Proposition 5.1, p. 48; Definition 5.1, p. 25

import Mathlib
import Definitions.hex_4f.hex_b1.Def_BKMultiUnit_revVCG
import Definitions.hex_03.hex_d3.Def_BKMultiUnit_revOPT

open MeasureTheory
open scoped ENNReal

namespace BKMultiUnit

/-- The **competition complexity of the Supply-Limiting VCG Auction with a fixed supply `s`**
(Babaioff, Feng and Luo, arXiv:2602.11959v1, proof of Proposition 5.1, p. 48 (PDF p. 48), "with a
slight abuse of notation"):
`CC^SL(s, m, n, 𝓕, Γ) ≜ min {k ∈ ℕ : ∀ F ∈ 𝓕, RevVCG_{s:n+k}(F) ≥ Γ · RevOPT_{m:n}(F)}`
(`∞` if no `k` works). The Supply-Limiting VCG Auction with supply `s` runs the VCG Auction selling
`s` units (Definition 5.1, p. 25).

Formalization Note. Valued in `ℕ∞` exactly as `compComplexity` (infimum over `k ∈ ℕ`, `⊤` when
empty); `Γ` enters as `ENNReal.ofReal Γ`. Used to state the supply `s = ⌈Γ · ⌈α n⌉⌉` of
Theorem 5.2. -/
noncomputable def ccSLSupply (s m n : ℕ) (cls : Set (Measure ℝ)) (Γ : ℝ) : ℕ∞ :=
  ⨅ (k : ℕ) (_ : ∀ μ ∈ cls, ENNReal.ofReal Γ * revOPT m n μ ≤ revVCG s (n + k) μ), (k : ℕ∞)

end BKMultiUnit


