-- Prove2me | Definitions.hex_ec.hex_01.Def_BKMultiUnit_HasAsymptoticCC
-- name    : BKMultiUnit_HasAsymptoticCC
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:21.858512+00:00
-- url     : https://prove2.me/theorems/ec01b701-c0f5-55c4-a6db-8cc23f3224a3
-- title:
--   Asymptotic competition complexity: $\lim_n \mathrm{CC}(\lceil\alpha n\rceil,n,\cdot)/n = L$
-- statement:
--   The asymptotic competition complexity (Section 4.2; Section 5): $\mathrm{CC}_{(\infty)}(\alpha,\mathcal F,\Gamma)\triangleq\lim_{n\to\infty}\mathrm{CC}(\lceil\alpha n\rceil,n,\mathcal F,\Gamma)/n$, and likewise $\mathrm{CC}^{SL}_{(\infty)}$.
--
--   `HasAsymptoticCC f L` (for a sequence $f(n)$ in $\mathbb N\cup\{\infty\}$) says that this limit exists and equals $L$: $f(n)$ is finite for all large $n$, and the real numbers $f(n)/n$ converge to $L$.
-- source:
--   Babaioff, Feng and Luo, Strengthening Bulow-Klemperer-Style Results for Multi-Unit Auctions, arXiv:2602.11959v1, Section 4.2, p. 17; Section 5, p. 26

import Mathlib

open Filter Topology

namespace BKMultiUnit

/-- The **asymptotic competition complexity** equals `L` (Babaioff, Feng and Luo,
arXiv:2602.11959v1, Section 4.2, p. 17 (PDF p. 17), and Section 5, p. 26):
`CC_(∞)(α, 𝓕, Γ) ≜ lim_{n→∞} CC(⌈α · n⌉, n, 𝓕, Γ) / n`, and likewise `CC^SL_(∞)`. Here `f n` is the
competition complexity at market size `n` (e.g. `fun n => compComplexity ⌈α n⌉₊ n 𝓕 Γ`).

Formalization Note. "`CC_(∞) = L`" asserts that the limit exists and equals `L`. Since a competition
complexity lies in `ℕ∞`, this is encoded as: `f n` is finite for all large `n`, and the real
ratios `f(n)/n` tend to `L`. The `toNat` conversion is only evaluated where `f n` is finite
eventually, so its junk value `toNat ⊤ = 0` does not affect the limit. -/
def HasAsymptoticCC (f : ℕ → ℕ∞) (L : ℝ) : Prop :=
  (∀ᶠ n in atTop, f n ≠ ⊤) ∧ Tendsto (fun n : ℕ => ((f n).toNat : ℝ) / n) atTop (𝓝 L)

end BKMultiUnit


