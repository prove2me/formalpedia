-- Prove2me | Definitions.hex_a2.hex_01.Def_StatDiscrimInfo_SignalStructure
-- name    : StatDiscrimInfo_SignalStructure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:38:40.364243+00:00
-- url     : https://prove2.me/theorems/a201cedb-03af-5410-a430-fdef3d16f327
-- title:
--   Signal structures ⟨S, π⟩ (Section 2, pp. 6-7)
-- statement:
--   **Signal structure** (Section 2, pp. 6-7). A pair $\langle S,\pi\rangle$ of a non-empty finite set $S$ and $\pi:S\times\Theta\to[0,1]$ with $\sum_{s\in S}\pi(s\mid\theta)=1$ for every $\theta$, such that every signal $s$ has $\pi(s\mid\theta)>0$ for at least one $\theta$.
--
--   **Formalization Note.** $S$ is a finite type; it is non-empty because the probabilities sum to $1$, and $\pi\le1$ follows from non-negativity and the sum condition.
-- source:
--   Escudé, Onuchic, Sinander and Valenzuela-Stookey, Misperception and informativeness in statistical discrimination, arXiv:2508.20053v3, pp. 6-7 (PDF 6-7)

import Mathlib

namespace StatDiscrimInfo

/-- A **signal structure** `⟨S, π⟩` (arXiv:2508.20053v3, Section 2, pp. 6-7): a non-empty finite set
`S` of signals and `π : S × Θ → [0, 1]` with `∑_{s ∈ S} π(s|θ) = 1` for each `θ ∈ Θ`, such that
every signal `s ∈ S` has `π(s|θ) > 0` for at least one skill type `θ`. Here `π s θ = π(s|θ)`.

**Formalization Note.** The signal set is the finite type `S`; it is non-empty as soon as `Θ` is
(the probabilities sum to `1`), and `π(s|θ) ⩽ 1` follows from non-negativity and `sum_one`. -/
structure SignalStructure (Θ : Type*) [Fintype Θ] (S : Type*) [Fintype S] where
  /-- `π s θ = π(s|θ)`, the probability that a type-`θ` worker has signal `s` -/
  π : S → Θ → ℝ
  /-- probabilities are non-negative -/
  nonneg : ∀ s θ, 0 ≤ π s θ
  /-- `π(·|θ)` is a probability distribution on `S` -/
  sum_one : ∀ θ, ∑ s, π s θ = 1
  /-- every signal has positive probability under some skill type (p. 7) -/
  pos : ∀ s, ∃ θ, 0 < π s θ

end StatDiscrimInfo


