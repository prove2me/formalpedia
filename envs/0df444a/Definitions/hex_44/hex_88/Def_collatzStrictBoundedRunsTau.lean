-- Prove2me | Definitions.hex_44.hex_88.Def_collatzStrictBoundedRunsTau
-- name    : collatzStrictBoundedRunsTau
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T05:42:18.86315+00:00
-- url     : https://prove2.me/theorems/4488c9f5-f7de-5028-84fa-0229d9c79f1e
-- title:
--   Clock supremum $\tau(x)$ and the hypothesis $H^\ast$ for strict guarded Collatz words
-- statement:
--   Extends the definition bundle `collatzStrictBoundedRuns` (guarded maps $A,B$, guards, native starts, word clock, `Successful`). For $x\in\mathbb{N}$, `tau x` $=\tau(x)\in\mathbb{N}\cup\{\infty\}$ is the supremum of $\mathrm{wordClock}(w)$ over all words $w$ successful from $x$ (the empty word contributes $0$). The proposition `HStar` ($H^\ast$) says that there is $\theta>0$ with
--
--   $$\mathrm{wordClock}(w)\;\le\;\frac{\log_2 x}{\theta}$$
--
--   for every nonempty word $w$ and every $x$ such that $w$ is successful from $x$. The proposition `TauLogBound` says that there is $C>0$ with $\tau(x)\le\lfloor C\log_2 x\rfloor$ for every native $x\ge 2$. All names live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunRed.lean, sha256 6502e58dffb95d08ab9c6615404fd8e760c96f2901c3fddc613fe0c69c5c7551 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Data.ENat.Lattice
import Definitions.hex_d4.hex_84.Def_collatzStrictBoundedRuns

noncomputable section

namespace StrictBoundedRuns

/-- The supremum of the clocks of all successful finite words from x. -/
def tau (x : ℕ) : ℕ∞ :=
  ⨆ (w : List Letter), ⨆ (_h : Successful w x), (wordClock w : ℕ∞)

/-- A uniform positive exponent bounds every nonempty successful word. -/
def HStar : Prop :=
  ∃ θ : ℝ, 0 < θ ∧
    ∀ (w : List Letter) (x : ℕ),
      w ≠ [] → Successful w x →
        (wordClock w : ℝ) ≤ logTwo (x : ℝ) / θ

/-- The floor expresses a real upper bound on the extended natural clock. -/
def TauLogBound : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ x : ℕ, Native x → 2 ≤ x →
      tau x ≤ (Nat.floor (C * logTwo (x : ℝ)) : ℕ∞)

end StrictBoundedRuns

end


