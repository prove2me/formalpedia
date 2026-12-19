-- Prove2me | Definitions.hex_ce.hex_b0.Def_ConstructiveBundling_Algorithm
-- name    : ConstructiveBundling_Algorithm
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-18T17:31:52.609724+00:00
-- url     : https://prove2.me/theorems/ceb0b055-4bf1-5df7-a9c9-5b85ffa7baed
-- title:
--   Algorithm 1: generating the minimal optimal menu
-- statement:
--   Input: $B$ and the endpoint values $\varphi(\cdot, \overline t)$, $\varphi(\cdot, \underline t)$.
--
--   **Step 1.** Remove from $B$ every $b$ for which some $b' \ne b$ has $\varphi(b', \overline t) \ge \varphi(b, \overline t)$ and $\varphi(b', \underline t) \ge \varphi(b, \underline t)$.
--
--   **Repeat Step 2.** List the remaining bundles as $b'_1, \dots, b'_l$ with $\varphi(b'_1, \underline t) > \dots > \varphi(b'_l, \underline t)$ and $\varphi(b'_1, \overline t) < \dots < \varphi(b'_l, \overline t)$; for $i = 2, \dots, l-1$ remove $b'_i$ if
--   $$\frac{\varphi(b'_{i+1},\overline t) - \varphi(b'_i,\overline t)}{\varphi(b'_i,\overline t) - \varphi(b'_{i-1},\overline t)} \ge \frac{\varphi(b'_{i+1},\underline t) - \varphi(b'_i,\underline t)}{\varphi(b'_i,\underline t) - \varphi(b'_{i-1},\underline t)};$$
--   **until** no bundle is removed in Step 2.
--
--   **Formalization Note** In a pass the labels are fixed at its start and all tests are done on them; $b'_{i-1}$ and $b'_{i+1}$ are the neighbours of $b'_i$ in the order of $\varphi(\cdot, \underline t)$. After Step 1 the values $\varphi(\cdot, \underline t)$ are pairwise distinct and $\varphi(\cdot, \overline t)$ reverses their order, so the labelling always exists. The repetition is a well-founded recursion: a pass that removes a bundle decreases the number of bundles.
-- source:
--   Feng, A Constructive Characterization of Optimal Bundling, arXiv:2502.07863v4, Algorithm 1, p. 12 (PDF p. 14)

import Mathlib
import Definitions.hex_e0.hex_70.Def_ConstructiveBundling_Model

namespace ConstructiveBundling

open Classical

/-- **Algorithm 1, Step 1** (arXiv:2502.07863v4, §3.2, p. 12). Input: the endpoint values
`hi b = ϕ(b, t̄)` and `lo b = ϕ(b, t̲)`. "Remove from `B` all `b` for which there exists `b′ ≠ b` such
that `ϕ(b′, t̄) ≥ ϕ(b, t̄)` and `ϕ(b′, t̲) ≥ ϕ(b, t̲)`" (all removals at once, tested against every
other bundle of `B`). -/
noncomputable def algStep1 {n : ℕ} (hi lo : Bundle n → ℝ) : Finset (Bundle n) :=
  Finset.univ.filter fun b => ¬ ∃ b' : Bundle n, b' ≠ b ∧ hi b ≤ hi b' ∧ lo b ≤ lo b'

/-- The **chord test of Step 2** for `b ∈ S` (arXiv:2502.07863v4, Algorithm 1, p. 12). List the
bundles of `S` as `b′₁, …, b′_l` with `ϕ(b′₁, t̲) > ϕ(b′₂, t̲) > ⋯ > ϕ(b′_l, t̲)` (and
`ϕ(b′₁, t̄) < ⋯ < ϕ(b′_l, t̄)`); for `b = b′_i` with `2 ≤ i ≤ l − 1`, `b′_i` is removed when
`(ϕ(b′_{i+1}, t̄) − ϕ(b′_i, t̄)) / (ϕ(b′_i, t̄) − ϕ(b′_{i−1}, t̄)) ≥
 (ϕ(b′_{i+1}, t̲) − ϕ(b′_i, t̲)) / (ϕ(b′_i, t̲) − ϕ(b′_{i−1}, t̲))`.

**Formalization Note** `b′_{i−1}` is the bundle of `S` with the least `lo`-value above `lo b`
(`bp`), and `b′_{i+1}` the bundle with the greatest `lo`-value below `lo b` (`bs`); both exist
exactly when `2 ≤ i ≤ l − 1`. After Step 1 the `lo`-values are pairwise distinct and the
`hi`-values strictly reverse their order (a survivor `b` and another survivor `b′` never satisfy
`hi b ≤ hi b′ ∧ lo b ≤ lo b′`), so this is the paper's labelling. -/
def ChordTestRemoves {n : ℕ} (hi lo : Bundle n → ℝ) (S : Finset (Bundle n)) (b : Bundle n) :
    Prop :=
  ∃ bp ∈ S, ∃ bs ∈ S, lo b < lo bp ∧ lo bs < lo b ∧
    (∀ c ∈ S, lo b < lo c → lo bp ≤ lo c) ∧ (∀ c ∈ S, lo c < lo b → lo c ≤ lo bs) ∧
    (lo bs - lo b) / (lo b - lo bp) ≤ (hi bs - hi b) / (hi b - hi bp)

/-- **One pass of Step 2** of Algorithm 1 (arXiv:2502.07863v4, p. 12): the labels are fixed at the
start of the pass and every `b′_i`, `2 ≤ i ≤ l − 1`, that passes the chord test is removed. -/
noncomputable def algPass {n : ℕ} (hi lo : Bundle n → ℝ) (S : Finset (Bundle n)) :
    Finset (Bundle n) :=
  S.filter fun b => ¬ ChordTestRemoves hi lo S b

/-- **Step 2 repeated** "until no bundles are removed during Step 2" (arXiv:2502.07863v4, Algorithm 1,
p. 12): starting from `S`, apply passes until a pass removes nothing. It terminates because a pass
that removes something strictly decreases the number of bundles. -/
noncomputable def algRepeat {n : ℕ} (hi lo : Bundle n → ℝ) (S : Finset (Bundle n)) :
    Finset (Bundle n) :=
  if h : algPass hi lo S = S then S else algRepeat hi lo (algPass hi lo S)
termination_by S.card
decreasing_by
  apply Finset.card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, h⟩

/-- **Algorithm 1: Generating the Minimal Optimal Menu** (arXiv:2502.07863v4, §3.2, p. 12). Input: the
set of bundles `B` and the values of `ϕ` at `t̄` and `t̲` (`hi = ϕ(·, t̄)`, `lo = ϕ(·, t̲)`).
Output: Step 1, then Step 2 repeated until a pass removes nothing. -/
noncomputable def algorithm1 {n : ℕ} (hi lo : Bundle n → ℝ) : Finset (Bundle n) :=
  algRepeat hi lo (algStep1 hi lo)

end ConstructiveBundling


