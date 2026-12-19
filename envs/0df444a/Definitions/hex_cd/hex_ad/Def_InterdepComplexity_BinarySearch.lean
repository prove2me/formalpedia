-- Prove2me | Definitions.hex_cd.hex_ad.Def_InterdepComplexity_BinarySearch
-- name    : InterdepComplexity_BinarySearch
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-19T15:59:37.552077+00:00
-- url     : https://prove2.me/theorems/cdadf04f-47b8-590c-b345-526311572100
-- title:
--   Binary search with query count; candidate ratios of Lemma 3.1
-- statement:
--   Binary search over a list of real numbers, with a count of the oracle calls it makes, and the candidate list of Lemma 3.1.
--
--   1. `bsIdx Q L lo hi` searches the index interval $[lo, hi]$ for the first index $i$ at which the oracle $Q:\mathbb R\to\{\mathrm{true},\mathrm{false}\}$ answers true on the entry $L_i$. It queries the midpoint $\lfloor (lo+hi)/2\rfloor$ and recurses on the half that contains the answer. It returns the index found together with the number of oracle calls made.
--   2. `bsearch Q L` runs `bsIdx` on the whole list and returns the entry at the index found, together with the number of calls.
--   3. `detCandidates ρ` is the list of the distinct values $1/\rho_i(s)$, for $i\in[n]$ and $s\in[k]^n$, sorted increasingly. By Lemma 3.1, the optimal deterministic ratio $R^*_D$ is one of these values.
--
--   These are the objects of the binary-search reduction of Lemma 3.1, which solves the optimization problem Det with $O(\log N)$ calls to a Det$_\gamma$ oracle.
-- source:
--   Loiseau, Mauras and Xu, Complexity of Auctions with Interdependence, arXiv:2603.18668v1, Lemma 3.1 and its proof, p. 8 (PDF 9)

import Mathlib
import Definitions.hex_cf.hex_11.Def_InterdepComplexity_Model

namespace InterdepComplexity

/-- Binary search for the first index `i ∈ [lo, hi]` at which the oracle `Q` answers `true`
on the list entry `L[i]`. Returns the index found and the number of oracle calls made. -/
noncomputable def bsIdx (Q : ℝ → Bool) (L : List ℝ) (lo hi : ℕ) : ℕ × ℕ :=
  if lo < hi then
    if Q (L.getD ((lo + hi) / 2) 0) then
      ((bsIdx Q L lo ((lo + hi) / 2)).1, (bsIdx Q L lo ((lo + hi) / 2)).2 + 1)
    else
      ((bsIdx Q L ((lo + hi) / 2 + 1) hi).1, (bsIdx Q L ((lo + hi) / 2 + 1) hi).2 + 1)
  else (lo, 0)
termination_by hi - lo
decreasing_by all_goals omega

/-- Binary search over a list sorted in increasing order: returns the first entry on which the
oracle `Q` answers `true`, together with the number of oracle calls. -/
noncomputable def bsearch (Q : ℝ → Bool) (L : List ℝ) : ℝ × ℕ :=
  ((L.getD (bsIdx Q L 0 (L.length - 1)).1 0), (bsIdx Q L 0 (L.length - 1)).2)

/-- The candidate values `1 / ρ_i(s)` of the optimal deterministic ratio (Lemma 3.1), without
repetitions and sorted increasingly. -/
noncomputable def detCandidates {n k : ℕ} (ρ : Fin n → Profile n k → ℝ) : List ℝ :=
  ((Finset.univ : Finset (Fin n × Profile n k)).image (fun p => 1 / ρ p.1 p.2)).sort (· ≤ ·)

end InterdepComplexity


