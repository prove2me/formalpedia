-- Prove2me | Definitions.hex_24.hex_45.Def_NearlyOptimalListLabeling_Problem
-- name    : NearlyOptimalListLabeling_Problem
-- status  : Definition
-- author  : @ajhconway
-- created : 2026-12-03T20:38:52.36629+00:00
-- url     : https://prove2.me/theorems/244557bd-9888-52f7-bfec-dab493cdf91f
-- title:
--   Prefix and whole-phase bounds for list labeling
-- statement:
--   An online policy uses a ranked layout with strictly increasing positions in the physical array. Its expected charge sums the charges of edits in a fixed trace. A preloaded batch can choose its initial placement before receiving any edits. The batch bound controls every insertion prefix. The whole-phase bound starts from an arbitrary given placement and includes the expected relocations needed to set up the phase.
--
--   The excess $\delta=(m-n)/n$ is relative to the live item limit, and the vacant fraction $(m-n)/m$ is relative to the physical array. The two rate functions are $L(n)\log_2^3 L(n)$ and $L(n)^2\log_2^3 L(n)$, with $L(n)=\log_2(\max(n,4))$. The half-array predicate starts empty in $2n$ slots and accepts up to $n$ insertions.
--
--   **Formalization note.** $\log_2(\max(n,4))$ fixes the small-size log convention. The reused cost model charges one for an edit plus the surviving keys that change slots, so the paper's move count and this charge have the same asymptotic bounds. A batch bound controls every prefix from a chosen initialization, while a completion bound charges relocation from a given layout and controls the full phase.
-- source:
--   Bender et al., Nearly Optimal List Labeling, arXiv:2405.00807v1, §§2–3 and Appendix A, pp. 2–3. https://arxiv.org/pdf/2405.00807v1#page=3

import Definitions.hex_46.hex_bf.Def_OnlineListLabeling_OnlineCost

open scoped ENNReal

namespace NearlyOptimalListLabeling

open OnlineListLabeling

/-- Logarithms are base two. Clipping only changes finitely many small sizes. -/
noncomputable def logSize (n : ℕ) : ℝ := Real.logb 2 (max n 4 : ℕ)

noncomputable def logLog (n : ℕ) : ℝ := Real.logb 2 (logSize n)

noncomputable def seeSawRate (n : ℕ) : ℝ := logSize n * logLog n ^ 3

noncomputable def fullRate (n : ℕ) : ℝ := logSize n * seeSawRate n

/-- Fractional excess relative to the live item limit (Theorem 1). -/
noncomputable def excess (n m : ℕ) : ℝ := ((m : ℝ) - n) / n

/-- Fraction of the physical array that is empty (Appendix A). -/
noncomputable def vacancy (n m : ℕ) : ℝ := ((m : ℝ) - n) / m

/-- Expected charge of a preloaded run. Its initial state is chosen before seeing any edits. -/
noncomputable def expectedFrom {m ceiling start n : ℕ}
    (A : Policy (Layout m) ceiling) (initial : PMF (A.State start))
    (edits : Trace ceiling start n) : ℝ≥0∞ :=
  let cost := (A.run relabelCharge initial edits).map Prod.snd
  ∑' c : ℕ, cost c * c

/-- Prefix guarantee for up to `inserts` insertions after a free setup of `start` items. -/
def BatchBound (m start inserts : ℕ) (bound : ℝ) : Prop :=
  ∃ A : Policy (Layout m) (start + inserts), ∃ initial : PMF (A.State start),
    ∀ n (edits : Trace (start + inserts) start n), edits.insertOnly →
      expectedFrom A initial edits ≤ ENNReal.ofReal (edits.length * bound)

/-- A whole-phase guarantee, including a one-time setup charge. -/
def CompletionBound (m start inserts : ℕ) (budget : ℝ) : Prop := by
  classical
  exact
    ∀ before : Layout m start,
      ∃ A : Policy (Layout m) (start + inserts), ∃ initial : PMF (A.State start),
        let setup := ∑' state : A.State start,
          initial state * ((Finset.univ.filter fun r => before r ≠ A.layout state r).card : ℝ≥0∞)
        ∀ n (edits : Trace (start + inserts) start n), edits.insertOnly →
          edits.length = inserts → setup + expectedFrom A initial edits ≤ ENNReal.ofReal budget

/-- An algorithm for the half-full regime, uniformly over all instance sizes. -/
def HalfArrayBound (t : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → BatchBound (2 * n) 0 n (t n)

end NearlyOptimalListLabeling


