-- Prove2me | Definitions.hex_09.hex_68.Def_collatzStrictBoundedRunsEscape
-- name    : collatzStrictBoundedRunsEscape
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:35:00.262096+00:00
-- url     : https://prove2.me/theorems/09688745-0cd7-5f4a-8d1c-d38be4369093
-- title:
--   Escaping starts of the strict guarded Collatz words, clock cutoff words, and rational cutoff weights
-- statement:
--   Extends the definition bundles `collatzStrictBoundedRuns` (guarded maps $A,B$, guards, native starts $x\equiv 9\pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$, `Successful`, the word clock with $\kappa(A)=11$, $\kappa(B)=16$, and $\log_2$ as `logTwo`) and `collatzStrictBoundedRunsTau` ($\tau(x)\in\mathbb{N}\cup\{\infty\}$, the supremum of the clocks of words successful from $x$).
--
--   * `clockCutoffWords h` is the finite set of words over $\{A,B\}$ defined by $W_0=\{[\,]\}$ and $W_{h+1}=A\cdot W_{h+1-11}\,\cup\,B\cdot W_{h+1-16}$ (truncated subtraction): exactly the words $w$ with $\mathrm{wordClock}(w)\ge h$ all of whose proper prefixes have clock $<h$.
--   * `cutoffWeightA` $=0.6132$ and `cutoffWeightB` $=0.3863$ are two rational weights.
--   * `OnStrictCycle x`: some nonempty word $w$ is successful from $x$ and $\mathrm{walk}(w,x)=x$.
--   * `EscapesStrict x`: $\tau(x)=\infty$ and $x$ is not on a strict cycle.
--   * `escapingStarts N` $=\{x\in\mathbb{N} : x\le\lfloor N\rfloor,\ \texttt{EscapesStrict}\ x\}$ for real $N$, and `escapingCount N` is its cardinality.
--   * `r17Exponent` $=149/2000$.
--
--   All names live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunEscape.lean, sha256 3307f8419cf58e202df655415043c5bda26ede7691917621bbbc1abf09baf89a (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Definitions.hex_44.hex_88.Def_collatzStrictBoundedRunsTau

noncomputable section

namespace StrictBoundedRuns

def clockCutoffWords : ℕ → Finset (List Letter)
  | 0 => {[]}
  | h + 1 =>
      (clockCutoffWords (h + 1 - 11)).image (List.cons Letter.A) ∪
        (clockCutoffWords (h + 1 - 16)).image (List.cons Letter.B)
termination_by h => h
decreasing_by all_goals omega

def cutoffWeightA : ℝ := 6132 / 10000

def cutoffWeightB : ℝ := 3863 / 10000

def OnStrictCycle (x : ℕ) : Prop :=
  ∃ w : List Letter, w ≠ [] ∧ Successful w x ∧ walk w x = x

def EscapesStrict (x : ℕ) : Prop :=
  tau x = ⊤ ∧ ¬ OnStrictCycle x

def escapingStarts (N : ℝ) : Finset ℕ := by
  classical
  exact (Finset.range (Nat.floor N + 1)).filter EscapesStrict

def escapingCount (N : ℝ) : ℕ :=
  (escapingStarts N).card

def r17Exponent : ℝ := 149 / 2000

end StrictBoundedRuns

end


