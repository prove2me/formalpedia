-- Prove2me | Definitions.hex_c9.hex_6b.Def_collatzStrictBoundedRunsBackward
-- name    : collatzStrictBoundedRunsBackward
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T18:24:21.617779+00:00
-- url     : https://prove2.me/theorems/c96b7de9-b02f-5a03-9962-4bab31de3c24
-- title:
--   Strict one-step predecessors and their residue classes modulo $10\cdot 3^{10}$
-- statement:
--   Extends the definition bundles `collatzStrictBoundedRuns` (letters $A,B$, guards, native starts $x\equiv 9\pmod{10}$, the guarded maps $\mathrm{step}(a,x)$), `collatzStrictBoundedRunsTau`, `collatzStrictBoundedRunsEscape`, `collatzStrictBoundedRunsOrbit` and `collatzStrictBoundedRunsCycle`.
--
--   * `StrictPredecessor a y`: there is a native $x$ whose $a$-guard holds and $\mathrm{step}(a,x)=y$. `HasStrictPredecessor y`: this holds for $a=A$ or $a=B$.
--   * `oneStepBackwardPeriod` $=590490=10\cdot 3^{10}$.
--   * `aBackwardResidues` $=\{11799+21870\,i : 0\le i<27\}$ (the 27 lifts of a class modulo $10\cdot 3^7=21870$; `aBackwardResidue` and `aBackwardResidueEmbedding` are the parametrisation), and `oneStepBackwardResidues` $=\{729\}\cup$ `aBackwardResidues`.
--   * `oneStepBackwardWindow` $=\{y<590490 : y \bmod 590490\in$ `oneStepBackwardResidues`$\}$.
--   * `backwardNativeResidues` $=\{9+10\,i : 0\le i<59049\}$, the native residues below $590490$ (with `backwardNativeResidue` and `backwardNativeResidueEmbedding`).
--
--   All names live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR9.lean, sha256 816e36bf0301f00454bafd3f4530e8a7e3e91d29464570ed1b2cc77f10067017 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_4c.hex_0f.Def_collatzStrictBoundedRunsCycle

noncomputable section

namespace StrictBoundedRuns

/-- A strict one-step predecessor uses one of the original guarded rows. -/
def StrictPredecessor (a : Letter) (y : ℕ) : Prop :=
  ∃ x : ℕ, Native x ∧ Guard a x ∧ step a x = y

def HasStrictPredecessor (y : ℕ) : Prop :=
  ∃ a : Letter, StrictPredecessor a y

/-- A common period for both one-step backward endpoint conditions. -/
def oneStepBackwardPeriod : ℕ := 590490

/-- The `27` lifts of the `A` class to the common period. -/
def aBackwardResidue (i : ℕ) : ℕ := 11799 + 21870 * i

def aBackwardResidueEmbedding : ℕ ↪ ℕ where
  toFun := aBackwardResidue
  inj' := by
    intro i j h
    unfold aBackwardResidue at h
    omega

def aBackwardResidues : Finset ℕ :=
  (Finset.range 27).map aBackwardResidueEmbedding

/-- The full one-step backward set in a common period: `27` `A` classes and one `B` class. -/
def oneStepBackwardResidues : Finset ℕ :=
  insert 729 aBackwardResidues

/-- The actual predecessor endpoints in the canonical full period. -/
def oneStepBackwardWindow : Finset ℕ :=
  (Finset.range oneStepBackwardPeriod).filter
    (fun y => y % oneStepBackwardPeriod ∈ oneStepBackwardResidues)

/-- The native endpoints in the same period, written without enumeration. -/
def backwardNativeResidue (i : ℕ) : ℕ := 9 + 10 * i

def backwardNativeResidueEmbedding : ℕ ↪ ℕ where
  toFun := backwardNativeResidue
  inj' := by
    intro i j h
    unfold backwardNativeResidue at h
    omega

def backwardNativeResidues : Finset ℕ :=
  (Finset.range 59049).map backwardNativeResidueEmbedding

end StrictBoundedRuns

end


