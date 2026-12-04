-- Prove2me | Definitions.hex_d6.hex_44.Def_collatzStrictBoundedRunsOrbit
-- name    : collatzStrictBoundedRunsOrbit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-03T15:59:46.593454+00:00
-- url     : https://prove2.me/theorems/d644d057-bbbb-5b64-8cda-2ed7f0e09433
-- title:
--   Cut states along one successful orbit, and infinite guarded itineraries
-- statement:
--   Extends the definition bundles `collatzStrictBoundedRuns` (guarded maps $A,B$, guards, native starts $x\equiv 9\pmod{10}$, the composite map $\mathrm{walk}(w,\cdot)$, `Successful`, the word clock), `collatzStrictBoundedRunsTau` and `collatzStrictBoundedRunsEscape` (which holds the exponent `r17Exponent` $=149/2000$).
--
--   * `oneOrbitCutState w x i` $=\mathrm{walk}(w_{<i},x)$, the state reached from $x$ after the first $i$ letters of $w$ (all of $w$ when $i\ge |w|$).
--   * `OneOrbitCutStatesDistinct w x`: the cut states for $0\le i\le |w|$ are pairwise distinct.
--   * `oneOrbitLowCuts H w x` $=\{i\le |w| : \mathrm{walk}(w_{<i},x)\le H\}$ for real $H$.
--   * `oneOrbitOccupationConstant` $=2^{101}$.
--   * For $e:\mathbb{N}\to\{A,B\}$, `itineraryPrefix e n` $=[e(0),\dots,e(n-1)]$ and `itineraryState e x n` $=\mathrm{walk}([e(0),\dots,e(n-1)],x)$.
--   * `InfiniteItinerary x e`: every finite prefix of $e$ is successful from $x$.
--   * `EventuallyPeriodicItinerary e`: there are $m$ and $p>0$ with $e(m+p+n)=e(m+n)$ for all $n$.
--
--   All names live in the namespace `StrictBoundedRuns`.
-- source:
--   collatz-frontier (private repo), research/lean-htheta/BoundedRunR7.lean, sha256 57f22377b81ecd60c62e5f31791a4ef0272ecd247c4c0495d9bd4adbd35cec78 (namespace StrictBoundedRuns). Original formalization of this contribution; no external source. Definitions only.

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Definitions.hex_09.hex_68.Def_collatzStrictBoundedRunsEscape

noncomputable section

namespace StrictBoundedRuns

def oneOrbitCutState (w : List Letter) (x i : ℕ) : ℕ :=
  walk (w.take i) x

def OneOrbitCutStatesDistinct (w : List Letter) (x : ℕ) : Prop :=
  ∀ ⦃i j : ℕ⦄, i ≤ w.length → j ≤ w.length →
    oneOrbitCutState w x i = oneOrbitCutState w x j → i = j

def oneOrbitLowCuts (H : ℝ) (w : List Letter) (x : ℕ) : Finset ℕ := by
  classical
  exact (Finset.range (w.length + 1)).filter
    (fun i => (oneOrbitCutState w x i : ℝ) ≤ H)

def oneOrbitOccupationConstant : ℝ := (2 : ℝ) ^ (101 : ℕ)

def itineraryPrefix (e : ℕ → Letter) : ℕ → List Letter
  | 0 => []
  | n + 1 => itineraryPrefix e n ++ [e n]

def itineraryState (e : ℕ → Letter) (x n : ℕ) : ℕ :=
  walk (itineraryPrefix e n) x

def InfiniteItinerary (x : ℕ) (e : ℕ → Letter) : Prop :=
  ∀ n, Successful (itineraryPrefix e n) x

def EventuallyPeriodicItinerary (e : ℕ → Letter) : Prop :=
  ∃ m p : ℕ, 0 < p ∧ ∀ n, e (m + p + n) = e (m + n)

end StrictBoundedRuns

end


