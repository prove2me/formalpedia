-- Prove2me | Definitions.hex_84.hex_54.Def_DynBrooks_PackedTournament
-- name    : DynBrooks_PackedTournament
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T14:58:58.43668+00:00
-- url     : https://prove2.me/theorems/84545a53-ecbc-5757-afaa-643043137ab5
-- title:
--   Mutable packed key array with logarithmic subtree-minimum repair
-- statement:
--   Keep arbitrary unsigned sparse-bank keys in consecutive array slots $1,\ldots,n$. At position $i$ cache the minimum of its own key and the cached minima of children $2i$ and $2i+1$ that exist within the array. To repair the cache, process positions $$i,\lfloor i/2\rfloor,\lfloor i/4\rfloor,\ldots,1$$ in this order. A new key occupies the next slot. Deleting any slot overwrites it with the original last key and drops the former last slot; repair is required on at most two paths. The executable update functions and the represented set of keys are included.
-- source:
--   Original dense unpermuted key array and subtree-minimum maintenance for the one-memory sparse-bank lowering. P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4.

import Mathlib

namespace DynBrooks

/-- All occupied keys are held at dense indices 1 through n; there is no
ordering assumption on this array. Each separate cache word is its subtree minimum. -/
def bankNodeMin (n : ℕ) (keys cache : ℕ → ℕ) (i : ℕ) : ℕ :=
  min (keys i) (min (if 2*i ≤ n then cache (2*i) else keys i)
                    (if 2*i+1 ≤ n then cache (2*i+1) else keys i))

def TournamentValid (n : ℕ) (keys cache : ℕ → ℕ) : Prop :=
  ∀ i, 0 < i → i ≤ n → cache i = bankNodeMin n keys cache i

/-- The order visits a child before its parent. -/
def tournamentPath (i : ℕ) : List ℕ :=
  if h : i=0 then [] else i :: tournamentPath (i/2)
termination_by i
decreasing_by omega

def refreshTournament (n : ℕ) (keys cache : ℕ → ℕ) (i : ℕ) : ℕ → ℕ :=
  (tournamentPath i).foldl (fun h j => Function.update h j (bankNodeMin n keys h j)) cache

def insertedKeys (n : ℕ) (keys : ℕ → ℕ) (v : ℕ) := Function.update keys (n+1) v

def insertedCache (n : ℕ) (keys cache : ℕ → ℕ) (v : ℕ) :=
  refreshTournament (n+1) (insertedKeys n keys v) (Function.update cache (n+1) v) ((n+1)/2)

/-- Move the last key into the vacancy, dropping the last slot. The inclusive
array positions 1 through n-1 are the new active range. -/
def erasedKeys (n : ℕ) (keys : ℕ → ℕ) (i : ℕ) :=
  if i<n then Function.update keys i (keys n) else keys

def erasedCache (n : ℕ) (keys cache : ℕ → ℕ) (i : ℕ) :=
  let c := refreshTournament (n-1) keys cache (n/2)
  if i<n then refreshTournament (n-1) (erasedKeys n keys i) c i else c

def denseKeys (n : ℕ) (keys : ℕ → ℕ) : Finset ℕ := (Finset.Icc 1 n).image keys

end DynBrooks


