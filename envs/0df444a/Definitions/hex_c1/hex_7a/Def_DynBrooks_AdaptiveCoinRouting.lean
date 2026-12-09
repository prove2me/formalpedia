-- Prove2me | Definitions.hex_c1.hex_7a.Def_DynBrooks_AdaptiveCoinRouting
-- name    : DynBrooks_AdaptiveCoinRouting
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T12:27:09.889669+00:00
-- url     : https://prove2.me/theorems/c17ac9f9-7218-5526-ba38-7468602e60cd
-- title:
--   Predictable addressing of an independent bank of random words
-- statement:
--   A route for $w$-bit words chooses the address of read $n$ as a function of its first $n$ answers. Given an address-indexed bank $v$, the chronological sequence $u$ is determined recursively by
--   $$u_n=v_{f(n,u_{<n})}.$$
--   Conversely, from a chronological sequence one can recover the word sent to each address by taking the first read directed there. The value at an unvisited address is set to zero.
--
--   This is a coupling of the sequential coin instruction of the word RAM with numbered virtual coin tapes. It is an auxiliary construction for the simultaneous live and background instances in Appendix A.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF 58–59), proof of Lemma 3.4. Auxiliary probabilistic model for the sequential coin instruction of DynBrooks_Machine. Mathlib at 0df444a, Mathlib/Probability/ProductMeasure.lean (infinitePi_map_restrict and eq_infinitePi) and Mathlib/Probability/Independence/InfinitePi.lean (map_infinitePi_infinitePi_of_inj).

import Definitions.hex_e0.hex_6e.Def_DynBrooks_Machine

namespace DynBrooks

/-- The address of the next virtual word may use the chronological prefix already read. -/
abbrev CoinRoute (w : ℕ) := (n : ℕ) → (Fin n → BitVec w) → ℕ

def routeAddr {w : ℕ} (f : CoinRoute w) (ω : ℕ → BitVec w) (n : ℕ) : ℕ :=
  f n (fun i => ω i)

/-- Read an address-indexed bank of words in the order requested by the route. -/
def routedRead {w : ℕ} (f : CoinRoute w) (v : ℕ → BitVec w) (n : ℕ) : BitVec w :=
  v (f n (fun i => routedRead f v i.val))
termination_by n

open Classical in
/-- The word delivered at address a. The value at an unvisited address is zero. -/
noncomputable def unpackTape {w : ℕ} (f : CoinRoute w) (ω : ℕ → BitVec w) (a : ℕ) : BitVec w :=
  if h : ∃ n, routeAddr f ω n = a then ω (Nat.find h) else 0

end DynBrooks


