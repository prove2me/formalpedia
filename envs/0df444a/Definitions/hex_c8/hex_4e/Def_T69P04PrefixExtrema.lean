-- Prove2me | Definitions.hex_c8.hex_4e.Def_T69P04PrefixExtrema
-- name    : T69P04PrefixExtrema
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:07:56.081207+00:00
-- url     : https://prove2.me/theorems/c84e6d25-95da-54db-8dde-70e62b1acb53
-- title:
--   Fixed-cardinality subsets of binary words and their prefix boundary
-- statement:
--   Def.lean represents n-bit words as Fin n → Bool; a prefix is the initial segment of List.ofFn w, and a prefix set is the image of a legal finite word set under that prefix map. legalSets is the set of all finite word subsets with cardinality k. boundaryCount is the trie missing-child-edge count, written as total internal-prefix count plus one minus the leaf count. binaryPopcount is the binary digit count defined by Nat.binaryRec.
-- source:
--   P04:092, P04:093, P04:094; source records event IDs P04:slack:1795740539.381789:01, P04:slack:1795741124.296489:01, P04:slack:1795741701.498629:01

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Bits

set_option autoImplicit false
namespace FixedWeightPrefixBoundary


/-! The binary digit count, defined by the primitive binary recursion on naturals. -/
def binaryPopcount (n : ℕ) : ℕ :=
  n.binaryRec (·) (fun b _ f x => f (x + b.toNat)) 0


/-- A binary word of exactly `n` bits, indexed from the left by `Fin n`. -/
abbrev BitWord (n : ℕ) := Fin n → Bool

/-- The length-`i` prefix of an `n`-bit word. -/
def wordPrefix {n : ℕ} (i : ℕ) (w : BitWord n) : List Bool :=
  (List.ofFn w).take i

/-- The distinct length-`i` prefixes represented among the words in `S`. -/
def prefixSet {n : ℕ} (S : Finset (BitWord n)) (i : ℕ) : Finset (List Bool) :=
  S.image (wordPrefix i)

/-- Number of missing child edges in the trie of a nonempty fixed-length
member set: internal-prefix count plus one, minus the number of leaves. -/
def boundaryCount {n : ℕ} (S : Finset (BitWord n)) : ℕ :=
  (∑ i : Fin n, (prefixSet S i.val).card) + 1 - S.card

/-- All subsets of the `n`-bit word space containing exactly `k` members. -/
def legalSets (n k : ℕ) : Set (Finset (BitWord n)) :=
  {S | S.card = k}


end FixedWeightPrefixBoundary


