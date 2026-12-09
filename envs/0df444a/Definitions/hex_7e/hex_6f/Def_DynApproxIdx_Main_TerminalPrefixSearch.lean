-- Prove2me | Definitions.hex_7e.hex_6f.Def_DynApproxIdx_Main_TerminalPrefixSearch
-- name    : DynApproxIdx_Main_TerminalPrefixSearch
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:47:49.510633+00:00
-- url     : https://prove2.me/theorems/7e6f1435-e201-50d3-83a7-001a8c98188f
-- title:
--   Binary rank searches on sorted terminal strings
-- statement:
--   For a lexicographically sorted sequence of terminal words that may contain duplicates, two binary searches return a half-open rank interval containing exactly the words having the query as a prefix. Both endpoints may equal the array length, every probed rank is valid, and the total number of longest-common-prefix queries is at most twice the ceiling logarithm of one plus the number of terminals.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2, footnote 8 (lexicographically ordered terminal searches using LCP).

import Definitions.hex_10.hex_fe.Def_DynApproxIdx_Main_GreedyPrefixEdits

namespace DynApproxIdx.Main.TerminalPrefixSearch

/-- Compare the dictionary key's prefix of pattern length with the pattern.
One common-prefix lookup plus at most one alphabet comparison suffices. -/
def keyCmp (p s : List ℕ) : Ordering :=
  match GreedyPrefix.strip p s with
  | ([],_) => .eq
  | (_::_,[]) => .lt
  | (x::_,y::_) => compare y x

/-- A trace of an actual half-open binary search. References past the array end
are never probed. The implicit right sentinel allows an empty answer. -/
def seek : ℕ → ℕ → ℕ → (ℕ → Bool) → ℕ × List ℕ
  | 0,lo,_,_ => (lo,[])
  | _+1,lo,0,_ => (lo,[])
  | f+1,lo,d+1,test =>
    let half := (d+1)/2
    let j := lo+half
    let result := if test j then seek f lo half test else seek f (j+1) (d-half) test
    (result.1,j::result.2)

def test (strict : Bool) (p : List ℕ) (keys : List (List ℕ)) (j : ℕ) : Bool :=
  match keyCmp p (keys[j]?.getD []) with
  | .lt => false
  | .gt => true
  | .eq => !strict

def run (strict : Bool) (p : List ℕ) (keys : List (List ℕ)) :=
  seek (Nat.clog 2 (keys.length+1)) 0 keys.length (test strict p keys)

end DynApproxIdx.Main.TerminalPrefixSearch


