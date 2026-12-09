-- Prove2me | Definitions.hex_7c.hex_aa.Def_DynApproxIdx_Main_MajorityReference
-- name    : DynApproxIdx_Main_MajorityReference
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T15:56:16.481997+00:00
-- url     : https://prove2.me/theorems/7caa2621-d350-5287-8f16-8a7fb464f7a2
-- title:
--   Majority paths of prefix tries on multisets of words
-- statement:
--   The path follows a strict-majority child and stops when no such child exists. Following any prefix retains exactly the multiset of suffixes belonging to keys with that prefix. If the query continues past its first divergence from the reference, the child containing that next query symbol holds at most half as many keys as the original dictionary.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Section 8, Fact 8.2; Cole, Gottlieb and Lewenstein, STOC 2004, centroid paths for errata searches.

import Definitions.hex_57.hex_d5.Def_DynApproxIdx_Main_ErrataDivergence

namespace DynApproxIdx.Main.MajorityReference
open ErrataDivergence

/-- Child bucket of the prefix trie, with the common letter removed from every key.
All copies are preserved. -/
def child (c : ℕ) (keys : List Word) : List Word :=
  keys.filterMap fun w => match w with
    | [] => none
    | x::xs => if c=x then some xs else none

/-- Select the unique child holding more than half the current keys, if one exists. -/
def choose (keys : List Word) : Option ℕ :=
  (keys.filterMap List.head?).find? fun c => keys.length < 2*(child c keys).length

def path : ℕ → List Word → Word
  | 0,_ => []
  | f+1,keys => match choose keys with
    | none => []
    | some c => c :: path f (child c keys)

def follow (keys : List Word) : Word → List Word
  | [] => keys
  | c::cs => follow (child c keys) cs

def height (keys : List Word) := (keys.map List.length).foldr max 0

def heavy (keys : List Word) := path (height keys) keys

/-- Descend past the first letter that differs from the heavy path. -/
def offChild (keys : List Word) (p : Word) :=
  follow keys (p.take (lcp (heavy keys) p + 1))

end DynApproxIdx.Main.MajorityReference


