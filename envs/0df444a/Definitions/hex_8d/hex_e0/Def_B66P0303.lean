-- Prove2me | Definitions.hex_8d.hex_e0.Def_B66P0303
-- name    : B66P0303
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T05:28:56.142012+00:00
-- url     : https://prove2.me/theorems/8de0b8b2-49b3-59ec-a7be-5b823ab537a4
-- title:
--   Specified affine base, outside triples, and relation-span repair
-- statement:
--   Binary masks represent all points and relation supports. The first two normalized pairs share any difference from 1 to 15, and the third layer runs over all sorted three-element subsets. Repair means that the base mask is in the binary span of zero-XOR four-point relations available with the selected points.
-- source:
--   Formalized research result, inventory entry P03-03.

import Mathlib.Data.Fintype.BigOperators

namespace P0303

abbrev Triple := ℕ × ℕ × ℕ

def basePoints : List Nat := [0,1,2,4,8,15]

def baseBit (x : Nat) : Nat :=
  #[1,2,4,0,8,0,0,0,16,0,0,0,0,0,0,32][x]?.getD 0

def edgeBit (d : Nat) : Nat :=
  if 16≤d then 0 else #[0,3,5,6,9,10,12,48,17,18,20,40,24,36,34,33][d]?.getD 0

/-- For three distinct exterior points, zero-XOR fours can contain either two
    exterior points plus their unique base edge or all three points plus the
    forced base point. No zero-XOR four lies in the base alone or contains
    exactly one exterior point. Bits 0 through 5 log base coordinates and bits
    6,7,8 the three exterior coordinates. -/
def relationRows (p : Triple) : List Nat :=
  let (a,b,c) := p
  let d := edgeBit (a ^^^ b)
  let e := edgeBit (a ^^^ c)
  let f := edgeBit (b ^^^ c)
  let x := baseBit (a ^^^ b ^^^ c)
  (if d=0 then [] else [192+d]) ++ (if e=0 then [] else [320+e]) ++
    (if f=0 then [] else [384+f]) ++ (if x=0 then [] else [448+x])

def subsetXors : List Nat → List Nat
  | [] => [0]
  | r::rs => let v := subsetXors rs; v ++ v.map (fun w => r ^^^ w)

def repairs (p : Triple) : Bool := (subsetXors (relationRows p)).contains 63

/-- A perfect matching consists of three defined, pairwise disjoint base edges. -/
def perfectMatching (p : Triple) : Bool :=
  let (a,b,c) := p
  let d := edgeBit (a ^^^ b)
  let e := edgeBit (a ^^^ c)
  let f := edgeBit (b ^^^ c)
  d≠0 && e≠0 && f≠0 && d &&& e=0 && d &&& f=0 && e &&& f=0

def triplesFrom (s : List Nat) (a : Nat) : List Triple :=
  (s.filter (a<·)).flatMap fun b => (s.filter (b<·)).map fun c => (a,b,c)

def outside : List Nat := (List.range 48).map (·+16)
def thirds : List Nat := (List.range 16).map (·+48)
def thirdTriples : List Triple := thirds.flatMap (triplesFrom thirds)

def classificationSlice (a : Nat) : Bool :=
  (triplesFrom outside a).all (fun p => repairs p == perfectMatching p)

def shell (d : Nat) (p : Triple) : List Nat := [16,16+d,32,32+d,p.1,p.2.1,p.2.2]

def actualShellRepair (d : Nat) (p : Triple) : Bool :=
  let s := shell d p
  (s.flatMap (triplesFrom s)).any repairs

def allShellLabels : List (Nat × Triple) :=
  ((List.range 15).map (·+1)).flatMap (fun d => thirdTriples.map (fun t => (d,t)))

def matchingShellLabels : List (Nat × Triple) :=
  ((List.range 15).map (·+1)).flatMap (fun d => (thirdTriples.filter perfectMatching).map (fun t => (d,t)))

end P0303


