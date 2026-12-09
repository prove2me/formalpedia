-- Prove2me | Definitions.hex_52.hex_95.Def_PPSLattice_PointAndPermuteIdealChallenge
-- name    : PPSLattice_PointAndPermuteIdealChallenge
-- status  : Definition
-- author  : @studer
-- created : 2026-12-09T02:13:27.435811+00:00
-- url     : https://prove2.me/theorems/52950d0b-b24a-5cdf-95ad-2aad36f3a66a
-- title:
--   Explicit hidden-oracle challenge words for point-and-permute garbling
-- statement:
--   The exact encoded challenge at any cut as a function of a hidden-key oracle and a fixed table of replacement rows.
-- source:
--   WW24, point-and-permute garbling in Definition 4.1 and Theorem 4.2. Formal continuation of PPSLattice.pointAndPermute_cellChallenge_endpoints.

import Definitions.hex_47.hex_4f.Def_PPSLattice_PointAndPermuteCellChallenge

set_option autoImplicit false
set_option maxHeartbeats 1600000
open QAlgorithms.Complexity

namespace PPSLattice.GarbRows

def activeRowAt {n : ℕ} (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (i : Fin gs.length) : Row :=
  let prior := FixedTopology.run start (gs.take i.val)
  let g := gs[i]
  row (wireLabel (K g.left) (prior.getD g.left false)) (wireLabel (K g.right) (prior.getD g.right false))

/-- A port consists of its source wire number and its logical side. -/
def portKeyAt {n : ℕ} (K : ℕ → WireKeys n) (gs : List FixedTopology.Gate)
    (i : Fin gs.length) (r : Row) (port : Bool) : ℕ × Bool :=
  let g := gs[i]
  if port then (g.right,xor r.2 (K g.right).flip) else (g.left,xor r.1 (K g.left).flip)

def addressedPad {n : ℕ} (F : PRFFunction n) (K : ℕ → WireKeys n)
    (j : ℕ) (hidden : Bool) (oracle : Str → Label (n+1))
    (w : ℕ) (side : Bool) (address : Str) : Label (n+1) :=
  if w=j ∧ side=hidden then oracle address else F ((K w).key side) address

def realOracleRow {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (j : ℕ) (hidden : Bool) (oracle : Str → Label (n+1))
    (base i : ℕ) (g : FixedTopology.Gate) (r : Row) : Label (n+1) :=
  let a := xor r.1 (K g.left).flip
  let b := xor r.2 (K g.right).flip
  xorLabel (wireLabel (K (base+i)) (g.table a b))
    (xorLabel (addressedPad F K j hidden oracle g.left a (padAddress nonce i r false))
      (addressedPad F K j hidden oracle g.right b (padAddress nonce i r true)))

/-- All calls that need the substituted hidden seed go through the explicit
oracle function. The gate plaintext always uses ordinary locally known data. -/
def oracleHybridTable {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (j : ℕ) (hidden : Bool) (oracle : Str → Label (n+1))
    (cut : ℕ) (i : Fin gs.length) (randomRows : Table (n+1)) : Table (n+1) :=
  fun r => if cellNumber i.val r < cut ∧ r ≠ activeRowAt K start gs i then randomRows r else
    realOracleRow F nonce K j hidden oracle start.length i.val gs[i] r

/-- The exact challenge format with two explicit pad/row tables. -/
def oracleChallengeWord {n : ℕ} (F : PRFFunction n) (nonce : Str)
    (K : ℕ → WireKeys n) (start : Str) (gs : List FixedTopology.Gate)
    (outs : List ℕ) (j : ℕ) (hidden : Bool) (O : Str → Label (n+1))
    (cut : ℕ) (R : Fin gs.length → Table (n+1)) : Str :=
  nonce ++ (List.ofFn (fun i => tableWord (oracleHybridTable F nonce K start gs j hidden O cut i (R i)))).flatten ++
    realOutputMasks K outs

end PPSLattice.GarbRows


