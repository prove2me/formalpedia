-- Prove2me | Definitions.hex_30.hex_67.Def_Hadamard668_ListCompactCertificate
-- name    : Hadamard668_ListCompactCertificate
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T08:50:41.219383+00:00
-- url     : https://prove2.me/theorems/30675128-1795-59a3-a83f-a48be8947fc3
-- title:
--   List Compact Certificate
-- statement:
--   Definitions and structural lemmas for List Compact Certificate, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/hadamard-668-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Certified Hadamard matrix of order 668 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/ListCompactCertificate.lean

import Definitions.hex_f8.hex_95.Def_Hadamard668_ListCorrelationProof
import Mathlib
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Hadamard668
def relativeOffset (d1 d2 : Bool) (n i j : Nat) : Nat :=
  if d1 then
    if d2 then (n - j) + i else j + i
  else
    if d2 then (n - j) + (n - i) else j + (n - i)
def baseDistanceList (a b q : Nat) (right : Bool) (k : Nat) : Nat :=
  (baseListTable a b q right)[k]!
def baseLookupList (a b q : Nat) (right : Bool) (k : Nat) : Nat :=
  (baseExpectedTable a b q right)[k % 166]!
def topDistanceList (t a q k : Nat) : Nat :=
  (topListTable t a q)[k]!
def topLookupList (t a q k : Nat) : Nat :=
  (topExpectedTable t a q)[k % 166]!
def topPrefixList (t : Nat) : List ℤ :=
  (top668[t]!).take 4
def leftRowList (a : Nat) : List ℤ :=
  left668[a]!
def baseBlockList (a q : Nat) : List ℤ :=
  (bases668[a]!)[q]!
def directionBit (a q : Nat) : Bool :=
  (dirs668[a]!)[q]!
def topRowList (t : Nat) : List ℤ :=
  topPrefixList t ++ topChunkList t 0 ++ topChunkList t 1 ++
    topChunkList t 2 ++ topChunkList t 3
def coreRowList (a i : Nat) : List ℤ :=
  leftRowList a ++
    shiftList (directionBit a 0) i (baseBlockList a 0) ++
    shiftList (directionBit a 1) i (baseBlockList a 1) ++
    shiftList (directionBit a 2) i (baseBlockList a 2) ++
    shiftList (directionBit a 3) i (baseBlockList a 3)
def leftDistanceList (a b : Nat) : Nat :=
  hammingInt (leftRowList a) (leftRowList b)
def coreDistanceReducedList (a i b j : Nat) : Nat :=
  leftDistanceList a b +
    baseLookupList a b 0 false
      (relativeOffset (directionBit a 0) (directionBit b 0) 166 i j) +
    baseLookupList a b 1 false
      (relativeOffset (directionBit a 1) (directionBit b 1) 166 i j) +
    baseLookupList a b 2 false
      (relativeOffset (directionBit a 2) (directionBit b 2) 166 i j) +
    baseLookupList a b 3 false
      (relativeOffset (directionBit a 3) (directionBit b 3) 166 i j)
def topCoreDistanceList (t a i : Nat) : Nat :=
  hammingInt (topPrefixList t) (leftRowList a) +
    topLookupList t a 0 i + topLookupList t a 1 i +
    topLookupList t a 2 i + topLookupList t a 3 i
def topTopDistanceList (t u : Nat) : Nat :=
  hammingInt (topPrefixList t) (topPrefixList u) +
    hammingInt (topChunkList t 0) (topChunkList u 0) +
    hammingInt (topChunkList t 1) (topChunkList u 1) +
    hammingInt (topChunkList t 2) (topChunkList u 2) +
    hammingInt (topChunkList t 3) (topChunkList u 3)
def corePairCheckList (a b : Nat) : Bool :=
  (List.range 166).all (fun i =>
    (List.range 166).all (fun j =>
      if a < b || (a == b && i < j) then
        coreDistanceReducedList a i b j == 334
      else true))
def topCoreCheckList : Bool :=
  (List.range 4).all (fun t =>
    (List.range 4).all (fun a =>
      (List.range 166).all (fun i =>
        topCoreDistanceList t a i == 334)))
def topTopCheckList : Bool :=
  (List.range 4).all (fun t =>
    (List.range 4).all (fun u =>
      if t < u then topTopDistanceList t u == 334 else true))
end Hadamard668


