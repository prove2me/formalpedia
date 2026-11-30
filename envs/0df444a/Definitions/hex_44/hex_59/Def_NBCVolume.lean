-- Prove2me | Definitions.hex_44.hex_59.Def_NBCVolume
-- name    : NBCVolume
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T18:21:03.741797+00:00
-- url     : https://prove2.me/theorems/4459d10c-5a6e-5e6d-964e-bddfc694d033
-- title:
--   NBCVolume
-- statement:
--   Definitions and structural lemmas for NBCVolume, from ukiyois (ukiyois/hs-virial-nbc-identity; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Hard-sphere Mayer no-broken-circuit volume identity and 3D fork-packing bound development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ukiyois/hs-virial-nbc-identity/blob/6ff2cea17ea9320d8974b76f26bd502b4a4076a9/lean/NBCVolume.lean

import Definitions.hex_05.hex_6e.Def_GraphicMatroid
set_option autoImplicit true
namespace HsVirial
def sumNat : List Nat -> Nat
  | [] => 0
  | a :: as => a + sumNat as
def indicator (p : Bool) (a : Nat) : Nat :=
  if p then a else 0
def nbcMultiplicity {X T : Type} (trees : List T)
    (region : T -> X -> Bool) (x : X) : Nat :=
  sumNat (trees.map (fun t => indicator (region t x) 1))
def nbcRegionWeight {X T : Type} (points : List X) (weight : X -> Nat)
    (region : T -> X -> Bool) (t : T) : Nat :=
  sumNat (points.map (fun x => indicator (region t x) (weight x)))
def pointwiseNbcWeight {X T : Type} (points : List X) (trees : List T)
    (weight : X -> Nat) (region : T -> X -> Bool) : Nat :=
  sumNat (points.map (fun x => weight x * nbcMultiplicity trees region x))
def nbcVolumeSum {X T : Type} (points : List X) (trees : List T)
    (weight : X -> Nat) (region : T -> X -> Bool) : Nat :=
  sumNat (trees.map (nbcRegionWeight points weight region))
def sumInt : List Int -> Int
  | [] => 0
  | a :: as => a + sumInt as
def paritySign : Nat -> Int
  | 0 => 1
  | n + 1 => -paritySign n
def allActive {E : Type} (active : E -> Bool) : List E -> Bool
  | [] => true
  | e :: es => if active e then allActive active es else false
def signedMayerTerm {E : Type} (connected : List E -> Bool)
    (active : E -> Bool) (edges : List E) : Int :=
  if connected edges then
    if allActive active edges then paritySign edges.length else 0
  else 0
def signedMayerSum {E : Type} (graphs : List (List E))
    (connected : List E -> Bool) (active : E -> Bool) : Int :=
  sumInt (graphs.map (signedMayerTerm connected active))
def activeGraphSum {E : Type} (graphs : List (List E))
    (connected : List E -> Bool) (active : E -> Bool) : Int :=
  sumInt ((graphs.filter (allActive active)).map (fun edges =>
    if connected edges then paritySign edges.length else 0))
def signedList {A : Type} (xs : List A) (size : A -> Nat) : Int :=
  sumInt (xs.map (fun a => paritySign (size a)))
structure NBCPairing (A : Type) where
  all : List A
  good : List A
  badPairs : List (A × A)
  size : A -> Nat
  rank : Nat
  decomposition :
    all = good ++ badPairs.flatMap (fun p => [p.1, p.2])
  opposite : forall p : A × A,
    paritySign (size p.1) + paritySign (size p.2) = 0
  goodParity : forall a, a ∈ good ->
    paritySign (size a) = paritySign rank
def signedConnectedLedger {A : Type} (connectedSubgraphs : List A)
    (size : A -> Nat) : Int :=
  signedList connectedSubgraphs size
def nbcTreeLedger {A : Type} (nbcTrees : List A) (size : A -> Nat) : Int :=
  signedList nbcTrees size
def nbcSignedCount {A : Type} (trees : List A) (rank : Nat) : Int :=
  sumInt (trees.map (fun _ => paritySign rank))
end HsVirial


