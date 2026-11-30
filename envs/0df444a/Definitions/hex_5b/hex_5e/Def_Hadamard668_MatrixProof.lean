-- Prove2me | Definitions.hex_5b.hex_5e.Def_Hadamard668_MatrixProof
-- name    : Hadamard668_MatrixProof
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-27T09:12:16.032533+00:00
-- url     : https://prove2.me/theorems/5b5ee8e0-a63d-4abf-aed3-050fc8a45de1
-- title:
--   Matrix Proof
-- statement:
--   Definitions and structural lemmas for Matrix Proof, from Arthur Freitas Ramos, David Barros Hulak, Ruy J. G. B. de Queiroz (Arthur742Ramos/hadamard-668-lean; see pinned Apache-2.0 LICENSE and formalization.yaml)'s pinned Certified Hadamard matrix of order 668 development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/Arthur742Ramos/hadamard-668-lean/blob/78fbae8d69b6fdb66705b662469692d60e346ef0/Hadamard668/MatrixProof.lean

import Definitions.hex_ea.hex_77.Def_Hadamard668_CompactDistanceProof
set_option autoImplicit true
set_option maxHeartbeats 0
set_option maxRecDepth 100000
open scoped BigOperators
namespace Hadamard668
def intDot (xs ys : List ℤ) : ℤ :=
  (xs.zipWith (fun x y => x * y) ys).sum
def signOK (x : ℤ) : Bool := x == -1 || x == 1
def rowOfIndex (r : Nat) : List ℤ :=
  if r < 4 then topRowList r
  else coreRowList ((r - 4) / 166) ((r - 4) % 166)
def matrix668 (r c : Fin 668) : ℤ :=
  (rowOfIndex r.1)[c.1]!
end Hadamard668


