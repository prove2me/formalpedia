-- Prove2me | Definitions.hex_1a.hex_bf.Def_Scott1980_Neighborhood_Theorem88d
-- name    : Scott1980_Neighborhood_Theorem88d
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-29T21:54:12.2677+00:00
-- url     : https://prove2.me/theorems/1abff547-8dbf-5b62-958f-2b215d1594d6
-- title:
--   Theorem88d
-- statement:
--   Definitions and structural lemmas for Theorem88d, from Lars Warren Ericson (catskillsresearch/scott1980; see pinned Apache-2.0 LICENSE, NOTICE, and formalization.yaml)'s pinned Scott 1981: Universality of the neighborhood system U (Theorem 8.8) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/catskillsresearch/scott1980/blob/ef6c05671582b7883ecd40b7081b642ce5351963/Scott1980/Neighborhood/Theorem88d.lean

import Definitions.hex_b7.hex_25.Def_Scott1980_Neighborhood_Theorem88b
import Definitions.hex_3e.hex_ff.Def_Scott1980_Neighborhood_RecursiveCross
import Theorems.hex_dd.hex_d4.Thm_Scott1980_Neighborhood_DAtom_recDecidable

set_option autoImplicit true
namespace Scott1980.Neighborhood
open NeighborhoodSystem Domain.Recursive
variable {α : Type*} {D : NeighborhoodSystem α} (P : ComputablePresentation D)
def unionUX (n m : ℕ) : ℕ := appendCode (canonCode n) (canonCode m)
section AtomCode
variable {E : NeighborhoodSystem α} (Q : ComputablePresentation E)
def wY (w : ℕ) : ℕ := w.unpair.2.unpair.1
def wState (w : ℕ) : ℕ := w.unpair.2.unpair.2
def stateRem (s : ℕ) : ℕ := s.unpair.1
def statePos (s : ℕ) : ℕ := s.unpair.2.unpair.1
def stateNeg (s : ℕ) : ℕ := s.unpair.2.unpair.2.unpair.1
def stateCode (s : ℕ) : ℕ := s.unpair.2.unpair.2.unpair.2
def packState (remK posC negC uCode : ℕ) : ℕ := Nat.pair remK (Nat.pair posC (Nat.pair negC uCode))
def atomBase (k : ℕ) : ℕ := packState k 0 0 UmasterIdx
def atomStep (datomDec : ℕ → ℕ) (w : ℕ) : ℕ :=
  let y := wY w
  let s := wState w
  let bit := stateRem s % 2
  let posC' := Nat.pair y (statePos s) + 1
  let negC' := Nat.pair y (stateNeg s) + 1
  let emptyI := datomDec (Nat.pair posC' (stateNeg s))
  let emptyJ := datomDec (Nat.pair (statePos s) negC')
  packState (stateRem s / 2) (selectFn bit posC' (statePos s)) (selectFn bit (stateNeg s) negC')
    (selectFn bit
      (selectFn emptyI 0 (selectFn emptyJ (stateCode s) (splitULeft (stateCode s))))
      (selectFn emptyJ 0 (selectFn emptyI (stateCode s) (splitURight (stateCode s)))))
end AtomCode
variable {D : NeighborhoodSystem α} (P : ComputablePresentation D)
noncomputable def datomDec : ℕ → ℕ := fun n => isOne ((DAtom_recDecidable (P0 P)).choose n)
noncomputable def atomUCodeState (t : ℕ) : ℕ :=
  t.unpair.2.rec (atomBase t.unpair.1) (fun y IH => atomStep (datomDec P) (Nat.pair t.unpair.1 (Nat.pair y IH)))
noncomputable def atomUPos (n k : ℕ) : ℕ := statePos (atomUCodeState P (Nat.pair k n))
noncomputable def atomUNeg (n k : ℕ) : ℕ := stateNeg (atomUCodeState P (Nat.pair k n))
noncomputable def atomUCode (n k : ℕ) : ℕ := stateCode (atomUCodeState P (Nat.pair k n))
def deltaOf (k : ℕ) : ℕ → Bool := fun i => decide ((k / 2 ^ i) % 2 = 1)
noncomputable def atomUEmpty (n k : ℕ) : ℕ := datomDec P (Nat.pair (atomUPos P n k) (atomUNeg P n k))
noncomputable def yFoldStep (w : ℕ) : ℕ :=
  let n := w.unpair.1
  let i := w.unpair.2.unpair.1
  let acc := w.unpair.2.unpair.2
  let k := i + 2 ^ n
  selectFn (atomUEmpty P (n + 1) k) acc
    (selectFn acc.unpair.1
      (Nat.pair 1 (unionUX acc.unpair.2 (atomUCode P (n + 1) k)))
      (Nat.pair 1 (atomUCode P (n + 1) k)))
noncomputable def yFold (n N : ℕ) : ℕ :=
  N.rec (Nat.pair 0 0) (fun i acc => yFoldStep P (Nat.pair n (Nat.pair i acc)))
noncomputable def YseqCode (n : ℕ) : ℕ := (yFold P n (2 ^ n)).unpair.2
def Yc (m : ℕ) : Set ℚ := UX (YseqCode P m)
end Scott1980.Neighborhood


