-- Prove2me | Definitions.hex_6f.hex_fd.Def_PPSLattice_FigDynamicCircuit
-- name    : PPSLattice_FigDynamicCircuit
-- status  : Definition
-- author  : @studer
-- created : 2026-12-08T21:42:16.50819+00:00
-- url     : https://prove2.me/theorems/6ffd165b-e4f2-517e-af3e-f21e2c9f99da
-- title:
--   NAND circuit for the dynamic suffix of Figure 1
-- statement:
--   Decode the hardwired parameters and form each coordinate of the dynamic block as a modular affine form in the input bits. Form a fixed-width bit-vector expression for each smudged affine value, bit-blast it with Lean’s verified Boolean compiler, and translate it to NAND by allocating both polarities per AIG node. Join the coordinate circuits and append the hardwired suffix bits.
-- source:
--   Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices, https://eprint.iacr.org/2026/2791, Figure 1 and Remark 4.9, p. 22, and Claim 4.11, p. 23. This is an explicit implementation of the dynamic suffix in the Prove2Me formalization.

import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_9e.hex_66.Def_PPSLattice_AppendCircuitTotal
import Std.Tactic.BVDecide.Bitblast.BVExpr.Circuit.Lemmas.Expr
import Std.Sat.AIG.Lemmas

open QAlgorithms.Complexity Std.Sat Std.Tactic.BVDecide
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace PPSLattice

/-- The portion of the affine constant that does not depend on the circuit input. -/
def figDAffineOffset (q n lam : ℕ)
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (et tg : Fin lam → ZMod q) (j : Fin lam) : ZMod q :=
  -(∑ t, s t * P t j) + et j + tg j

/-- The field coefficient of bit `k` of entry `(t,u)` in the `j`th output. -/
def figDAffineWeight (q n m lam : ℕ)
    (s : Fin n → ZMod q) (P : Matrix (Fin n) (Fin lam) (ZMod q))
    (t : Fin n) (u : Fin m) (k : ℕ) (j : Fin lam) : ZMod q :=
  (2 : ZMod q) ^ k * (s t * gadgetInv q n m P u j)

/-- Assign the input bit string to the single little-endian bit-vector variable. -/
def affineInput (bits : List Bool) : BVExpr.Assignment :=
  .leaf ⟨BitVec.ofBoolListLE bits⟩

/-- Select one coefficient with the input bit at index `i`. -/
def affineExprTerm (inputWidth width i coefficient : ℕ) : BVExpr (width + 1) :=
  let bit : BVExpr 1 := .extract i 1 (.var 0 : BVExpr inputWidth)
  let extend : BVExpr (width + 1) := .append (.const (0 : BitVec width)) bit rfl
  .bin extend .mul (.const (.ofNat _ coefficient))

/-- Accumulate a weighted sum modulo `q`, using one carry bit above the residue width. -/
def affineExpr (inputWidth width q offset : ℕ) (terms : List (ℕ × ℕ)) : BVExpr (width + 1) :=
  terms.foldr (fun (i, coefficient) acc =>
    .bin (.bin acc .add (affineExprTerm inputWidth width i (coefficient % q))) .umod
      (.const (.ofNat _ q))) (.const (.ofNat _ (offset % q)))

def aigNandWireIndex (inputWidth node : ℕ) (negated : Bool) : ℕ :=
  inputWidth + 2 * node + (if negated then 0 else 1)

def aigNandNodeInputs {α : Type} (inputWidth missing : ℕ) (atomIndex : α → ℕ) :
    AIG.Decl α → ℕ × ℕ
  | .false => (missing, missing)
  | .atom a =>
    let i := atomIndex a
    let wire := if i < inputWidth then i else missing
    (wire, wire)
  | .gate left right =>
    (aigNandWireIndex inputWidth left.gate left.invert, aigNandWireIndex inputWidth right.gate right.invert)

def aigNandGates {α : Type} (decls : Array (AIG.Decl α))
    (inputWidth : ℕ) (atomIndex : α → ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | k + 1 =>
    let pair := aigNandNodeInputs inputWidth (inputWidth + 2 * decls.size) atomIndex
      (decls[k]?.getD .false)
    let neg := aigNandWireIndex inputWidth k true
    aigNandGates decls inputWidth atomIndex k ++ [pair, (neg, neg)]

/-- Translate an AIG into a NAND circuit, using two gates for the two polarities of each node. -/
def aigToNand {α : Type} [DecidableEq α] [Hashable α] (aig : AIG α)
    (atomIndex : α → ℕ) (inputWidth : ℕ) (outputs : List (AIG.Ref aig)) :
    RestrictedDec.Circuit where
  gates := aigNandGates aig.decls inputWidth atomIndex aig.decls.size
  outs := outputs.map fun ref => aigNandWireIndex inputWidth ref.gate ref.invert

/-- Realize a bit-vector expression as a NAND circuit. All variables read the same input word. -/
def bitExprCircuit (inputWidth : ℕ) {width : ℕ} (expr : BVExpr width) :
    RestrictedDec.Circuit :=
  let blasted := (BVExpr.bitblast AIG.empty ⟨expr, BVExpr.Cache.empty⟩).result.val
  let outputs := List.ofFn fun i : Fin width => blasted.vec.get i.val i.isLt
  aigToNand blasted.aig (fun atom => atom.idx.val) inputWidth outputs

/-- A row-major list of input indices and field-coefficient representatives. -/
def figDAffineTerms (q n m lam : ℕ) (s : Fin n → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (j : Fin lam) : List (ℕ × ℕ) :=
  (List.ofFn fun t : Fin n =>
    (List.ofFn fun u : Fin m => List.ofFn fun k : Fin (Nat.clog 2 q) =>
      ((finProdFinEquiv (t, u)).val * Nat.clog 2 q + k.val,
        (figDAffineWeight q n m lam s P t u k.val j).val)).flatten).flatten

/-- The expression producing one smudged field element of Figure 1's dynamic suffix. -/
def figDExpr (q n m lam : ℕ) (s : Fin n → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (j : Fin lam) (coin : ℕ) : BVExpr (Nat.clog 2 q + lam) :=
  let width := Nat.clog 2 q + lam
  let total := affineExpr (n * m * Nat.clog 2 q) width q
    (figDAffineOffset q n lam s P et tg j).val (figDAffineTerms q n m lam s P j)
  let smudged := BVExpr.bin total .add (.const (BitVec.ofNat (width + 1) (q * coin)))
  .extract 0 width smudged

/-- The NAND circuit for all smudged field elements and the hardwired suffix of Figure 1. -/
def figDynamicCircuit (q n m N lam : ℕ) (s : Fin n → ZMod q)
    (P : Matrix (Fin n) (Fin lam) (ZMod q)) (et tg : Fin lam → ZMod q)
    (mu : Str) (r : List ℕ) : RestrictedDec.Circuit :=
  let ell := n * m * Nat.clog 2 q
  let base := Nat.clog 2 N * m + n * lam
  let parts := List.ofFn fun j : Fin lam =>
    bitExprCircuit ell (figDExpr q n m lam s P et tg j (r.getD (base + j.val) 0))
  let suffix := List.ofFn fun j : Fin lam => xor (round2 (tg j)) (mu.getD j.val false)
  parts.foldr (appendCircuitTotal ell) (constCircuit ell suffix)

def figDynamicCircuitFromFields (lam N n q : ℕ) (s P et tg mu : Str) (r : List ℕ) :
    RestrictedDec.Circuit :=
  let width := Nat.clog 2 q
  figDynamicCircuit q n (n * width) N lam (decVec q width n s) (decMat q n lam P)
    (decVec q width lam et) (decVec q width lam tg) mu r

/-- Parse the exact Figure 1 hardwired encoding and generate the dynamic circuit. -/
def figDynamicCircuitFromCode (w : Str) : RestrictedDec.Circuit :=
  let fields := BeyondDS.untup w
  figDynamicCircuitFromFields (BeyondDS.decNat (fields.getD 0 [])) (decBin (fields.getD 1 []))
    (BeyondDS.decNat (fields.getD 2 [])) (decBin (fields.getD 3 []))
    (fields.getD 5 []) (fields.getD 7 []) (fields.getD 8 []) (fields.getD 9 [])
    (fields.getD 11 []) ((BeyondDS.untup (fields.getD 12 [])).map decBin)

end PPSLattice


