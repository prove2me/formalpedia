-- Prove2me | Definitions.hex_28.hex_74.Def_P06_BinaryCircuitDAGTruncationModel
-- name    : P06_BinaryCircuitDAGTruncationModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T14:59:05.130878+00:00
-- url     : https://prove2.me/theorems/28747f9d-a328-55fc-99c6-3cf773d5e3ba
-- title:
--   Fixed-block binary DAG for homogeneous circuit truncation
-- statement:
--   A self-contained Lean model of finite topologically ordered arithmetic circuits over F₂, recursive homogeneous layers, a fixed-block binary-node expansion, its rank evaluator, and graph-node counting. The definition imports Mathlib only.
-- source:
--   P06-10:20261217T101745Z:01 (converse truncation-layer construction); this release proves only the fixed-block graph structure, evaluator semantics, strict topology, and per-block graph-node bound, not a complete PIT equivalence.

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.ZMod.Basic

set_option autoImplicit false

namespace PitAuditCircuit

abbrev Coeff := ZMod 2

abbrev Poly := MvPolynomial ℕ Coeff

abbrev Scaled := Polynomial Poly

inductive Gate : Nat → Type where
  | zero {n : Nat} : Gate n
  | one {n : Nat} : Gate n
  | input {n : Nat} (v : ℕ) : Gate n
  | add {n : Nat} (left right : Fin n) : Gate n
  | mul {n : Nat} (left right : Fin n) : Gate n

abbrev Circuit (s : Nat) := (i : Fin s) → Gate i.val

noncomputable def evalAt {s : Nat} (c : Circuit s) : (n : Nat) → n < s → Poly
  | n, hn =>
    match c ⟨n, hn⟩ with
    | .zero => 0
    | .one => 1
    | .input v => MvPolynomial.X v
    | .add left right =>
        evalAt c left.val (Nat.lt_trans left.isLt hn) +
          evalAt c right.val (Nat.lt_trans right.isLt hn)
    | .mul left right =>
        evalAt c left.val (Nat.lt_trans left.isLt hn) *
          evalAt c right.val (Nat.lt_trans right.isLt hn)
termination_by n _ => n

noncomputable def evalScaledAt {s : Nat} (c : Circuit s) : (n : Nat) → n < s → Scaled
  | n, hn =>
    match c ⟨n, hn⟩ with
    | .zero => 0
    | .one => 1
    | .input v => Polynomial.C (MvPolynomial.X v) * Polynomial.X
    | .add left right =>
        evalScaledAt c left.val (Nat.lt_trans left.isLt hn) +
          evalScaledAt c right.val (Nat.lt_trans right.isLt hn)
    | .mul left right =>
        evalScaledAt c left.val (Nat.lt_trans left.isLt hn) *
          evalScaledAt c right.val (Nat.lt_trans right.isLt hn)
termination_by n _ => n

noncomputable def layerAt {s : Nat} (d : Nat) (c : Circuit s) :
    (n : Nat) → n < s → Nat → Poly
  | n, hn, k =>
    match c ⟨n, hn⟩ with
    | .zero => 0
    | .one => if k = 0 then 1 else 0
    | .input v => if k = 1 then MvPolynomial.X v else 0
    | .add left right =>
        layerAt d c left.val (Nat.lt_trans left.isLt hn) k +
          layerAt d c right.val (Nat.lt_trans right.isLt hn) k
    | .mul left right =>
        if k ≤ d then
          ∑ j ∈ Finset.range (k + 1),
            layerAt d c left.val (Nat.lt_trans left.isLt hn) j *
              layerAt d c right.val (Nat.lt_trans right.isLt hn) (k - j)
        else 0
termination_by n _ _ => n

noncomputable def layersThrough {s : Nat} (d : Nat) (c : Circuit s) (out : Fin s) : Poly :=
  ∑ k ∈ Finset.range (d + 1), layerAt d c out.val out.isLt k

noncomputable def scaledCoefficientTruncation {s : Nat} (d : Nat) (c : Circuit s)
    (out : Fin s) : Poly :=
  ∑ k ∈ Finset.range (d + 1), (evalScaledAt c out.val out.isLt).coeff k

noncomputable def homogeneousTruncation (d : Nat) (p : Poly) : Poly :=
  ∑ k ∈ Finset.range (d + 1), MvPolynomial.homogeneousComponent k p

def layerGateBudget (d : Nat) {n : Nat} : Gate n → Nat
  | .zero => 0
  | .one => 0
  | .input _ => 0
  | .add _ _ => 2 * (d + 1) ^ 2
  | .mul _ _ => 2 * (d + 1) ^ 2

def circuitLayerBudget {s : Nat} (d : Nat) (c : Circuit s) : Nat :=
  ∑ i ∈ Finset.univ, layerGateBudget d (c i)

structure LayerAddr (s d : Nat) where
  gate : Fin s
  degree : Fin (d + 1)
  deriving DecidableEq

/-- The gate-kind part of the output DAG.  `convolution` is a macro whose
    expansion is the usual sum of coefficient products; its operands are
    references to shared layer addresses. -/

inductive LayerNode (s d : Nat) where
  | zero
  | one
  | input (v : ℕ)
  | add (left right : LayerAddr s d)
  | convolution (left right : LayerAddr s d)

/-- Every original gate has one node for each retained degree. -/

noncomputable def sharedLayerDAG {s : Nat} (d : Nat) (c : Circuit s) :
    LayerAddr s d → LayerNode s d := fun a =>
  match c a.gate with
  | .zero => .zero
  | .one => if a.degree.val = 0 then .one else .zero
  | .input v => if a.degree.val = 1 then .input v else .zero
  | .add l r =>
      .add ⟨⟨l.val, Nat.lt_trans l.isLt a.gate.isLt⟩, a.degree⟩
        ⟨⟨r.val, Nat.lt_trans r.isLt a.gate.isLt⟩, a.degree⟩
  | .mul l r =>
      .convolution ⟨⟨l.val, Nat.lt_trans l.isLt a.gate.isLt⟩, a.degree⟩
        ⟨⟨r.val, Nat.lt_trans r.isLt a.gate.isLt⟩, a.degree⟩

/-- Fixed-size block layout for a fully expanded binary circuit.  For
    `D=d+1`, each source gate owns `D` degree blocks, each containing `D`
    product slots, `D` prefix-sum slots, and one output slot. -/

def layerWidth (d : Nat) : Nat := 2 * (d + 1) + 1

def gateBlockWidth (d : Nat) : Nat := (d + 1) * layerWidth d

structure BlockAddr (s d : Nat) where
  gate : Fin s
  degree : Fin (d + 1)
  slot : Fin (layerWidth d)
  deriving DecidableEq

def blockRank {s d : Nat} (a : BlockAddr s d) : Nat :=
  a.gate.val * gateBlockWidth d +
    a.degree.val * layerWidth d + a.slot.val

inductive BinaryNode (s d : Nat) where
  | zero
  | one
  | input (v : ℕ)
  | wire (src : BlockAddr s d)
  | add (left right : BlockAddr s d)
  | mul (left right : BlockAddr s d)
/-- Lexicographic topological order on fixed-block addresses. -/

def addrLt {s d : Nat} (a b : BlockAddr s d) : Prop :=
  a.gate.val < b.gate.val ∨
    (a.gate.val = b.gate.val ∧
      (a.degree.val < b.degree.val ∨
        (a.degree.val = b.degree.val ∧ a.slot.val < b.slot.val)))

def nodeRefs {s d : Nat} : BinaryNode s d → List (BlockAddr s d)
  | .zero | .one | .input _ => []
  | .wire a => [a]
  | .add a b | .mul a b => [a, b]

def blockAddr {s d : Nat} (i : Fin s) (k q : Nat)
    (hk : k < d + 1) (hq : q < layerWidth d) : BlockAddr s d :=
  ⟨i, ⟨k, hk⟩, ⟨q, hq⟩⟩

/-- Slots `0..D-1` are products; slots `D..2D-1` are prefix sums;
    slot `2D` is the output address. -/

noncomputable def binaryLayerNode {s : Nat} (d : Nat) (c : Circuit s)
    (a : BlockAddr s d) : BinaryNode s d :=
  let D := d + 1
  let i := a.gate
  let k := a.degree.val
  let q := a.slot.val
  match c i with
  | .zero =>
      if q = 2 * D then .zero else .zero
  | .one =>
      if q = 2 * D then (if k = 0 then .one else .zero) else .zero
  | .input v =>
      if q = 2 * D then (if k = 1 then .input v else .zero) else .zero
  | .add l r =>
      if q = 2 * D then
        .add (blockAddr ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ k (2 * D)
          a.degree.isLt (by simp [layerWidth]; omega))
          (blockAddr ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ k (2 * D)
          a.degree.isLt (by simp [layerWidth]; omega))
      else .zero
  | .mul l r =>
      if hq : q < D then
        if hqk : q ≤ k then
          .mul
            (blockAddr ⟨l.val, Nat.lt_trans l.isLt i.isLt⟩ q (2 * D)
              (by change q < d + 1; omega)
              (by simp [D, layerWidth]))
            (blockAddr ⟨r.val, Nat.lt_trans r.isLt i.isLt⟩ (k - q) (2 * D)
              (by change k - q < d + 1; omega)
              (by simp [D, layerWidth]))
        else .zero
      else if hq2 : q < 2 * D then
        let j := q - D
        if hj : j = 0 then
          .wire (blockAddr i k 0 a.degree.isLt (by simp [layerWidth]))
        else
          .add
            (blockAddr i k (D + j - 1) a.degree.isLt (by dsimp [D, layerWidth]; omega))
            (blockAddr i k j a.degree.isLt (by dsimp [D, layerWidth]; omega))
      else if q = 2 * D then
        .wire (blockAddr i k (D + k) a.degree.isLt (by simp [layerWidth]; omega))
      else .zero


/-- Every source gate owns exactly `(d+1)(2(d+1)+1)` slots. -/

noncomputable def evalLayerAddr {s : Nat} (d : Nat) (c : Circuit s)
    (a : LayerAddr s d) : Poly :=
  layerAt d c a.gate.val a.gate.isLt a.degree.val

def sharedLayerDAGSize (s d : Nat) : Nat := s * (d + 1)

def expandedGateBudget (d : Nat) (g : Gate 1) : Nat :=
  match g with
  | .zero | .one | .input _ => 0
  | .add _ _ => 2 * (d + 1) ^ 2
  | .mul _ _ => 2 * (d + 1) ^ 2

def isArithmeticNode {s d : Nat} : BinaryNode s d → Bool
  | .add _ _ | .mul _ _ => true
  | _ => false

noncomputable def blockArithmeticGateCount {s : Nat} (d : Nat) (c : Circuit s) (i : Fin s) : Nat :=
  (Finset.univ.filter fun a : Fin (d + 1) × Fin (layerWidth d) =>
    isArithmeticNode (binaryLayerNode d c ⟨i, a.1, a.2⟩) = true).card

noncomputable def evalBinaryAddress
    {s : Nat} (d : Nat) (c : Circuit s) : Nat → BlockAddr s d → Poly
  | 0, _ => 0
  | fuel + 1, a =>
      if h : blockRank a < fuel + 1 then
        match binaryLayerNode d c a with
        | .zero => 0
        | .one => 1
        | .input v => MvPolynomial.X v
        | .wire src => evalBinaryAddress d c fuel src
        | .add left right =>
            evalBinaryAddress d c fuel left + evalBinaryAddress d c fuel right
        | .mul left right =>
            evalBinaryAddress d c fuel left * evalBinaryAddress d c fuel right
      else 0
termination_by fuel a => fuel

def outputAddress {s d : Nat} (i : Fin s) (k : Fin (d + 1)) : BlockAddr s d :=
  ⟨i, k, ⟨2 * (d + 1), by simp [layerWidth]⟩⟩

def productSlotAddress {s d : Nat} (i : Fin s) (k : Fin (d + 1))
    (q : Nat) (hq : q < d + 1) : BlockAddr s d :=
  blockAddr i k.val q k.isLt (by simp [layerWidth]; omega)

noncomputable def outputProductTerm {s d : Nat} (c : Circuit s)
    (l r : Fin s) (k : Fin (d + 1)) (q : Nat) : Poly :=
  if hq : q < d + 1 then
    if hqk : q ≤ k.val then
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d) l ⟨q, hq⟩) + 1)
        (outputAddress (s := s) (d := d) l ⟨q, hq⟩) *
      evalBinaryAddress d c
        (blockRank (outputAddress (s := s) (d := d) r
          ⟨k.val - q, by omega⟩) + 1)
        (outputAddress (s := s) (d := d) r ⟨k.val - q, by omega⟩)
    else 0
  else 0

def prefixSlotAddress {s d : Nat} (i : Fin s) (k : Fin (d + 1))
    (j : Nat) (hj : j ≤ d) : BlockAddr s d :=
  blockAddr i k.val (d + 1 + j) k.isLt (by simp [layerWidth]; omega)

end PitAuditCircuit


