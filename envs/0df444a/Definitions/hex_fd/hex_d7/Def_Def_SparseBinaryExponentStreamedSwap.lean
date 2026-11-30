-- Prove2me | Definitions.hex_fd.hex_d7.Def_Def_SparseBinaryExponentStreamedSwap
-- name    : Def_SparseBinaryExponentStreamedSwap
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T14:55:21.952365+00:00
-- url     : https://prove2.me/theorems/fdd722f4-1584-5196-b1a0-90126b9eefe7
-- title:
--   Concrete Bool-array streaming rank-factorization procedure with counted F₂ operations and an open exactness/resource target
-- statement:
--   Def.lean represents explicit finite coefficient tables and sparse exponent labels and implements generatedColumn, streamStep and runStream with Bool field operations. It streams each H column, computes λ and the residual, chooses the first new pivot, updates the inverse by the F₂ block formula, and records the resulting U, V and pivots. The target links these actual arrays to a rank and inverse certificate, exact bivariate polynomial equality, and minimality against arbitrary polynomial swapped factors. Operation counts are accumulated by the code. The additional-space quantity is an upper estimate of logical live field-array payloads, not a verified Lean runtime heap allocation trace; exponent-label bit costs are not included in the field-operation bound. The correctness and complexity assertions are open.
-- source:
--   Research candidate NOTE:265, source commit 41f5f45037163149aa762a7650e99bfc26cf994e.

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Eval.Defs

set_option autoImplicit false

namespace SparseBinaryExponentStreamedSwap

abbrev F2 := ZMod 2

/-- Explicit coefficient tables with nonzero entries only, and distinct
nonnegative exponent labels. The finite index types represent exactly the
listed supports; no dense interval of exponents is part of the input. -/
structure Input (a b c u v : ℕ) where
  expA : Fin u → ℕ
  expB : Fin v → ℕ
  coeffA : Fin u → Fin a → Fin b → F2
  coeffB : Fin v → Fin b → Fin c → F2
  expA_injective : Function.Injective expA
  expB_injective : Function.Injective expB
  coeffA_nonzero : ∀ i, ∃ α β, coeffA i α β ≠ 0
  coeffB_nonzero : ∀ j, ∃ β γ, coeffB j β γ ≠ 0

/-- The sparse coefficient flattening, indexed only by the listed support
labels: H[(α,j),(i,γ)] = (A_i B_j)[α,γ]. -/
def compressedH {a b c u v : ℕ} (X : Input a b c u v)
    (row : Fin a × Fin v) (col : Fin u × Fin c) : F2 :=
  ∑ β : Fin b, X.coeffA col.1 row.1 β * X.coeffB row.2 β col.2

/-- A width-r factorization and pivot certificate. U and V are the factors;
rows and columns are original H labels, and pivotInv certifies invertibility
of the selected square submatrix. -/
structure FactorCertificate {a b c u v r : ℕ}
    (X : Input a b c u v) where
  left : (Fin a × Fin v) → Fin r → F2
  right : Fin r → (Fin u × Fin c) → F2
  rowPivots : Fin r → (Fin a × Fin v)
  colPivots : Fin r → (Fin u × Fin c)
  pivotInv : Fin r → Fin r → F2
  factorizes : ∀ row col,
    compressedH X row col =
      ∑ k : Fin r, left row k * right k col
  pivotLeftInverse : ∀ i j,
    (∑ k : Fin r,
      compressedH X (rowPivots i) (colPivots k) * pivotInv k j) =
        if i = j then 1 else 0
  pivotRightInverse : ∀ i j,
    (∑ k : Fin r,
      pivotInv i k * compressedH X (rowPivots k) (colPivots j)) =
        if i = j then 1 else 0
  /-- This is the minimum-width assertion, not merely existence of a
rank-sized factorization. -/
  minimal : ∀ s : ℕ,
    (∃ L : (Fin a × Fin v) → Fin s → F2,
      ∃ R : Fin s → (Fin u × Fin c) → F2,
        ∀ row col, compressedH X row col =
          ∑ k : Fin s, L row k * R k col) → r ≤ s

/-- Exponents are transported by their labels, not by iterating over gaps.
This records the exact coefficient interpretation of a swapped product. -/
def swappedCoefficient {a b c u v : ℕ} (X : Input a b c u v)
    (row : Fin a × Fin v) (col : Fin u × Fin c) : F2 :=
  compressedH X row col

/-- The executable layer uses Bool as the concrete representation of F₂. -/
def fadd (x y : Bool) : Bool := decide (x ≠ y)
def fmul (x y : Bool) : Bool := x && y
def bitOfF2 (x : F2) : Bool := decide (x = 1)

abbrev BitVec := Array Bool
abbrev BitMat := Array BitVec

/-- Dot product with the exact number of executed F₂ gates: one multiply and
one accumulation addition for every paired coordinate. -/
def dotCount (x y : BitVec) : Bool × ℕ :=
  (List.range (min x.size y.size)).foldl
    (fun acc k =>
      (fadd acc.1 (fmul (x.getD k false) (y.getD k false)), acc.2 + 2))
    (false, 0)

def vecAddCount (x y : BitVec) : BitVec × ℕ :=
  let n := max x.size y.size
  (((List.range n).map fun k =>
    fadd (x.getD k false) (y.getD k false)).toArray, n)

def matVecCount (M : BitMat) (x : BitVec) : BitVec × ℕ :=
  let rows := (List.range M.size).map fun i => dotCount (M.getD i #[]) x
  ((rows.map Prod.fst).toArray, (rows.map Prod.snd).foldl (· + ·) 0)

def rowVecMatCount (x : BitVec) (M : BitMat) : BitVec × ℕ :=
  let cols := (List.range (if M.size = 0 then 0 else (M.getD 0 #[]).size)).map
    fun j =>
      dotCount x ((List.range M.size).map fun i =>
        (M.getD i #[]).getD j false).toArray
  ((cols.map Prod.fst).toArray, (cols.map Prod.snd).foldl (· + ·) 0)

/-- One explicit coefficient product entry, evaluated as a sequence of F₂
multiply/add gates rather than a precomputed oracle value. -/
def generatedEntry {a b c u v : ℕ} (X : Input a b c u v)
    (i : Fin u) (gamma : Fin c) (alpha : Fin a) (j : Fin v) :
    Bool × ℕ :=
  (List.ofFn fun beta : Fin b =>
    (bitOfF2 (X.coeffA i alpha beta), bitOfF2 (X.coeffB j beta gamma))).foldl
      (fun acc pair =>
        (fadd acc.1 (fmul pair.1 pair.2), acc.2 + 2))
      (false, 0)

/-- Generate one column of H in row order (alpha,j), accumulating the actual
field-gate count for all dense coefficient-block dot products. -/
def generatedColumn {a b c u v : ℕ} (X : Input a b c u v)
    (i : Fin u) (gamma : Fin c) : BitVec × ℕ :=
  let entries :=
    (List.ofFn fun alpha : Fin a =>
      List.ofFn fun j : Fin v => generatedEntry X i gamma alpha j).flatten
  ((entries.map Prod.fst).toArray, (entries.map Prod.snd).foldl (· + ·) 0)

structure StreamState where
  /-- Selected original H columns, each stored as a p-vector. -/
  U : Array BitVec
  /-- Selected pivot row labels. -/
  I : Array ℕ
  /-- Selected original column labels. -/
  J : Array ℕ
  /-- Inverse of the selected pivot submatrix. -/
  Tinv : BitMat
  /-- Coordinate vector for each processed H column. -/
  V : Array BitVec
  /-- Count of F₂ gates actually executed by the concrete helper loops. -/
  fieldOps : ℕ
  /-- Peak count of live field elements in the declared array model. -/
  peakFieldCells : ℕ

def emptyStreamState : StreamState :=
  ⟨#[], #[], #[], #[], #[], 0, 0⟩

def arrayCells (M : BitMat) : ℕ :=
  M.foldl (fun count row => count + row.size) 0

def stateCells (s : StreamState) : ℕ :=
  arrayCells s.U + arrayCells s.V + arrayCells s.Tinv

/-- Deterministic transition for one already-generated column. `colLabel`
is its original (i,gamma) position; all arithmetic is performed by the
counted F₂ helpers above. -/
def streamStep (s : StreamState) (m : BitVec) (colLabel : ℕ) :
    StreamState × ℕ :=
  let r := s.U.size
  let mI := (List.range r).map fun k =>
    m.getD (s.I.getD k 0) false
  let (lambda, lambdaOps) := matVecCount s.Tinv mI.toArray
  let basisMatrix : BitMat := ((List.range m.size).map fun row =>
    ((List.range r).map fun k =>
      (s.U.getD k #[]).getD row false).toArray).toArray
  let (uLambda, basisOps) := matVecCount basisMatrix lambda
  let (w, residualOps) := vecAddCount m uLambda
  let opCount := s.fieldOps + lambdaOps + basisOps + residualOps
  match (List.range w.size).find? (fun k => w.getD k false) with
  | none =>
      let coords := lambda
      let next := { s with V := s.V.push coords, fieldOps := opCount }
      let live := stateCells next + m.size + mI.length + lambda.size +
        arrayCells basisMatrix + uLambda.size + w.size
      let next := { next with peakFieldCells := max s.peakFieldCells live }
      (next, live)
  | some pivot =>
      let rho : BitVec := ((List.range r).map fun k =>
        (s.U.getD k #[]).getD pivot false).toArray
      let (beta, betaOps) := rowVecMatCount rho s.Tinv
      let inverseOps := 2 * r * r
      let oldRows : List BitVec := (List.range r).map fun i =>
        ((List.range r).map fun j =>
          fadd ((s.Tinv.getD i #[]).getD j false)
            (fmul (lambda.getD i false) (beta.getD j false))).toArray
      let invRows := (oldRows.zipIdx).map fun entry =>
        entry.1.push (lambda.getD entry.2 false)
      let lastRow := beta.push true
      let newInv := (invRows ++ [lastRow]).toArray
      let oldV := s.V.map fun coords => coords.push false
      let unit : BitVec := ((List.range (r + 1)).map fun k =>
        decide (k = r)).toArray
      let next : StreamState := {
        U := s.U.push m
        I := s.I.push pivot
        J := s.J.push colLabel
        Tinv := newInv
        V := oldV.push unit
        fieldOps := opCount + betaOps + inverseOps
        peakFieldCells := s.peakFieldCells
      }
      let live := stateCells s + stateCells next + m.size + mI.length +
        lambda.size + arrayCells basisMatrix + uLambda.size + w.size +
        rho.size + beta.size + arrayCells oldRows.toArray +
        arrayCells invRows.toArray + arrayCells newInv +
        arrayCells oldV + unit.size
      let next := { next with peakFieldCells := max s.peakFieldCells live }
      (next, live)

/-- Iterate columns in lexicographic order (i,gamma), retaining no copy of H.
The returned state contains U, I, J, T⁻¹, V and the concrete gate tally. -/
def runStream {a b c u v : ℕ} (X : Input a b c u v) : StreamState :=
  let columns := (List.ofFn fun i : Fin u =>
    List.ofFn fun gamma : Fin c => (i, gamma)).flatten
  (columns.zipIdx).foldl
    (fun s entry =>
      let ((i, gamma), label) := entry
      let (m, generationOps) := generatedColumn X i gamma
      let (next, _) := streamStep s m label
      let generationPeak := stateCells s + 3 * m.size + 2 * b + 2
      { next with
        fieldOps := next.fieldOps + generationOps
        peakFieldCells := max next.peakFieldCells generationPeak })
    emptyStreamState

def rowIndex {a v : ℕ} (row : Fin a × Fin v) : ℕ :=
  row.1.val * v + row.2.val

def colIndex {u c : ℕ} (col : Fin u × Fin c) : ℕ :=
  col.1.val * c + col.2.val

def bitToF2 (x : Bool) : F2 := if x then 1 else 0

/-- The original two-layer product and the reordered factor blocks are
formal polynomials in x and y. The actual sparse exponent labels are used;
no intermediate degrees between labels are enumerated. -/
abbrev TwoVarPoly := MvPolynomial (Fin 2) F2

noncomputable def originalProduct {a b c u v : ℕ} (X : Input a b c u v)
    (alpha : Fin a) (gamma : Fin c) : TwoVarPoly :=
  ∑ i : Fin u, ∑ j : Fin v,
    MvPolynomial.C (compressedH X (alpha, j) (i, gamma)) *
      (MvPolynomial.X (0 : Fin 2)) ^ X.expA i *
      (MvPolynomial.X (1 : Fin 2)) ^ X.expB j

noncomputable def swappedProduct {a b c u v r : ℕ} (X : Input a b c u v)
    (cert : FactorCertificate (r := r) X) (alpha : Fin a) (gamma : Fin c) : TwoVarPoly :=
  ∑ k : Fin r,
    (∑ j : Fin v, MvPolynomial.C (cert.left (alpha, j) k) *
      (MvPolynomial.X (1 : Fin 2)) ^ X.expB j) *
    (∑ i : Fin u, MvPolynomial.C (cert.right k (i, gamma)) *
      (MvPolynomial.X (0 : Fin 2)) ^ X.expA i)
/-- Competitors may use arbitrary polynomial exponents, not just the listed
supports of the input. -/
noncomputable def arbitrarySwappedProduct {a c s : ℕ}
    (left : Fin a → Fin s → Polynomial F2)
    (right : Fin s → Fin c → Polynomial F2)
    (alpha : Fin a) (gamma : Fin c) : TwoVarPoly :=
  ∑ k : Fin s,
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (1 : Fin 2)) (left alpha k) *
    Polynomial.eval₂ MvPolynomial.C (MvPolynomial.X (0 : Fin 2)) (right k gamma)


/-- The arrays returned by `runStream` are required to be exactly the
certificate's U,V,pivot labels and inverse, not merely to have matching sizes. -/
def stateRepresentsCertificate {a b c u v r : ℕ}
    (X : Input a b c u v) (s : StreamState)
    (cert : FactorCertificate (r := r) X) : Prop :=
  s.U.size = r ∧ s.I.size = r ∧ s.J.size = r ∧
  s.V.size = u * c ∧ s.Tinv.size = r ∧
  (∀ k : Fin r, (s.U.getD k.val #[]).size = a * v) ∧
  (∀ col : Fin u × Fin c, (s.V.getD (colIndex col) #[]).size = r) ∧
  (∀ k : Fin r, (s.Tinv.getD k.val #[]).size = r) ∧
  (∀ row k, cert.left row k =
    bitToF2 ((s.U.getD k.val #[]).getD (rowIndex row) false)) ∧
  (∀ k col, cert.right k col =
    bitToF2 ((s.V.getD (colIndex col) #[]).getD k.val false)) ∧
  (∀ k, rowIndex (cert.rowPivots k) = s.I.getD k.val 0) ∧
  (∀ k, colIndex (cert.colPivots k) = s.J.getD k.val 0) ∧
  (∀ i j, cert.pivotInv i j =
    bitToF2 ((s.Tinv.getD i.val #[]).getD j.val false))

/-- Open end-to-end claim about the concrete array program. The field-operation
count is accumulated at each executed Bool F₂ gate; the peak is accumulated
from live field arrays in the stated sequential-array model. Exponent bit
processing is measured separately by `exponentBitCost`. -/
def ExecutableStreamedSwapTarget : Prop :=
  ∃ C : ℕ, ∀ a b c u v : ℕ, ∀ X : Input a b c u v,
    let s := runStream X
    ∃ r : ℕ, ∃ cert : FactorCertificate (r := r) X,
      stateRepresentsCertificate X s cert ∧
      (∀ alpha : Fin a, ∀ gamma : Fin c,
        originalProduct X alpha gamma = swappedProduct X cert alpha gamma) ∧
      (∀ s : ℕ, ∀ left : Fin a → Fin s → Polynomial F2,
        ∀ right : Fin s → Fin c → Polynomial F2,
          (∀ alpha : Fin a, ∀ gamma : Fin c,
            originalProduct X alpha gamma = arbitrarySwappedProduct left right alpha gamma) →
          r ≤ s) ∧
      s.fieldOps ≤ C * (u * v * a * b * c + (a * v) * (c * u) * r + 1) ∧
      s.peakFieldCells ≤
        C * ((a * v + c * u) * r + r * r + a * v + 1)


/-- Binary exponent-label bit length, including one bit for zero. -/
def natBitLength (n : ℕ) : ℕ := Nat.log2 n + 1

def exponentBitCost {a b c u v : ℕ} (X : Input a b c u v) : ℕ :=
  (∑ i : Fin u, natBitLength (X.expA i)) +
    ∑ j : Fin v, natBitLength (X.expB j)


end SparseBinaryExponentStreamedSwap


