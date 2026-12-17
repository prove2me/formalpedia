-- Prove2me | Definitions.hex_ab.hex_52.Def_FbddLow_InstrumentedScan
-- name    : FbddLow_InstrumentedScan
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-17T01:50:31.949115+00:00
-- url     : https://prove2.me/theorems/ab520077-d10b-57cd-b527-6e3df364b7aa
-- title:
--   Array DAG model and explicit memo/residue traces
-- statement:
--   Defines an array-backed SparseBDD DAG representation with s operation and live-set entries and a validity condition requiring empty output live sets or, for test nodes, earlier children and the appropriate live-set inclusion after deleting the tested variable. It converts this representation to SparseBDD.Dag and supplies explicit traces for memo-table reads, modular powers/residue shifts, and a memoized next-layer cell. These counters charge only their named modeled operations and are not a standard bit-machine complexity bound.
-- source:
--   Original P10 low-degree sparse-FBDD formalization, building on https://prove2.me/theorems/20163dc8-d2cd-579a-b18b-60bef95cdf78 and https://prove2.me/theorems/88f574f3-76c7-5e41-b67c-09c52c6a92a6 .

import Definitions.hex_ff.hex_6a.Def_FbddLow_BitCost

@[expose] public section

namespace FbddLow
/-- Explicit input encoding for a finite SparseBDD. Operations and live sets
are stored in arrays of exactly s entries; its converted `Dag.op` is a single
array `getD` primitive. The unary size below counts unary encodings of each
finite index and of the live-set bit vectors. -/
structure ArrayEncodedDag (n s : ℕ) where
  root : Fin s
  opData : Array (SparseBDD.Op n s)
  liveData : Array (Finset (Fin n))
  opSize : opData.size = s
  liveSize : liveData.size = s
  valid : ∀ j : Fin s,
    match opData.getD j.val (.out false) with
    | .out _ => liveData.getD j.val ∅ = ∅
    | .test i l r =>
        l < j ∧ r < j ∧ i ∈ liveData.getD j.val ∅ ∧
          liveData.getD l.val ∅ ⊆ (liveData.getD j.val ∅).erase i ∧
          liveData.getD r.val ∅ ⊆ (liveData.getD j.val ∅).erase i

def ArrayEncodedDag.toDag {n s : ℕ} (E : ArrayEncodedDag n s) :
    SparseBDD.Dag n s :=
  { root := E.root
    op := fun j => E.opData.getD j.val (.out false)
    live := fun j => E.liveData.getD j.val ∅
    ok := E.valid }











/-- One `memoGetNat` query performs three nested array `getD` primitives. -/
def memoGetNatTrace {s d p : ℕ} (T : MemoLayer) (j : Fin s)
    (k : Fin (d + 1)) (r : Fin p) : SparseBDD.F × ℕ :=
  (memoGetNat T j k r, 3)









/-- Cost-carrying recursion for canonical `2^i mod p`: one base reduction
and exactly one recursively shared doubling/add-residue per successor. -/
def powTwoResidueTrace (p : ℕ) : ℕ → ℕ × ℕ
  | 0 => (reduceOnce p 1, 1)
  | i + 1 =>
      let (half, calls) := powTwoResidueTrace p i
      (addResidue p half half, calls + 1)

theorem powTwoResidueTrace_fst (p i : ℕ) :
    (powTwoResidueTrace p i).1 = powTwoResidue p i := by
  induction i with
  | zero => rfl
  | succ i ih =>
      simp [powTwoResidueTrace, powTwoResidue, ih]














/-- A shift executes the shared-doubling trace and one canonical modular
subtraction. Its returned residue is exactly the Nat-table shift. -/
def memoShiftNatTrace (p i : ℕ) (r : Fin p) : Fin p × ℕ :=
  let trace := powTwoResidueTrace p i
  let shifted : Fin p := ⟨subResidue p r.val trace.1, by
    have hp : 0 < p := Fin.pos r
    have hpw : trace.1 < p := by
      simpa [trace, powTwoResidueTrace_fst] using powTwoResidue_lt hp
    exact subResidue_lt hp r.isLt hpw⟩
  (shifted, trace.2 + 1)








/-- Instrument one cell of `memoNextLayerNat`. Charges one graph-op lookup,
one zero-set membership test on test nodes, each three-level memo `getD`,
each F₂ addition, and the actual shared residue-shift trace. -/
def memoNextLayerNatCellTrace {n s d p : ℕ} [NeZero p]
    (D : SparseBDD.Dag n s) (Z : Finset (Fin n)) (prev : MemoLayer)
    (j : Fin s) (k : Fin (d + 1)) (r : Fin p) :
    SparseBDD.F × ℕ :=
  match D.op j with
  | .out b =>
      (if b ∧ k.val = 0 ∧ r.val = 0 then 1 else 0, 4)
  | .test i l u =>
      let base := memoGetNatTrace prev l k r
      if i ∈ Z then
        (base.1, base.2 + 2)
      else if hk : k.val = 0 then
        (base.1 + 0, base.2 + 3)
      else
        let k' : Fin (d + 1) := ⟨k.val - 1, by omega⟩
        let shifted := memoShiftNatTrace p i.val r
        let left := memoGetNatTrace prev l k' shifted.1
        let right := memoGetNatTrace prev u k' shifted.1
        (base.1 + (left.1 + right.1),
          base.2 + shifted.2 + left.2 + right.2 + 4)





















theorem arrayExtGetD {α : Type} {a b : Array α} (hsize : a.size = b.size)
    (fallback : α)
    (hget : ∀ i, i < a.size → a.getD i fallback = b.getD i fallback) :
    a = b := by
  apply Array.ext hsize
  intro i hiA hiB
  calc
    a[i]'hiA = a.getD i fallback :=
      Array.getElem_eq_getD fallback
    _ = b.getD i fallback := hget i hiA
    _ = b[i]'hiB := (Array.getElem_eq_getD fallback).symm










































































































































































































































end FbddLow


