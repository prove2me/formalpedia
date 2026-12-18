-- Prove2me | Definitions.hex_4e.hex_43.Def_DynApproxIdx_Main_NativeStringCalls
-- name    : DynApproxIdx_Main_NativeStringCalls
-- status  : Definition
-- author  : @pcharalampo
-- created : 2026-12-18T08:44:32.092684+00:00
-- url     : https://prove2.me/theorems/4e4343f6-b84f-52aa-b7a8-f7a4f23a70a4
-- title:
--   Resolved native calls for the static errata string oracle
-- statement:
--   Specify the execution of the length, letter and longest-common-extension instructions on resolved immutable strings. One resolved substring uses its length word and a zero sentinel. A persistent parse directory uses clipped offsets, a full common search limit, a bounded number of rows and bounded row depth. Both interfaces track host-program execution, frames, and intermediate occupied cells.
-- source:
--   Derived interface lemma for Charalampopoulos, Ellert and Radoszewski, Dynamic Approximate Text Indexing, Section 7. Lean contracts NativePersistentLCE and StaticErrataOracleIndex.

import Definitions.hex_ad.hex_c7.Def_DynApproxIdx_Main_NativePersistentLCE
import Definitions.hex_33.hex_db.Def_DynApproxIdx_Main_StaticErrataOracleIndex

namespace DynApproxIdx.Main.NativeStringCalls
open DynBrooks NativeLiteralSliceEqual NativeFragmentEndpoint RangeTree.RAM
open NativePersistentLCE (Inputs)
open StaticErrataOracleIndex (Corpus wordAt OracleProgram)
open ErrataDivergence (lcp)

def clip (xs : List ℕ) (i : ℕ) := min i xs.length

def limit (xs ys : List ℕ) (i j : ℕ) :=
  min (xs.length - i) (ys.length - j)

def LowDepth (h : ℕ) (rs : List Round) : Prop :=
  ∀ r ∈ rs, depth r.a.tree ≤ h ∧ depth r.b.tree ≤ h

def charge (D H L : ℕ) :=
  (NativePersistentLCE.program.emit.size+2) * (((384 * (H+1) + 150) * D + 26) * L + 3)

/-- A resolved immutable substring with one zero sentinel. Register 16
points at its first letter, register 17 points at its length word. -/
structure Stored {w : ℕ} (c : Config w) (xs : List ℕ) : Prop where
  low : 128 ≤ (c.mem 16).toNat
  fits : (c.mem 16).toNat + xs.length < 2^w
  len : c.mem (c.mem 17).toNat = BitVec.ofNat w xs.length
  data : ∀ j ≤ xs.length, c.mem ((c.mem 16).toNat+j) = BitVec.ofNat w (xs[j]?.getD 0)

def LengthCode : Program := [.load 22 17]
def LetterCode : Program := [.add 22 16 19, .load 22 22]

/-- Observable result, valid at every prefix and allowing only register 22
to be modified. One extra live cell suffices even for the two-step load. -/
def ReadResult {w : ℕ} (P : Program) (η : ℕ → BitVec w) (c : Config w)
    (t : ℕ) (v : BitVec w) : Prop :=
  (run P η c t).mem 22 = v ∧
  (∀ j < t, ¬IsCompleted P (run P η c j)) ∧
  ∀ j ≤ t, let y := run P η c j
    y.pc = c.pc+j ∧ y.input=c.input ∧ y.output=c.output ∧ y.coinPos=c.coinPos ∧
    (∀ k, k≠22 → y.mem k=c.mem k) ∧ usedCells y ≤ usedCells c+1

def Letters : Prop :=
  ∀ (w : ℕ) (P : Program) (η : ℕ → BitVec w) (c : Config w)
    (Q : OracleProgram) (corpus : Corpus) (x : Config w) (d h : ℕ),
    let xs := wordAt corpus (x.mem h).toNat
    Stored c xs →
    (Q[x.pc]? = some (.length d h) → At P c.pc LengthCode →
      ReadResult P η c 1 ((StaticErrataOracleIndex.step Q corpus x).mem d)) ∧
    ∀ i, Q[x.pc]? = some (.letter d h i) → At P c.pc LetterCode →
      (c.mem 19).toNat = clip xs (x.mem i).toNat →
      ReadResult P η c 2 ((StaticErrataOracleIndex.step Q corpus x).mem d)

/-- The existing persistent LCE routine is called at the largest legal
common length. No restriction on the oracle instruction's two offsets. -/
def Common : Prop :=
  NativePersistentLCE.Physical →
  ∀ (σ w q da db ta tb D H L : ℕ) (name : ParseSymbol → ℕ) (inv : ℕ → ParseSymbol)
    (rs : List Round) (s : NatState) (Q : OracleProgram) (corpus : Corpus) (x : Config w)
    (dst ha ia hb ib : ℕ),
    let a := wordAt corpus (x.mem ha).toNat
    let b := wordAt corpus (x.mem hb).toNat
    let l := (x.mem ia).toNat
    let r := (x.mem ib).toNat
    Q[x.pc]? = some (.lce dst ha ia hb ib) →
    128 ≤ q → q+19 < cap σ → da < cap σ → db < cap σ → rs.length < cap σ →
    limit a b l r < cap σ → rs.length ≤ D → LowDepth H rs → Nat.clog 2 (limit a b l r + 1) ≤ L →
    Directory (cap σ) q ta tb name inv s.mem da db (a.map ParseSymbol.letter) (b.map ParseSymbol.letter) rs →
    Inputs s da db q ta tb rs.length (clip a l) (clip b r) (limit a b l r) →
    (8*(NativePersistentLCE.program.degree+1))*Nat.clog 2 (σ+3) ≤ w →
    ∀ (P : Program) (η : ℕ → BitVec w) (pc : ℕ) (c : Config w), c.pc = pc →
    At P pc (NativePersistentLCE.program.emit.code pc) → Matches s (view c) →
    ∃ i, i ≤ charge D H L ∧ let d := run P η c i
      d.pc=pc+NativePersistentLCE.program.emit.size ∧
      d.mem 22 = (StaticErrataOracleIndex.step Q corpus x).mem dst ∧
      (d.mem 22).toNat = lcp (a.drop l) (b.drop r) ∧
      (∀ n, n ≤ (d.mem 22).toNat ↔ n ≤ limit a b l r ∧
        (a.drop l).take n = (b.drop r).take n) ∧
      d.input=c.input ∧ d.output=c.output ∧
      (∀ j, Outside 64 j → j ∉ NativePersistentLCE.scratch → (j<q+10 ∨ q+19≤j) → d.mem j=c.mem j) ∧
      (∀ j < i, ¬IsCompleted P (run P η c j)) ∧
      ∀ j ≤ i, (run P η c j).coinPos=c.coinPos ∧ usedCells (run P η c j)≤usedCells c+j

end DynApproxIdx.Main.NativeStringCalls


