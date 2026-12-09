-- Prove2me | Definitions.hex_c4.hex_03.Def_DynApproxIdx_Main_FrozenSnapshotRAM
-- name    : DynApproxIdx_Main_FrozenSnapshotRAM
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T16:47:33.671353+00:00
-- url     : https://prove2.me/theorems/c4036a89-9c8b-5b0f-b527-d61cbb4799e4
-- title:
--   Complete native frozen snapshot worker
-- statement:
--   A fixed linked finite word-RAM program reduces the grouped phase edit log and composes it with the old text as literal scan records. The result remains random-access; old storage and both scratch arenas are cleared. Its contract includes an explicit first-service deadline and a linear every-prefix bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Native frozen snapshot update for the first half of a new phase.

import Definitions.hex_24.hex_01.Def_DynApproxIdx_Main_SnapshotTreeRAM
import Definitions.hex_a3.hex_46.Def_DynApproxIdx_Main_PhaseReplay

namespace DynApproxIdx.Main
open DynBrooks

/-- A frozen text is a counted array of literal scan records. The native
program reduces all edit groups in two arenas, then composes the old text
with the compressed result and reclaims both arrays. Register 25 holds
the old snapshot header and register 26 the new snapshot header. -/
def frozenSnapshotRAM (e done : ℕ) : Program :=
  scanTreeLevels e (e+140) ++
  [.one 1,.sub 0 1 1,.add 16 25 0,.add 17 22 0,.add 18 26 0] ++
  scanTreePair (e+145) done

/-- One complete native snapshot worker, sized by a preceding phase and
time-sliced across the first half of the new phase. Dummy leaves are identity
scans. They are internal records and do not enter either index's history. -/
def FrozenSnapshotSpec : Prop :=
  ∀ (old now : ℕ) (T : List ℕ) (edits : List Op), 2 ≤ now →
    old ≤ now+phaseLength old → T.length ≤ old → edits.length ≤ phaseLength old →
    let h:=Nat.clog 2 edits.length; let m:=2^h; let arena:=7*m;
    let full:=edits++List.replicate (m-edits.length) (.qry .oneH []);
    let plans:=TextScan.editPlans T.length full;
    ∀ (P : Program) (e done : ℕ), (∀ i < (frozenSnapshotRAM e done).length, P[e+i]?=(frozenSnapshotRAM e done)[i]?) →
    ∀ (w : ℕ) (η : ℕ→BitVec w) (c : Config w) (a b previous result size : ℕ),
      c.pc=e → c.mem 20=BitVec.ofNat w 7 → c.mem 21=BitVec.ofNat w arena →
      c.mem 22=BitVec.ofNat w a → c.mem 23=BitVec.ofNat w b →
      c.mem 25=BitVec.ofNat w previous → c.mem 26=BitVec.ofNat w result →
      27 ≤ a → 27 ≤ b → 27 ≤ previous → 27 ≤ result →
      arena ≤ size → 1+2*T.length ≤ size →
      a+size+4 < 2^(w-1) → b+size+4 < 2^(w-1) →
      previous+size+4 < 2^(w-1) → result+2*size+4 < 2^(w-1) →
      scanApart a size b size → scanApart previous size a size → scanApart previous size b size →
      scanApart a size result (2*size) → scanApart b size result (2*size) → scanApart previous size result (2*size) →
      ScanLayer c a 7 plans → ZeroRange c (a+arena) (size-arena) → ZeroRange c b size →
      ScanSlot c previous size (T.map TextScan.emit) → ZeroRange c result (2*size) →
      ∃ t, t ≤ ((phaseLength now+1)/2)*(100000*(1+Nat.clog 2 now)) ∧ let d:=run P η c t;
        d.pc=done ∧ ScanSlot d result (2*size) ((edits.foldl (fun x o=>o.apply x) T).map TextScan.emit) ∧
        ZeroRange d previous size ∧ ZeroRange d a size ∧ ZeroRange d b size ∧
        (∀ i≥27, ¬inSpan previous size i → ¬inSpan a size i → ¬inSpan b size i → ¬inSpan result (2*size) i → d.mem i=c.mem i) ∧
        ∀ j ≤ t, let z:=run P η c j;
          z.input=c.input ∧ z.output=c.output ∧ z.coinPos=c.coinPos ∧
          usedCells z≤usedCells c+(110+35*m+2*T.length : ℕ)

end DynApproxIdx.Main


