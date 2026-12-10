-- Prove2me | Definitions.hex_86.hex_c3.Def_DynApproxIdx_Main_NativePreparePartitionPlane
-- name    : DynApproxIdx_Main_NativePreparePartitionPlane
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T17:38:42.365592+00:00
-- url     : https://prove2.me/theorems/86c3122a-9ec3-5973-8555-8c21d697d573
-- title:
--   End-to-end preparation of a compact substring partition plane
-- statement:
--   A single word-RAM segment prepares the identifiers of both input fringes and their clipped endpoints and materializes their random-side choices. Its work is linear in compact packets. It returns the exact persistent and temporary cache states, ordered journal, and coin cursor.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Preparation of partition choices before shared substring recompression.

import Definitions.hex_f6.hex_b0.Def_DynApproxIdx_Main_NativeSideRequestInput

namespace DynApproxIdx.Main.NativePreparePartitionPlane
open DynBrooks RangeTree.RAM TemporarySideJournal NativeLazyParseSide NativeAllQuerySides
open NativeSubstringPassInput NativeNumericFormation
open RangeTree.RAM.Expr (reg)

def cursors := Cmd.seq (.set 57 (reg 61)) (.set 58 (reg 35))
def cursorAt (pc : ℕ) := pc+NativeSideRequestInput.program.emit.size
def scanAt (pc : ℕ) := cursorAt pc+cursors.emit.size
def code (pc : ℕ) : Program :=
  NativeSideRequestInput.program.emit.code pc ++ (cursors.emit.code (cursorAt pc) ++ NativeReadSideBatch.code (scanAt pc))

def regs := ({30,33,35,57,58} : Finset ℕ) ∪ NativeAllQuerySides.changed

def Spec := ∀ (σ w N base top pc : ℕ) (g : Plan) (width : ℕ→ℕ) (p : Planes) (perm temp : Cache)
    (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  0<w → 8*(NativeSideRequestInput.program.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  8*(cursors.degree+1)*Nat.clog 2 (σ+3) ≤ w → 8*(route.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  8*(NativeMaterializedQuerySide.save.degree+1)*Nat.clog 2 (σ+3) ≤ w →
  8*(NativeReadSideBatch.advance.degree+1)*Nat.clog 2 (σ+3) ≤ w → base≤2^w →
  Layout (cap σ) N base p → g.good (cap σ) width → (∀b∈g.items,b.1<N) →
  base≤top → top+2*g.items.length < cap σ → g.sideBase+N≤g.dst →
  g.dst+3*g.items.length ≤ p.persistentSide → 2*(g.dst+3*g.items.length)<2^w →
  (observe c).mem 61=g.dst → (observe c).mem 40=p.persistentSide → (observe c).mem 41=p.persistentFlag →
  (observe c).mem 42=p.querySide → (observe c).mem 43=p.queryFlag → (observe c).mem 59=g.sideBase → (observe c).mem 60=top →
  NativeSideRequestInput.Input g width (observe c) → At P pc (code pc) → c.pc=pc →
  cached c.mem p.persistentSide p.persistentFlag N perm → cached c.mem p.querySide p.queryFlag N temp →
  let ids:=g.items.map Prod.fst
  let v:=visit p perm ω ids temp c.coinPos
  ∃ k,k≤(NativeSideRequestInput.program.emit.size+2)*(6*g.items.length+4)+2*(cursors.emit.size+2)+NativeReadSideBatch.charge*g.items.length+3 ∧ let d:=run P ω c k
    d.pc=NativeReadSideBatch.endAt (scanAt pc) ∧ d.coinPos=v.coins ∧
    cached d.mem p.persistentSide p.persistentFlag N perm ∧ cached d.mem p.querySide p.queryFlag N v.cache ∧
    (d.mem 60).toNat=top+v.log.length ∧ logAt top v.log (observe d).mem ∧
    (∀b∈g.items,∃side,(perm b.1).or (v.cache b.1)=some side ∧ d.mem (g.sideBase+b.1)=word side) ∧
    d.input=c.input ∧ d.output=c.output ∧
    (∀i,128 ≤ i → (i < g.dst ∨ g.dst+3*g.items.length ≤ i) → (∀a∈ids,i≠g.sideBase+a) →
      (i < top ∨ top+v.log.length ≤ i) → i∉v.log → d.mem i=c.mem i) ∧
    (∀i,i<64 → i∉regs → d.mem i=c.mem i) ∧
    (∀j<k,¬IsCompleted P (run P ω c j)) ∧ ∀j≤k,usedCells (run P ω c j)≤usedCells c+↑k+↑(7*g.items.length)
end DynApproxIdx.Main.NativePreparePartitionPlane


