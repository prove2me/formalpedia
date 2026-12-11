-- Prove2me | Definitions.hex_44.hex_66.Def_DynApproxIdx_Main_NativeEmitParentPatchOrigin
-- name    : DynApproxIdx_Main_NativeEmitParentPatchOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T12:36:00.063946+00:00
-- url     : https://prove2.me/theorems/4466cceb-675b-5b46-877a-7aba0f8fab1d
-- title:
--   Parent parse patch with dictionary provenance
-- statement:
--   If after every preparation of the patch buffers the old window is ready, the new window is ready after every provenance-preserving old publication, and the dictionary records lie at or above cell 160, then the parent parse patch is emitted as before, and the output dictionary is placed at the published root on the final memory, with all records at or above cell 158 and those below the old cursor being records of the input dictionary placed at the input root.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing on a word RAM; local parse maintenance under edits.

import Definitions.hex_2b.hex_40.Def_DynApproxIdx_Main_NativeEmitParentPatch
import Definitions.hex_0e.hex_5a.Def_DynApproxIdx_Main_NativeExecutePatchPairOrigin

namespace DynApproxIdx.Main.NativeEmitParentPatchOrigin
open DynBrooks RangeTree.RAM FixedScaleController DualPatchFringes NativeEditFringes NativePatchWindowLoad NativeExecutePatchPair
open NativeMeasuredSplice OrderedNameTable NativeRunBoundaries NativeNumericFormation NativeNumericBatch NativeInternedParsePass NumericParsePass
open MeasuredParseEndpoints

open NativeEmitParentPatch
open SignatureProvenance (optional)

/-- The parent patch of one edit layer with dictionary provenance: if, after every preparation of
the buffers, the old window is ready, the new window is ready after every provenance-preserving
old publication, and the dictionary records lie at or above cell 160, then the parent patch is
emitted as before, and the output dictionary is placed at the published root on the final memory
with its records at or above cell 158, those below the old cursor being input records. -/
def Spec := ∀ (σ bits pc B root : ℕ) (op : FragmentPass) (a : Arena) (D j H top U : ℕ) (row : PassRow) (x : Table) (done : Finset ℕ)
    (dec : ℕ→ParseSymbol) (name : ParseSymbol→ℕ) (i bo bn lo ln : ℕ) (before after : List ℕ) (sb sa : Tokens)
    (w : ℕ→ℕ) (side : ℕ→Bool) (t : Table) (L : List ParseSymbol) (P : Program) (ω : ℕ→BitVec bits) (c : Config bits),
  let pre:=(sequence dec (form x)).take i
  let suf:=(sequence dec (form x)).drop (i+before.length)
  let e:=edges op name pre suf
  let old:=window e bo lo before sb
  let fresh:=window e bn ln after sa
  let patch:=LocalParseSplice.lift op (info op pre) (info op suf) sb sa
  a.R=cap σ → DualPatchFringes.Input op a D j H top U row x done dec name i bo bn before after w side (observe c) →
  NativePrepareEditPatchBuffers.origin op x dec i < a.R →
  8*((NativePrepareEditPatchBuffers.program op).degree+1)*Nat.clog 2 (σ+3) ≤ bits →
  WordWidth σ bits e →
  (∀u:Config bits,NativePrepareEditPatchBuffers.Result op U i bo bn x dec name before after w side (observe c) (observe u) →
    Ready σ B top root .old e old w side t L u ∧ NativeExecutePatchPairOrigin.ReadyAfterOld σ B top root e old fresh w side t L u ∧
    (∀ j∈optional ((SignatureArena.observe u).put 50 root) 50 t,160 ≤ j)) →
  At P pc (code pc op) → c.pc=pc →
  ∃ (cost wo wn startOld startNew rootOld rootNew : ℕ) (L' L'' : List ParseSymbol),
    let rowsOld:=old.rows e side
    let t':=(pack t rowsOld).2
    let rowsNew:=fresh.rows e side
    let t'':=pack t' rowsNew
    let d:=run P ω c cost
    cost ≤ ((NativePrepareEditPatchBuffers.program op).emit.size+2)*NativePrepareEditPatchBuffers.budget x+
      NativeExecutePatchWindow.budget .old e.mode (count t+old.size e) (old.size e)+
      NativeExecutePatchWindow.budget .new e.mode (count t'+fresh.size e) (fresh.size e) ∧
    wo ≤ wordCharge (count t+old.size e)*(old.size e) ∧ wn ≤ wordCharge (count t'+fresh.size e)*(fresh.size e) ∧
    d.pc=endAt pc op ∧ L <+: L' ∧ L' <+: L'' ∧ models t' L' ∧ models t''.2 L'' ∧
    SignatureArena.optionPlaced B (cap σ) (top+wo+wn) ((SignatureArena.observe d).put 50 rootNew) 50 t''.2 ∧
    (∀ j∈optional ((SignatureArena.observe d).put 50 rootNew) 50 t''.2,158 ≤ j) ∧
    (∀ j∈optional ((SignatureArena.observe d).put 50 rootNew) 50 t''.2,j<top → j∈optional ((SignatureArena.observe c).put 50 root) 50 t) ∧
    (d.mem savedOrigin).toNat=patch.start ∧ (d.mem NativePatchWindowCommit.topField).toNat=top+wo+wn ∧
    (d.mem NativePatchWindowCommit.rootField).toNat=rootNew ∧
    (d.mem (startField .old)).toNat=startOld ∧ (d.mem (startField .old+1)).toNat=patch.old.length ∧
    (d.mem (startField .new)).toNat=startNew ∧ (d.mem (startField .new+1)).toNat=patch.new.length ∧
    wordsAt (observe d).mem startOld (named w t rowsOld) ∧ wordsAt (observe d).mem startNew (named w t' rowsNew) ∧
    spells L' (pack t rowsOld).1 patch.old ∧ spells L'' t''.1 patch.new ∧
    spans w rowsOld patch.old ∧ spans w rowsNew patch.new ∧
    (∀i,kept U bo bn before.length after.length i → i≠savedOrigin →
      (i < top ∨ top+wo+wn ≤ i) → (i < startOld ∨ lo ≤ i) → (i < startNew ∨ ln ≤ i) →
      i≠NativePatchWindowCommit.topField → i≠NativePatchWindowCommit.rootField → i≠startField .old → i≠startField .old+1 →
      i≠startField .new → i≠startField .new+1 → d.mem i=c.mem i) ∧
    d.input=c.input ∧ d.output=c.output ∧ (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      (run P ω c i).coinPos=c.coinPos ∧ usedCells (run P ω c i) ≤ usedCells c+↑cost
end DynApproxIdx.Main.NativeEmitParentPatchOrigin


