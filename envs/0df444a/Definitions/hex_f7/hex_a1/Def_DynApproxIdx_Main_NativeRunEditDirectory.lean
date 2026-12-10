-- Prove2me | Definitions.hex_f7.hex_a1.Def_DynApproxIdx_Main_NativeRunEditDirectory
-- name    : DynApproxIdx_Main_NativeRunEditDirectory
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:37:24.381563+00:00
-- url     : https://prove2.me/theorems/f7a1879a-6f97-5513-a4ca-a1b8a3bb2579
-- title:
--   State the iterative RAM semantics of the measured edit directory
-- statement:
--   With the directory schedule and buffer invariants, the bounded RAM loop performs the abstract multilayer edit. Each side grows by at most two tokens per level. Space is bounded at every prefix of the program execution.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_63.hex_e2.Def_DynApproxIdx_Main_NativeEditLayerMeaning

namespace DynApproxIdx.Main.NativeRunEditDirectory
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeLazyParseSide
open NativePermanentSideArguments NativeExecuteEditLayer NativeEditDirectoryStep MeasuredParseEndpoints

structure Context (w : ℕ) where
  σ : ℕ
  pc : ℕ
  D : ℕ
  H : ℕ
  P : Program
  ω : ℕ→BitVec w

abbrev Acceptance (w : ℕ) := LocalParseSplice.Patch → Config w → Prop

def charge (p : Plan) := NativeSelectEditPass.budget+(NativeAdvanceEditPatchHeader.selectBank.emit.size+2)*2+
  p.parentBudget+NativeFinishEditPatch.budget p.current (p.relay 0 0 [] [])+1

def allowance (p : Plan) := let b:=p.relay 0 0 [] [];7*(b.oldIDs.length+b.newIDs.length)

def Effect {w : ℕ} (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (c d : Config w) :=
  ∃ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w)
    (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    let bodyIn:=run K.P K.ω c scan
    let bodyOut:=run K.P K.ω bodyIn execution
    scan ≤ NativeSelectEditPass.budget ∧ bodyIn.coinPos=c.coinPos ∧ (∀i,128 ≤ i → bodyIn.mem i=c.mem i) ∧
    Outcome N (bodyAt K.pc p.op) p W cache K.P K.ω bodyIn execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    d={bodyOut with pc:=K.pc}

def Stable {w : ℕ} (s d : Config w) := (∀i,128 ≤ i → d.mem i=s.mem i) ∧ d.coinPos=s.coinPos ∧ d.input=s.input ∧ d.output=s.output

inductive Schedule {w : ℕ} (K : Context w) (finish : Acceptance w) :
  List LocalParseSplice.Layer → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → ℕ → ℕ → Prop where
  | done {edit x y s r} :
    Guard K.σ K.D K.H K.H r s → (∀d,Stable s d → finish edit d) → Schedule K finish [] edit K.H x y s 0 0
  | more {t layers edit j x y s time slack N base p W cache} :
    p.current.pass=j → p.current.layers=K.H → p.current.table=K.D →
    NativeEditLayerMeaning.Aligned p edit → x=MeasuredSequence.flatten (NativeEditLayerMeaning.asMeasured p p.current.original) →
    t=NativeEditLayerMeaning.asMeasured p p.current.original →
    Ready K.σ N base p W cache K.ω s →
    (∀d,Effect K N p W cache s d →
      Schedule K finish layers p.patch (j+1) (p.op.apply x) (p.op.apply y) d time slack) →
    Schedule K finish ((p.op,t)::layers) edit j x y s (charge p+time) (allowance p+slack)

def Spec := ∀ (w : ℕ) (K : Context w) (finish : Acceptance w) (layers : List LocalParseSplice.Layer)
    (edit : LocalParseSplice.Patch) (j : ℕ) (x y : Tokens) (s : Config w) (time slack : ℕ),
  LocalParseSplice.applies edit x y → Schedule K finish layers edit j x y s time slack →
  At K.P K.pc (NativeEditDirectoryWalk.code K.pc) → s.pc=K.pc →
  let after := (LocalParseSplice.update layers edit).2
  let passes:=layers.map Prod.fst
  ∃ k,k ≤ time+NativeSelectEditPass.budget ∧ let d:=run K.P K.ω s k
    d.pc=NativeEditDirectoryWalk.exitAt K.pc ∧ (d.mem passCell).toNat=K.H ∧ finish after d ∧
    LocalParseSplice.applies after (IndexedFragmentKeys.topLayer x passes) (IndexedFragmentKeys.topLayer y passes) ∧
    after.old.length ≤ edit.old.length+2*layers.length ∧ after.new.length ≤ edit.new.length+2*layers.length ∧
    d.input=s.input ∧ d.output=s.output ∧ (∀i < k,¬IsCompleted K.P (run K.P K.ω s i)) ∧ ∀i ≤ k,
      usedCells (run K.P K.ω s i) ≤ usedCells s+↑k+↑slack
end DynApproxIdx.Main.NativeRunEditDirectory


