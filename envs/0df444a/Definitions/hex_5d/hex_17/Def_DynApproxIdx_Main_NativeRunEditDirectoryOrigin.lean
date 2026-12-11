-- Prove2me | Definitions.hex_5d.hex_17.Def_DynApproxIdx_Main_NativeRunEditDirectoryOrigin
-- name    : DynApproxIdx_Main_NativeRunEditDirectoryOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T12:48:13.977048+00:00
-- url     : https://prove2.me/theorems/5d171a4b-7b92-538a-8f31-1b02c81f9bbc
-- title:
--   Run the native edit directory with dictionary provenance
-- statement:
--   Each successor of the real native directory loop receives the exact dictionary footprint and the frame of the repaired row.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing.

import Definitions.hex_f7.hex_a1.Def_DynApproxIdx_Main_NativeRunEditDirectory
import Definitions.hex_e1.hex_e4.Def_DynApproxIdx_Main_NativeEditDirectoryStepOrigin

namespace DynApproxIdx.Main.NativeRunEditDirectoryOrigin
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeLazyParseSide
open NativePermanentSideArguments NativeExecuteEditLayer NativeEditDirectoryStep MeasuredParseEndpoints

open NativeRunEditDirectory (Context Acceptance charge allowance Stable)

def Effect {w : ℕ} (K : Context w) (N : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (c d : Config w) :=
  ∃ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w)
    (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    let bodyIn:=run K.P K.ω c scan
    let bodyOut:=run K.P K.ω bodyIn execution
    scan ≤ NativeSelectEditPass.budget ∧ bodyIn.coinPos=c.coinPos ∧ (∀i,128 ≤ i → bodyIn.mem i=c.mem i) ∧
    Outcome N (bodyAt K.pc p.op) p W cache K.P K.ω bodyIn execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    NativeExecuteEditLayerFramed.Frame p W cache K.ω bodyIn u v so sn L' L'' beforeCommit ∧
    NativeExecuteEditLayerOrigin.PublishedDictionary K.σ p wo wn root u v ∧
    d={bodyOut with pc:=K.pc}

inductive Schedule {w : ℕ} (K : Context w) (finish : Acceptance w) :
  List LocalParseSplice.Layer → LocalParseSplice.Patch → ℕ → Tokens → Tokens → Config w → ℕ → ℕ → Prop where
  | done {edit x y s r} :
    Guard K.σ K.D K.H K.H r s → (∀d,Stable s d → finish edit d) → Schedule K finish [] edit K.H x y s 0 0
  | more {t layers edit j x y s time slack N base p W cache} :
    p.current.pass=j → p.current.layers=K.H → p.current.table=K.D →
    NativeEditLayerMeaning.Aligned p edit → x=MeasuredSequence.flatten (NativeEditLayerMeaning.asMeasured p p.current.original) →
    t=NativeEditLayerMeaning.asMeasured p p.current.original →
    NativeEditDirectoryStepOrigin.Ready K.σ N base p W cache K.ω s →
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
end DynApproxIdx.Main.NativeRunEditDirectoryOrigin


