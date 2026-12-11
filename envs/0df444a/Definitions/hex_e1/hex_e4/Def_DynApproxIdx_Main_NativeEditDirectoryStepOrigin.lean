-- Prove2me | Definitions.hex_e1.hex_e4.Def_DynApproxIdx_Main_NativeEditDirectoryStepOrigin
-- name    : DynApproxIdx_Main_NativeEditDirectoryStepOrigin
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-11T12:46:07.791862+00:00
-- url     : https://prove2.me/theorems/e1e478d2-40bf-5855-82ba-f0af852083ca
-- title:
--   Carry dictionary provenance through an edit-directory step
-- statement:
--   The actual selector, edit layer and back jump expose the placed dictionary and the precise memory frames of the edit.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Fixed-scale approximate indexing.

import Definitions.hex_75.hex_04.Def_DynApproxIdx_Main_NativeEditDirectoryStep
import Definitions.hex_d1.hex_60.Def_DynApproxIdx_Main_NativeExecuteEditLayerOrigin

namespace DynApproxIdx.Main.NativeEditDirectoryStepOrigin
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeExecuteEditLayer
open NativePermanentSideArguments NativeLazyParseSide

open NativeEditDirectoryStep (Guard bodyAt halfMode)
open NativeExecuteEditLayerOrigin (ParentReadyAt PublishedDictionary)

def Ready {w : ℕ} (σ N base : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (ω : ℕ→BitVec w) (s : Config w) :=
  let a:=p.current
  Guard σ a.table a.pass a.layers a.row s ∧ a.pass<a.layers ∧ a.row.half=halfMode p.op ∧
  ∀d:Config w,(∀i,128 ≤ i → d.mem i=s.mem i) → d.coinPos=s.coinPos →
    BankReady σ p d ∧ (∀u:Config w,BankFrame p d u → ParentReadyAt σ p u) ∧
    (∀ (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (u v : Config w),
      let b:=p.relay so sn L' L''
      BankFrame p d u → Emitted p b wo wn root u v → PublishedDictionary σ p wo wn root u v → FinishReady σ N base (p.update wo wn) b W cache ω v)

def Spec := ∀ (σ w N base pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Ready σ N base p W cache ω c → At P pc (NativeEditDirectoryWalk.code pc) → c.pc=pc →
  ∃ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    let bodyIn:=run P ω c scan
    let bodyOut:=run P ω bodyIn execution
    let cost:=scan+execution+1
    let d:=run P ω c cost
    scan ≤ NativeSelectEditPass.budget ∧ bodyIn.coinPos=c.coinPos ∧ (∀i,128 ≤ i → bodyIn.mem i=c.mem i) ∧
    Outcome N (bodyAt pc p.op) p W cache P ω bodyIn execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    NativeExecuteEditLayerFramed.Frame p W cache ω bodyIn u v so sn L' L'' beforeCommit ∧
    PublishedDictionary σ p wo wn root u v ∧
    d={bodyOut with pc:=pc} ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      usedCells (run P ω c i) ≤ usedCells c+↑cost+↑(7*((p.relay so sn L' L'').oldIDs.length+(p.relay so sn L' L'').newIDs.length))
end DynApproxIdx.Main.NativeEditDirectoryStepOrigin


