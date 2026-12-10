-- Prove2me | Definitions.hex_75.hex_04.Def_DynApproxIdx_Main_NativeEditDirectoryStep
-- name    : DynApproxIdx_Main_NativeEditDirectoryStep
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-10T18:34:58.436175+00:00
-- url     : https://prove2.me/theorems/75041ab6-d588-5587-9b49-2df4f95421fe
-- title:
--   One measured iteration of the fixed-scale edit directory
-- statement:
--   The physical selector reads the current pass, executes its verified edit layer, and returns to the loop entry. The final jump changes only the program counter and adds one instruction to the resource bound.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Native fixed-scale parse patch controller.

import Definitions.hex_9a.hex_94.Def_DynApproxIdx_Main_NativeEditDirectoryWalk

namespace DynApproxIdx.Main.NativeEditDirectoryStep
open DynBrooks RangeTree.RAM TemporarySideJournal FixedScaleController DirectoryParseRepair NativeExecuteEditLayer
open NativePermanentSideArguments NativeLazyParseSide

def bodyAt (pc : ℕ) (op : FragmentPass) := match op with
  | .runs => NativeEditDirectoryWalk.runsAt pc
  | .half _ => NativeEditDirectoryWalk.halfAt pc

def halfMode : FragmentPass → Bool | .runs=>false | .half _=>true

def Guard {w : ℕ} (σ D j H : ℕ) (r : PassRow) (s : Config w) :=
  2 < w ∧ 160 ≤ D ∧ D+5*H < cap σ ∧ 2*j < 2^w ∧ 2*H < 2^w ∧ j < cap σ ∧ H < cap σ ∧
  (s.mem (header+4)).toNat=D ∧ (s.mem (header+5)).toNat=H ∧ (s.mem passCell).toNat=j ∧
  (j<H → rowAt (TemporarySideJournal.observe s).mem D j r) ∧
  8*(NativeSelectEditPass.loadCursor.degree+1)*Nat.clog 2 (σ+3) ≤ w ∧ 8*(NativeSelectEditPass.loadMode.degree+1)*Nat.clog 2 (σ+3) ≤ w

def Ready {w : ℕ} (σ N base : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (ω : ℕ→BitVec w) (s : Config w) :=
  let a:=p.current
  Guard σ a.table a.pass a.layers a.row s ∧ a.pass<a.layers ∧ a.row.half=halfMode p.op ∧
  ∀d:Config w,(∀i,128 ≤ i → d.mem i=s.mem i) → d.coinPos=s.coinPos →
    BankReady σ p d ∧ (∀u:Config w,BankFrame p d u → ParentReady σ p u) ∧
    (∀ (so sn wo wn root : ℕ) (L' L'' : List ParseSymbol) (u v : Config w),
      let b:=p.relay so sn L' L''
      BankFrame p d u → Emitted p b wo wn root u v → FinishReady σ N base (p.update wo wn) b W cache ω v)

def Spec := ∀ (σ w N base pc : ℕ) (p : Plan) (W : Workspace) (cache : Cache) (P : Program) (ω : ℕ→BitVec w) (c : Config w),
  Ready σ N base p W cache ω c → At P pc (NativeEditDirectoryWalk.code pc) → c.pc=pc →
  ∃ (scan execution wo wn words root so sn : ℕ) (L' L'' : List ParseSymbol) (u v : Config w) (start beforeCommit commitOut : NatState) (done : Finset ℕ),
    let bodyIn:=run P ω c scan
    let bodyOut:=run P ω bodyIn execution
    let cost:=scan+execution+1
    let d:=run P ω c cost
    scan ≤ NativeSelectEditPass.budget ∧ bodyIn.coinPos=c.coinPos ∧ (∀i,128 ≤ i → bodyIn.mem i=c.mem i) ∧
    Outcome N (bodyAt pc p.op) p W cache P ω bodyIn execution wo wn words root so sn L' L'' u v start beforeCommit commitOut done ∧
    d={bodyOut with pc:=pc} ∧ d.input=c.input ∧ d.output=c.output ∧
    (∀i < cost,¬IsCompleted P (run P ω c i)) ∧ ∀i ≤ cost,
      usedCells (run P ω c i) ≤ usedCells c+↑cost+↑(7*((p.relay so sn L' L'').oldIDs.length+(p.relay so sn L' L'').newIDs.length))
end DynApproxIdx.Main.NativeEditDirectoryStep


