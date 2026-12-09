-- Prove2me | Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage
-- name    : DynApproxIdx_Main_PhaseLaunchImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T18:59:51.542876+00:00
-- url     : https://prove2.me/theorems/410804a1-1a2f-5cab-bdfd-a27b29f82bfe
-- title:
--   The complete sparse image at a replay phase launch
-- statement:
--   From a rotation or from the initial launch, the actual linked bank machine reaches its next external input within 400 plus the source program length plus five times the two ceiling logarithms. Its complete core register file and sparse banks equal the explicit phase-launch image, including the snapshot words, both mark regions, the worker quota and the retired bank measurement. Throughout the run it adds at most ten sparse cells, preserves input, output and the tape cursor, and has no earlier blocking read.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Two-phase rebuilding, FIFO replay and phase-boundary setup.

import Definitions.hex_ba.hex_56.Def_DynApproxIdx_Main_NativeReplayBounds
namespace DynApproxIdx.Main.NativeFIFO.LaunchImage
open DynBrooks
abbrev File (w:ℕ) := ℕ → BitVec w
abbrev Cells (w:ℕ) := (ℕ×ℕ) →₀ BitVec w
structure Image (w : ℕ) where
  mem : File w
  cells : Cells w
def view {w : ℕ} (d : BankConfig w) : Image w := ⟨d.cpu.mem,d.cells⟩
def Image.write {w} (a : Image w) (r : ℕ) (v : BitVec w) : Image w := {a with mem:=Function.update a.mem r v}
def Image.bankCount {w} (a : Image w) (b : ℕ) := ((a.cells.support.filter (fun k => k.1=b)).image Prod.snd).card
/-- Straight parts of the finite controller update core registers and a bounded
list of hard-coded virtual worker words. -/
noncomputable def execLine {w} (a : Image w) : BankInstr → Image w
  | .core (.one d) => a.write d 1
  | .core (.add d x y) => a.write d (a.mem x+a.mem y)
  | .core (.sub d x y) => a.write d (a.mem x-a.mem y)
  | .core (.mul d x y) => a.write d (a.mem x*a.mem y)
  | .core (.udiv d x y) => a.write d (a.mem x/a.mem y)
  | .put b (.lit n) r => {a with cells:=a.cells.update (b,n) (a.mem r)}
  | .count b r => a.write r (BitVec.ofNat w (a.bankCount b))
  | _ => a
noncomputable def execute {w} (a : Image w) (ops : BankProgram) := ops.foldl execLine a
def rotateOps := swapRegs Reg.oldText Reg.nextText ++ swapRegs Reg.frozenLog Reg.openLog ++
    [copy Reg.frozenCount Reg.openCount,clear Reg.openCount]
def launchOps : BankProgram :=
    [copy Reg.baseLength 3,clear Reg.snapCursor,.core (.add Reg.snapLimit Reg.scale Reg.scale),
     .core (.sub Reg.snapLimit Reg.snapLimit Reg.baseLength),clear Reg.head,clear Reg.tail,
     clear Reg.workReady,clear Reg.initReady,clear Reg.rawLeft,copy Reg.bgTag Reg.k,
     copy Reg.bgPos Reg.scale,clear Reg.bgLetter,copy Reg.bgPending Reg.two,copy Reg.m Reg.one]
def seedOps : BankProgram :=
    [virtualWord 20 Reg.seven,.core (.mul Reg.tmp Reg.m Reg.seven),virtualWord 21 Reg.tmp,
     virtualWord 22 Reg.frozenLog,virtualWord 23 Reg.treeScratch,virtualWord 25 Reg.oldText,
     virtualWord 26 Reg.nextText,.core (.mul Reg.ptr Reg.frozenCount Reg.seven),
     .core (.add Reg.ptr Reg.ptr Reg.frozenLog),virtualWord 27 Reg.ptr,.core (.sub Reg.tmp Reg.m Reg.frozenCount),
     virtualWord 28 Reg.tmp,virtualWord 29 Reg.baseLength,virtualWord 30 Reg.five,
     clear Reg.logNow,copy Reg.logPower Reg.one]
def quotaOps : BankProgram :=
    [.core (.add Reg.tmp Reg.logNow Reg.one),.core (.mul Reg.workQuota Reg.tmp Reg.workFactor)]
def measureOps (b : Fin 3) : BankProgram :=
    [.count b.val Reg.tmp,.core (.udiv Reg.sweepQuota Reg.tmp Reg.rounds),inc Reg.sweepQuota]
def markFile {w} (a : Image w) (base n : ℕ) : Image w :=
  {a with mem:=fun r => if base≤r ∧ r<base+n then (if r=base then 0-1 else 0) else a.mem r}
/-- The sparse configuration and all data registers at the next wait instruction.
The two while loops are represented by their closed-form power and level. -/
noncomputable def result {w} (R : Program) (rotate : Bool) (start : Image w) (f s : ℕ) (bg ret : Fin 3) : Image w :=
  let a := if rotate then execute start rotateOps else start
  let b := execute a launchOps
  let c := b.write Reg.m (BitVec.ofNat w (2^Nat.clog 2 f))
  let d := execute c seedOps
  let g := (d.write Reg.logPower (BitVec.ofNat w (2^Nat.clog 2 s))).write Reg.logNow (BitVec.ofNat w (Nat.clog 2 s))
  let h := markFile (execute g quotaOps) (workerMarks R) seededSnapshot.length
  let j := markFile h (sourceMarks R bg) R.length
  execute j (measureOps ret)
end DynApproxIdx.Main.NativeFIFO.LaunchImage


