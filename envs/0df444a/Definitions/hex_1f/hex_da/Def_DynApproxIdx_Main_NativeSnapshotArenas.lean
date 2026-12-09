-- Prove2me | Definitions.hex_1f.hex_da.Def_DynApproxIdx_Main_NativeSnapshotArenas
-- name    : DynApproxIdx_Main_NativeSnapshotArenas
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:34:20.003057+00:00
-- url     : https://prove2.me/theorems/1fda174c-9e91-5d95-8508-d7b316cf05f4
-- title:
--   Physical snapshot text and edit arrays across phase rotation
-- statement:
--   The native snapshot worker shares one sparse bank with two alternating literal text buffers, two alternating edit logs, and common temporary storage. A physically represented edit log contains the seven-word scan slot for each edit and zeros throughout its remaining region. At the end of reconstruction, the next literal text occupies its target buffer and the entire old text, old log and temporary regions are available for reuse. The source register seed is the ten numeric words laid down by phase launch.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 submission 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf, Appendix A, pp. 56–57 (PDF pp. 58–59), proof of Lemma 3.4. Persistent memory invariant for phase-based FIFO reconstruction.

import Definitions.hex_ba.hex_56.Def_DynApproxIdx_Main_NativeReplayBounds

namespace DynApproxIdx.Main.NativeFIFO.SnapshotArenas
open DynBrooks

/-- The two text buffers and the two edit logs exchange roles on a phase
boundary. A fifth region supplies the common reduction workspace. -/
structure Layout where
  size : ℕ
  previous : ℕ
  result : ℕ
  frozen : ℕ
  active : ℕ
  scratch : ℕ
  deriving DecidableEq

def physical (w : ℕ) (swapped : Bool) : Layout :=
  let u:=2^(w-5)
  if swapped then ⟨u,2*u,u,4*u,3*u,5*u⟩ else ⟨u,u,2*u,3*u,4*u,5*u⟩

def Layout.rotate (a : Layout) : Layout := ⟨a.size,a.result,a.previous,a.active,a.frozen,a.scratch⟩

/-- Three forward-scan records for each valid edit occupy seven words. The
suffix of the entire reserved region is empty, independently of the size of
any earlier generation. -/
def EditArray {w : ℕ} (c : Config w) (base size n : ℕ) (edits : List Op) : Prop :=
  7*edits.length ≤ size ∧ ScanLayer c base 7 (TextScan.editPlans n edits) ∧
  ZeroRange c (base+7*edits.length) (size-7*edits.length)

/-- Input to a new snapshot worker. The old literal text and immutable edit
records are its only high-memory input. The open log is represented separately
and may acquire edits while the worker is suspended. -/
def Frozen {w : ℕ} (a : Layout) (c : Config w) (T : List ℕ) (edits : List Op) : Prop :=
  ScanSlot c a.previous a.size (T.map TextScan.emit) ∧ EditArray c a.frozen a.size T.length edits ∧
  ZeroRange c a.result a.size ∧ ZeroRange c a.scratch a.size

/-- After reconstruction, the next literal text is present and the complete
old text, immutable log and scratch regions are zero for reuse. -/
def Rebuilt {w : ℕ} (a : Layout) (c : Config w) (T : List ℕ) : Prop :=
  ScanSlot c a.result a.size (T.map TextScan.emit) ∧ ZeroRange c a.previous a.size ∧
  ZeroRange c a.frozen a.size ∧ ZeroRange c a.scratch a.size

/-- Every nonzero snapshot word above the fixed worker registers is inside
one of the five allocated regions. -/
def Confined {w : ℕ} (a : Layout) (c : Config w) : Prop:=
  ∀ i≥31,¬inSpan a.previous a.size i → ¬inSpan a.result a.size i → ¬inSpan a.frozen a.size i →
    ¬inSpan a.active a.size i → ¬inSpan a.scratch a.size i → c.mem i=0

/-- Mathematical memory of the deterministic worker, extracted from bank 3.
Input, output, PC and coin index here are local to the worker. -/
def workerView {w : ℕ} (c : BankConfig w) (pc : ℕ) : Config w:=⟨pc,fun i=>c.cells (snapshotBank,i),[],0,[],∅⟩

/-- The ten worker registers written at phase launch, before padding the frozen
edit log. The active log has its own pointer in the host register file. -/
def Seed {w : ℕ} (a : Layout) (c : Config w) (T : List ℕ) (edits : List Op) : Prop :=
  let m:=2^Nat.clog 2 edits.length
  let resultText:=edits.foldl (fun x o=>o.apply x) T
  c.pc=0 ∧ c.input=[] ∧ c.mem 20=BitVec.ofNat w 7 ∧ c.mem 21=BitVec.ofNat w (7*m) ∧
  c.mem 22=BitVec.ofNat w a.frozen ∧ c.mem 23=BitVec.ofNat w a.scratch ∧
  c.mem 25=BitVec.ofNat w a.previous ∧ c.mem 26=BitVec.ofNat w a.result ∧
  c.mem 27=BitVec.ofNat w (a.frozen+7*edits.length) ∧ c.mem 28=BitVec.ofNat w (m-edits.length) ∧
  c.mem 29=BitVec.ofNat w resultText.length ∧ c.mem 30=BitVec.ofNat w 5

end DynApproxIdx.Main.NativeFIFO.SnapshotArenas


