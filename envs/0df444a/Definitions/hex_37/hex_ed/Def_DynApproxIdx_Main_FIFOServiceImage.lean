-- Prove2me | Definitions.hex_37.hex_ed.Def_DynApproxIdx_Main_FIFOServiceImage
-- name    : DynApproxIdx_Main_FIFOServiceImage
-- status  : Definition
-- author  : @jonas
-- created : 2026-12-09T19:34:08.973502+00:00
-- url     : https://prove2.me/theorems/37edd51a-1b27-5e67-821a-f18bf7bcaee8
-- title:
--   The state changes of one background service decision
-- statement:
--   Starting at the finite controller's service decision, at most 29 instructions either transfer to reclamation or enter the background source image with exactly one edit staged. Snapshot inserts read the correct indexed text letter or zero padding, and snapshot deletes use the base text length. A queued edit is removed from all three physical storage banks. Only the chosen cursor advances and only an issued edit consumes service. The run preserves the streams and coin position and uses at most three additional sparse cells at any prefix.
-- source:
--   P. Charalampopoulos, J. Ellert, J. Radoszewski, Dynamic Approximate Text Indexing, STOC 2027 paper 1217, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1217.pdf. Phase replay from a snapshot followed by external edits in arrival order.

import Definitions.hex_41.hex_08.Def_DynApproxIdx_Main_PhaseLaunchImage
namespace DynApproxIdx.Main.NativeFIFO.ServiceImage
open DynBrooks LaunchImage
/-- The selected FIFO action based on the remaining service quota, the pending
snapshot script and the queued external edits. -/
def select (service cursor limit head tail : ℕ) : Label :=
  if service=0 then .sweep else if cursor<limit then .fromSnapshot else if head<tail then .fromQueue else .sweep
/-- The physical slot staged by the snapshot-reader branches. -/
def snapshotSlot {w} (a : Image w) (cursor scale size : ℕ) : QueueSlot w :=
  if cursor<scale then ⟨0,BitVec.ofNat w cursor,if cursor<size then
    a.cells (snapshotBank,(a.mem Reg.nextText+BitVec.ofNat w (2*cursor+2)).toNat) else 0⟩
  else ⟨1,BitVec.ofNat w size,0⟩
/-- Staging a source operation consumes one unit of service and enters the
selected background image. The header records distinguish inserts and deletes. -/
def Staged {w} (d : BankConfig w) (x : QueueSlot w) (service : ℕ) : Prop :=
  d.cpu.mem Reg.tag=x.tag ∧ d.cpu.mem Reg.position=x.pos ∧
  (x.tag=0 → d.cpu.mem Reg.letter=x.letter) ∧
  d.cpu.mem Reg.headerLeft=(if x.tag=0 then 3 else 2) ∧
  d.cpu.mem Reg.rawLeft=0 ∧ d.cpu.mem Reg.service=BitVec.ofNat w (service-1)
noncomputable def exec {w} (a : Image w) : BankInstr → Image w
  | .fetch b (.reg r) d => a.write d (a.cells (b,(a.mem r).toNat))
  | .put b (.reg r) v => {a with cells:=a.cells.update (b,(a.mem r).toNat) (a.mem v)}
  | i => execLine a i
noncomputable def runOps {w} (a : Image w) (ops : BankProgram) : Image w := ops.foldl exec a
-- Data operations of the physical service blocks, in program order.
def insertOps : BankProgram := [clear Reg.tag,copy Reg.position Reg.snapCursor,copy Reg.headerLeft Reg.three]
def delOps : BankProgram := [copy Reg.tag Reg.one,copy Reg.position Reg.baseLength,copy Reg.headerLeft Reg.two,inc Reg.snapCursor]
def zeroOps : BankProgram := [clear Reg.letter,inc Reg.snapCursor]
def letterOps : BankProgram := [.core (.add Reg.ptr Reg.snapCursor Reg.snapCursor),.core (.add Reg.ptr Reg.ptr Reg.two),
  .core (.add Reg.ptr Reg.ptr Reg.nextText),.fetch snapshotBank (.reg Reg.ptr) Reg.letter,inc Reg.snapCursor]
def issueOps : BankProgram := [clear Reg.rawLeft,dec Reg.service]
noncomputable def snapshot {w} (a : Image w) (i s n : ℕ) : Image w :=
  let b:=a.write Reg.tmp (BitVec.ofNat w i-BitVec.ofNat w s)
  if i<s then
    let c:=runOps b insertOps
    runOps (c.write Reg.tmp (BitVec.ofNat w i-BitVec.ofNat w n)) (if i<n then letterOps else zeroOps)
  else runOps b delOps
noncomputable def dequeue {w} (a : Image w) : Image w :=
  let b:=runOps a popQueue
  let c:=b.write Reg.tmp (b.mem Reg.tag-1)
  runOps c (if b.mem Reg.tag=0 then [copy Reg.headerLeft Reg.three] else [copy Reg.headerLeft Reg.two])
/-- The state at the next background job, or at the retired-bank sweep when
there is no ready job. All registers not used by staging retain their values. -/
noncomputable def Dispatch {w} (loc : Label→ℕ) (u d : BankConfig w) (bg : Fin 3) (q i limit s n h tail : ℕ) : Prop :=
  let snap := 0<q ∧ i<limit
  let queued := 0<q ∧ limit ≤ i ∧ h<tail
  let x := if i<limit then snapshotSlot (view u) i s n else queueRead u.cells queueBank h
  (if snap ∨ queued then d.cpu.pc=loc (.jobImage bg) ∧ Staged d x q else
    d.cpu.pc=loc .sweep ∧ ∀ r≠Reg.tmp,d.cpu.mem r=u.cpu.mem r) ∧
  d.cells=(if queued then queueWrite u.cells queueBank h default else u.cells) ∧
  d.cpu.mem Reg.head=BitVec.ofNat w (if queued then h+1 else h) ∧
  d.cpu.mem Reg.snapCursor=BitVec.ofNat w (if snap then i+1 else i) ∧
  ∀ r, r∉([16,17,18,20,21,24,25,64,68,69,70,98,109]:List ℕ) → d.cpu.mem r=u.cpu.mem r
end DynApproxIdx.Main.NativeFIFO.ServiceImage


