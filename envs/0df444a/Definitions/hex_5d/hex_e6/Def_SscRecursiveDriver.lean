-- Prove2me | Definitions.hex_5d.hex_e6.Def_SscRecursiveDriver
-- name    : SscRecursiveDriver
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:22:50.786312+00:00
-- url     : https://prove2.me/theorems/5de69b51-f812-5b82-9a01-58531ffe7b10
-- title:
--   Compiled recursive traversal
-- statement:
--   Link a finite-control node interpreter and a native leaf evaluator with physical branch tests.

import Definitions.hex_f4.hex_3f.Def_SscSharedRegisters
import Definitions.hex_00.hex_af.Def_SscDispatchWord
import Definitions.hex_29.hex_45.Def_SscLeafReturn
import Definitions.hex_bc.hex_16.Def_SscNodeLoop
import Definitions.hex_fe.hex_0e.Def_SscTwoStage

namespace Ssc.D1.RecursiveDriver

open WordCode WordFunction WordProcedure WordCode.Resources StackCode StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

set_option maxRecDepth 6000
set_option maxHeartbeats 800000

theorem withScratch (n : ℕ) (s : Store 3) : initial n s=SharedRegisters.bank (3+n) s := by
  funext i; refine Fin.addCases (m:=3) (n:=n) (fun j=>?_) (fun j=>?_) i
  · change initial n s (visible 3 n j)=_
    rw [initialInput,SharedRegisters.small _ _ (show (Fin.castAdd n j).val<3 from j.isLt)]; rfl
  · change initial n s (scratch 3 n j)=_
    rw [initialScratch,SharedRegisters.blank _ _ (show 3≤3+j.val by omega)]

theorem extendScratch {v} (wide : 3≤v) (n : ℕ) (s : Store 3) :
    initial n (SharedRegisters.bank v s)=SharedRegisters.bank (v+n) s := by
  funext i; refine Fin.addCases (m:=v) (n:=n) (fun j=>?_) (fun j=>?_) i
  · change initial n _ (visible v n j)=_
    rw [initialInput]; rfl
  · change initial n _ (scratch v n j)=_
    rw [initialScratch,SharedRegisters.blank _ _ (show 3≤v+j.val by omega)]

theorem nativeBank (ctx raw tag : List Bool) :
    LeafBridge.bank ctx raw tag=SharedRegisters.bank LeafBridge.Size ![ctx,raw,tag] := by
  unfold LeafBridge.bank
  rw [withScratch,extendScratch (show 3≤3+LeafInstall.Size from Nat.le_add_right ..)]

noncomputable def control (alu : BinaryMagnitude.Sound) (s : Store 2) :=
  ReturnStack.advance (NodeLoop.instruction alu).value NodeLoop.resume.value (s 0) (s 1)

noncomputable def ordinary (alu : BinaryMagnitude.Sound) : WordFunction.Routine (control alu) :=
  (ReturnStack.machineStep (NodeLoop.instruction alu).code NodeLoop.resume.code).code.convert (fun s=>ReturnStack.stepValue _ _ s)

attribute [local irreducible] ordinary LeafBridge.work

variable (alu : BinaryMagnitude.Sound)
noncomputable abbrev mainWidth := DispatchWord.width (ordinary alu) 0
noncomputable def width := max (mainWidth alu) LeafBridge.Size
theorem wideMain : 3≤mainWidth alu := Nat.le_add_right ..
theorem wideLeaf : 3≤LeafBridge.Size := (Nat.le_add_right 3 LeafInstall.Size).trans (Nat.le_add_right ..)
theorem wide : 3≤width alu := (wideMain alu).trans (Nat.le_max_left ..)

noncomputable def regular := SharedRegisters.extend (le_max_left (mainWidth alu) LeafBridge.Size) (DispatchWord.routine (ordinary alu) 0)
noncomputable def leaf {q} (M : Machine q) := SharedRegisters.extend (le_max_right (mainWidth alu) LeafBridge.Size) (LeafBridge.machine M)
noncomputable def flag := ListRegisterProgram.port (⟨2,wide alu⟩ : Fin (width alu))
noncomputable def machine {q} (M : Machine q) := TwoStage.machine (flag alu) (regular alu) (leaf alu M)

theorem fit3 {B} {x y z : List Bool} (hx : x.length≤B) (hy : y.length≤B) (hz : z.length≤B) :
    Fits (![x,y,z] : Store 3) B := by intro i; fin_cases i <;> assumption

theorem ordinaryRun : ∃D,∀ (B : ℕ) (ctx raw tag : List Bool),2≤B → ctx.length≤B → raw.length≤B → tag.length≤B →
    let next := control alu ![ctx,raw]
    ∃t≤B^D,(regular alu).Returns (B^D)
      (ListRegisterProgram.wordStore (SharedRegisters.bank (width alu) ![ctx,raw,tag])) t
      (ListRegisterProgram.wordStore (SharedRegisters.bank (width alu) ![ctx,next,ReturnStack.flag next])) := by
  obtain ⟨d,exec⟩ := DispatchWord.run (ordinary alu) 0
  obtain ⟨D,emb⟩ := SharedRegisters.run (wideMain alu) (le_max_left (mainWidth alu) LeafBridge.Size) _ d
  refine ⟨max d D,?_⟩
  intro B ctx raw tag large c r t
  obtain ⟨n,time_,tr⟩ := exec B ctx raw tag large c r t
  simp only [DispatchWord.bank,withScratch] at tr
  have physical := emb B n _ _ large (fit3 c r t) tr
  have one : 1≤B := by omega
  exact ⟨n,time_.trans (Nat.pow_le_pow_right one (le_max_left ..)),
    widen _ physical (Nat.pow_le_pow_right one (le_max_right ..))⟩

theorem branch (ctx raw tag : List Bool) :
    ListRegisterProgram.wordStore (SharedRegisters.bank (width alu) ![ctx,raw,tag]) (flag alu)=tag := by
  rw [flag,ListRegisterProgram.wordStore_port,SharedRegisters.small _ _ (by decide : 2<3)]
  rfl

end Ssc.D1.RecursiveDriver


