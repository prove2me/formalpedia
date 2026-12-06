-- Prove2me | Definitions.hex_34.hex_82.Def_SscRootWorkflow
-- name    : SscRootWorkflow
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:26:08.793576+00:00
-- url     : https://prove2.me/theorems/34822cfb-ba4d-5c02-9aea-0269bbaa81c3
-- title:
--   Complete finite-control interpreter
-- statement:
--   Run the initializer, the recursive driver and the output projection in sequence with bounded workspace.

import Definitions.hex_7c.hex_86.Def_SscRootAdapters

namespace Ssc.D1.RootWorkflow

open WordCode WordFunction WordProcedure WordCode.Resources StackCode StackCode.Workflow OAI.Algorithms.SubexponentialSAT

variable (C switch : ℕ) (alu : BinaryMagnitude.Sound)

set_option maxRecDepth 8000
attribute [local irreducible] RecursiveDriver.ordinary RootAdapters.params RootAdapters.first RootAdapters.final_ LeafBridge.work

noncomputable def localWidth := 3+RootAdapters.width C switch
noncomputable def width := max (localWidth C switch) (RecursiveDriver.width alu)
noncomputable def open_ := SharedRegisters.extend (Nat.le_max_left (localWidth C switch) (RecursiveDriver.width alu))
  (word (RootAdapters.prepare C switch).code.proc)
noncomputable def close := SharedRegisters.extend (Nat.le_max_left (localWidth C switch) (RecursiveDriver.width alu))
  (word (RootAdapters.finish C switch).code.proc)
noncomputable def eval {q} (M : Machine q) := SharedRegisters.extend (Nat.le_max_right (localWidth C switch) (RecursiveDriver.width alu))
  (RecursiveDriver.machine alu M)
noncomputable def routine {q} (M : Machine q) := sequence (open_ C switch alu) (sequence (eval C switch alu M) (close C switch alu))
noncomputable def bank (s : Store 3) := ListRegisterProgram.wordStore (SharedRegisters.bank (width C switch alu) s)

private theorem absorb (p B : ℕ) (big : 2≤B) : 3*B^p+4≤B^(p+3) := by
  rw [pow_add]
  have eight : 8≤B^3 := (by norm_num : 8≤(2:ℕ)^3).trans (Nat.pow_le_pow_left big _)
  have pos : 1≤B^p := Nat.one_le_pow _ _ (by omega)
  nlinarith only [Nat.mul_le_mul_left (B^p) eight,pos]

theorem run {q} (M : Machine q) (d : ℕ) : ∃D,∀ (B W u : ℕ) (raw last : List Bool),
    let ctx := RootAdapters.context C switch raw
    let node := RootAdapters.boot raw
    2≤B → raw.length≤B → ctx.length≤B → node.length≤B → last.length≤B → u≤B^d*2^W →
    (RecursiveDriver.machine alu M).Returns (B^d)
      (ListRegisterProgram.wordStore (SharedRegisters.bank (RecursiveDriver.width alu) ![ctx,node,[false]])) u
      (ListRegisterProgram.wordStore (SharedRegisters.bank (RecursiveDriver.width alu) ![ctx,last,[]])) →
    ∃t≤B^D*2^W,(routine C switch alu M).Returns (B^D) (bank C switch alu ![raw,[],[]]) t
      (bank C switch alu ![RootControl.output ctx last,[],[]]) := by
  let op := RootAdapters.prepare C switch
  let cl := RootAdapters.finish C switch
  let h := Nat.le_max_left (localWidth C switch) (RecursiveDriver.width alu)
  let hR := Nat.le_max_right (localWidth C switch) (RecursiveDriver.width alu)
  have enough : 3≤localWidth C switch := Nat.le_add_right .. 
  obtain ⟨a,init⟩ := StaticRegisters.run op
  obtain ⟨b,finish⟩ := StaticRegisters.run cl
  obtain ⟨a',embedA⟩ := SharedRegisters.run enough h (word op.code.proc) a
  obtain ⟨b',embedB⟩ := SharedRegisters.run enough h (word cl.code.proc) b
  obtain ⟨e,embedR⟩ := SharedRegisters.run (RecursiveDriver.wide alu) hR (RecursiveDriver.machine alu M) d
  let top := a+b+d+a'+b'+e
  refine ⟨top+3,?_⟩
  intro B W u raw last ctx node large rawFit ctxFit nodeFit endFit cost tr
  have main (c : ℕ) (bound : c≤top) : B^c≤B^top := Nat.pow_le_pow_right (by omega) bound
  have cap := absorb top B large
  have up : B^top≤B^(top+3) := Nat.pow_le_pow_right (by omega) (by omega)
  have r : Fits (![raw,[],[]]:Store 3) B := RecursiveDriver.fit3 rawFit (by simp) (by simp)
  have n : Fits (![ctx,node,[false]]:Store 3) B := RecursiveDriver.fit3 ctxFit nodeFit (by simp; omega)
  have f : Fits (![ctx,last,[]]:Store 3) B := RecursiveDriver.fit3 ctxFit endFit (by simp)
  obtain ⟨u0,t0,step0⟩ := init B _ large r
  obtain ⟨u1,t1,step1⟩ := finish B _ large f
  have prep : op.eval ![raw,[],[]]= ![ctx,node,[false]] := RootAdapters.initialized C switch raw
  have post : cl.eval ![ctx,last,[]]= ![RootControl.output ctx last,[],[]] := RootAdapters.projected C switch ctx last
  rw [prep] at step0
  rw [post] at step1
  have pre := embedA B u0 _ _ large r step0
  have later := embedB B u1 _ _ large f step1
  have center := embedR B u _ _ large n tr
  have P := widen (open_ C switch alu) pre (main a' (by dsimp [top]; omega))
  have Q := widen (eval C switch alu M) center (main e (by dsimp [top]; omega))
  have R := widen (close C switch alu) later (main b' (by dsimp [top]; omega))
  have joined := sequenceReturns (open_ C switch alu) _ P (sequenceReturns (eval C switch alu M) _ Q R)
  simp only [max_self] at joined
  have price : u0+1+(u+1+(u1+1)+1)≤B^(top+3)*2^W := by
    have left := t0.trans (main a (by dsimp [top]; omega))
    have right := t1.trans (main b (by dsimp [top]; omega))
    have middle := cost.trans (Nat.mul_le_mul_right _ (main d (by dsimp [top]; omega)))
    have nonempty : 1≤2^W := Nat.one_le_two_pow
    have pad := Nat.mul_le_mul_left (2*B^top+4) nonempty
    have total := Nat.mul_le_mul_right (2^W) cap
    nlinarith only [left,right,middle,pad,total]
  exact ⟨_,price,widen _ joined up⟩

end Ssc.D1.RootWorkflow


