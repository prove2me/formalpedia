-- Prove2me | Definitions.hex_06.hex_f0.Def_SscSourceMachine
-- name    : SscSourceMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:06:48.542813+00:00
-- url     : https://prove2.me/theorems/06f0d3fa-adac-540f-963f-f0e07056512e
-- title:
--   Multiply source factors
-- statement:
--   A word program evaluates each signed form and multiplies its power into the coefficient.

import Definitions.hex_79.hex_6c.Def_SscPacketRowRun

namespace Ssc.D1.SourceMachine

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def header (i : Reg) : List WordOp := [⟨BinaryWord.unaryValue,i,0,0⟩,⟨BinaryWord.unaryRest,0,0,0⟩]

def mulCmd := Cmd.ring .mul 20 20 4
def power {v} (K : Kernel v) := times (publicPort v 9) (call K mulCmd) (by rw [callWrites]; decide)
def factor {v} (K : Kernel v) := seq (words K (header 9)) (seq (FormMachine.program K) (power K))

theorem factorWrites {v} (K : Kernel v) (j : Reg) (h : j∉([0,4,5,6,7,9,20]:List Reg)) :
    publicPort v j∉(factor K).writes := by
  simp [factor,power,header,seq,times,wordWrites,callWrites,mulCmd,dest,FormMachine.program,FormMachine.loop,FormMachine.step,
    FormMachine.header,FormMachine.row,WordArithmetic.select,branch,FormMachine.adding,skip] at h ⊢; tauto

def factors {v} (K : Kernel v) := times (publicPort v 10) (factor K) (factorWrites K 10 (by decide))
def program {v} (K : Kernel v) := seq (words K (header 10)) (factors K)

theorem headerStable {v} (K : Kernel v) (i : Reg) : Stable (words K (header i)) := by
  apply wordStable; intro x hx; simp [header] at hx; rcases hx with rfl|rfl
  · exact BinaryWord.valueStable
  · exact BinaryWord.restStable

theorem factorStable {v} (K : Kernel v) : Stable (factor K) := growth_seq (headerStable K 9) (growth_seq (FormMachine.stable K)
  (times_stable _ (call K mulCmd) _ (KernelIterations.ringStable K .mul 20 20 4)))

theorem factorPoly {v} (K : Kernel v) : Poly (factor K) := poly_seq (WordPlan.polynomial _ _) (poly_seq (FormMachine.polynomial K)
  (times_poly _ (call K mulCmd) _ (callPoly _ _) (KernelIterations.ringStable K .mul 20 20 4)))

theorem stable {v} (K : Kernel v) : Stable (program K) := growth_seq (headerStable K 10) (times_stable _ _ _ (factorStable K))
theorem polynomial {v} (K : Kernel v) : Poly (program K) := poly_seq (WordPlan.polynomial K _) (times_poly _ _ _ (factorPoly K) (factorStable K))

structure Frame {v w A} (K : Kernel v) (params : Store v) (ops : RingCode A) (c : TapeCodec A)
    (bits : List Bool) (s : Store (v+32)) : Prop where
  env : Agrees K.settings (s ∘ internal v) params
  args : s (publicPort v 1)=bits
  width : (s (publicPort v 2)).length=w
  zero : s (publicPort v 3)=c.write ops.zero

theorem headerView (s : View) (i : Reg) (ne : i≠0) (n : ℕ) (tail : List Bool) (raw : s 0=TapeCodec.natural.write n++tail) :
    let t := simulate (header i) s
    t i=List.replicate n true ∧ t 0=tail := by
  simp [simulate,header,WordOp.eval,Function.update_of_ne,ne,Ne.symm ne,raw,FormMachine.countWord,FormMachine.restWord]

theorem parse {v w A} (K : Kernel v) (params : Store v) (ops : RingCode A) (c : TapeCodec A) (ok : Implements K params ops c.write)
    (bits tail : List Bool) (s : Store (v+32)) (f : Frame (w:=w) K params ops c bits s) (i : Reg)
    (away : i∉([0,1,2,3,20]:List Reg)) (n : ℕ) (raw : s (publicPort v 0)=TapeCodec.natural.write n++tail) :
    let t := (words K (header i)).proc.result s
    Frame (w:=w) K params ops c bits t ∧ t (publicPort v 0)=tail ∧ t (publicPort v i)=List.replicate n true ∧
      t (publicPort v 20)=s (publicPort v 20) := by
  have ne (j : Reg) (h : j∈([0,1,2,3,20]:List Reg)) : i≠j := fun e=>away (e.symm ▸ h)
  have rc := wordRun K params ops c.write ok (header i) s f.env
  have ⟨cnt,r⟩ := headerView (s ∘ publicPort v) i (ne 0 (by decide)) n tail raw
  have same (j : Reg) (hi : i≠j) (nz : j≠0) := (words K (header i)).frame (publicPort v j)
    (by rw [wordWrites]; simp [header,Ne.symm hi,nz]) s
  exact ⟨⟨rc.settings,(same 1 (ne 1 (by decide)) (by decide)).trans f.args,
    (congrArg List.length (same 2 (ne 2 (by decide)) (by decide))).trans f.width,(same 3 (ne 3 (by decide)) (by decide)).trans f.zero⟩,
    (rc.visible 0).trans r,(rc.visible i).trans cnt,same 20 (ne 20 (by decide)) (by decide)⟩

def sourceBytes {A} (c : TapeCodec A) (x : ℕ×PortForm A) := TapeCodec.natural.write x.1++(TapeCodec.form c).write x.2

def weight {A R} [CommRing R] (ops : RingCode A) (read : A→R) (bits : List Bool) (x : ℕ×PortForm A) :=
  read (ops.formAt bits x.2)^x.1

end Ssc.D1.SourceMachine


