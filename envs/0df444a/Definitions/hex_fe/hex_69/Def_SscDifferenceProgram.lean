-- Prove2me | Definitions.hex_fe.hex_69.Def_SscDifferenceProgram
-- name    : SscDifferenceProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:43.041637+00:00
-- url     : https://prove2.me/theorems/fe69dd77-f2a7-5763-84bb-f2ac854867c6
-- title:
--   One compiled divided difference
-- statement:
--   A fixed word program computes a new ordinate by subtracting the pivot value and multiplying by the inverse of the abscissa difference.

import Definitions.hex_64.hex_49.Def_SscInverseProgram

namespace Ssc.D1.DifferenceProgram

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram

def setup : List Cmd := [.ring .sub 1 10 8,.ring .sub 16 11 9,
  .bits BinaryWord.copy 0 12 12,.bits BinaryWord.copy 6 13 13,.bits BinaryWord.copy 7 14 14]

def finish : Cmd := .ring .mul 15 16 2
def program {v} (K : Kernel v) : Word v :=
  seq (WordPlan.program K setup) (seq (InverseProgram.inverse K) (call K finish))

theorem stable {v} (K : Kernel v) : Stable (program K) :=
  growth_seq (growth_seq (KernelIterations.ringStable _ _ _ _ _) (growth_seq (KernelIterations.ringStable _ _ _ _ _)
    (growth_seq (HornerProgram.bitStable K BinaryWord.copy 0 12 12 (assign_stable _ _))
    (growth_seq (HornerProgram.bitStable K BinaryWord.copy 6 13 13 (assign_stable _ _))
    (growth_seq (HornerProgram.bitStable K BinaryWord.copy 7 14 14 (assign_stable _ _)) stable_skip)))))
    (growth_seq (InverseProgram.refineStable _) (KernelIterations.ringStable _ _ _ _ _))

theorem polynomial {v} (K : Kernel v) : Poly (program K) :=
  poly_seq (WordPlan.polynomial K setup) (poly_seq (InverseProgram.poly K) (callPoly K finish))

theorem invPorts {v} (K : Kernel v) (j : Reg) : publicPort v j∈(InverseProgram.inverse K).writes ↔
    j∈([2,3,4,5,6,7] : List Reg) := by
  simp only [InverseProgram.inverse,InverseProgram.seed,seq,InverseProgram.loops,times,InverseProgram.digit,
    InverseProgram.reset,InverseProgram.square,InverseProgram.digits,KernelIterations.refine,KernelIterations.body,
    KernelIterations.commands,Finset.mem_union,Finset.mem_insert,pp,callWrites,WordPlan.modified,List.map_cons,List.map_nil,
    List.mem_cons,List.not_mem_nil,dest]
  tauto

theorem writesPublic {v} (K : Kernel v) (j : Reg) : publicPort v j∈(program K).writes ↔
    j∈([0,1,2,3,4,5,6,7,15,16] : List Reg) := by
  simp only [program,seq,Finset.mem_union,WordPlan.modified,invPorts,callWrites,setup,finish,
    List.map_cons,List.map_nil,List.mem_cons,List.not_mem_nil,dest]
  tauto

theorem invSettings {v} (K : Kernel v) (i : Fin v) (hi : i∈K.settings) :
    internal v i∉(InverseProgram.inverse K).writes := by
  simp [InverseProgram.inverse,InverseProgram.seed,seq,InverseProgram.loops,times,InverseProgram.digit,
    KernelIterations.refine,KernelIterations.body,WordPlan.settingsSafe K _ i hi,callSafe K _ i hi]

theorem keepsSettings {v} (K : Kernel v) (i : Fin v) (hi : i∈K.settings) :
    internal v i∉(program K).writes := by
  simp [program,seq,WordPlan.settingsSafe K setup i hi,invSettings K i hi,callSafe K finish i hi]

def reciprocal {A} (ops : RingCode A) (one : A) (d p : ℕ) (x y : A) :=
  let diff := ops.sub x y
  RingCode.refineInverse ops one diff p (FrobeniusSeed.seed ops one diff d)

theorem run {v A} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (valid : Implements K params ops enc) (one : A) (d p : ℕ) (h r : A×A) (s : Store (v+32))
    (parms : Agrees K.settings (s ∘ internal v) params) (headx : s (publicPort v 8)=enc h.1)
    (heady : s (publicPort v 9)=enc h.2) (rowx : s (publicPort v 10)=enc r.1)
    (rowy : s (publicPort v 11)=enc r.2) (unit : s (publicPort v 12)=enc one)
    (prec : (s (publicPort v 13)).length=p) (deg : (s (publicPort v 14)).length=d) :
    (program K).proc.result s (publicPort v 15)=enc (ops.mul (ops.sub r.2 h.2) (reciprocal ops one d p r.1 h.1)) := by
  let view := s ∘ publicPort v
  have begin_ : Represents K params s view := ⟨fun _=>rfl,parms⟩
  let diff := ops.sub r.1 h.1
  let num := ops.sub r.2 h.2
  have build : HornerTrace.Reaches ops enc view setup (fun t=>t 1=enc diff ∧ t 16=enc num ∧ t 0=enc one ∧
      t 6=view 13 ∧ t 7=view 14) := by
    refine HornerTrace.ringOp r.1 h.1 rowx headx ?_
    refine HornerTrace.ringOp r.2 h.2 ?_ ?_ ?_
    · exact (Function.update_of_ne (by decide : (11:Reg)≠1) _ _).trans rowy
    · exact (Function.update_of_ne (by decide : (9:Reg)≠1) _ _).trans heady
    refine HornerTrace.bits (enc one) ?_ ?_
    · simp (disch := decide) [BinaryWord.copy,Function.update_of_ne,view,unit]
    refine HornerTrace.bits (view 13) ?_ ?_
    · simp (disch := decide) [BinaryWord.copy,Function.update_of_ne]
    refine HornerTrace.bits (view 14) ?_ ?_
    · simp (disch := decide) [BinaryWord.copy,Function.update_of_ne]
    apply HornerTrace.stop
    simp (disch := decide) [Function.update_of_ne,act,diff,num]
  obtain ⟨t,tr,hx,hy,ho,hp,hd⟩ := build
  let a := (WordPlan.program K setup).proc.result s
  have actual := WordPlan.sound K params ops enc valid begin_ tr
  have p' : (a (publicPort v 6)).length=p := (congrArg List.length ((actual.visible 6).trans hp)).trans prec
  have d' : (a (publicPort v 7)).length=d := (congrArg List.length ((actual.visible 7).trans hd)).trans deg
  let inv := reciprocal ops one d p r.1 h.1
  have val := InverseProgram.run K params ops enc valid one diff a actual.settings
    ((actual.visible 0).trans ho) ((actual.visible 1).trans hx)
  rw [p',d'] at val
  let b := (InverseProgram.inverse K).proc.result a
  have comp : Represents K params b (b ∘ publicPort v) := ⟨fun _=>rfl,fun i hi=>
    ((InverseProgram.inverse K).frame _ (invSettings K i hi) a).trans (actual.settings i hi)⟩
  have saved : b (publicPort v 16)=enc num := ((InverseProgram.inverse K).frame _ (by rw [invPorts]; decide) a).trans
    ((actual.visible 16).trans hy)
  have end_ := WordPlan.runOne K params ops enc valid comp (One.ring num inv .mul 15 16 2 saved val)
  exact (end_.visible 15).trans (Function.update_self ..)

end Ssc.D1.DifferenceProgram


