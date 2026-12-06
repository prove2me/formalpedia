-- Prove2me | Definitions.hex_93.hex_7d.Def_SscPacketCallback
-- name    : SscPacketCallback
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:08:50.148813+00:00
-- url     : https://prove2.me/theorems/937dc6af-229b-5d9c-85f7-4b0cf7ebd0da
-- title:
--   Callback for one packet choice
-- statement:
--   Restore the immutable header, scan the rows and update the running sum.

import Definitions.hex_d4.hex_eb.Def_SscPacketGateRun
import Definitions.hex_9b.hex_8e.Def_SscPacketSweepChoices
import Definitions.hex_42.hex_09.Def_SscWorkflowAssignment

namespace Ssc.D1.PacketCallback

open WordCode WordCode.Block WordCode.Resources WordRing WordPlan CoefficientProgram PacketTerm

abbrev Width (v : ℕ) := (v+32)+24
abbrev Scope (v : ℕ) := Width v+8

def bank (v : ℕ) : Fin (Width v) ↪ Fin (Scope v) := Fin.castAddEmb 8
def fixedPort (v : ℕ) : Fin 8 ↪ Fin (Scope v) := Fin.natAddEmb (Width v)
def counters (v : ℕ) : WordVisit.Slots (Scope v) := (⟨![3,4,5,6],by decide⟩ : Fin 4 ↪ Fin 8).trans (fixedPort v)

@[simp] theorem bb {v} {i j : Fin (Width v)} : bank v i=bank v j ↔ i=j := (bank v).injective.eq_iff
@[simp] theorem ff {v} {i j : Fin 8} : fixedPort v i=fixedPort v j ↔ i=j := (fixedPort v).injective.eq_iff
@[simp] theorem bf {v} (i : Fin (Width v)) (j : Fin 8) : bank v i≠fixedPort v j := by
  intro e; have h := congrArg Fin.val e; change i.val=Width v+j.val at h; have := i.isLt; omega
@[simp] theorem fb {v} (j : Fin 8) (i : Fin (Width v)) : fixedPort v j≠bank v i := (bf i j).symm

def reset (v : ℕ) : Block (Scope v) := series [
  assign (bank v (pub v 0)) (fixedPort v 0),assign (bank v (aux v 2)) (fixedPort v 1),
  assign (bank v (aux v 17)) (fixedPort v 2),assign (bank v (aux v 0)) (fixedPort v 3),
  assign (bank v (aux v 3)) (bank v (pub v 8))]

def scan {v} (K : Kernel v) := seq (PacketSweep.loop K) (PacketGate.program K)
def body {v} (K : Kernel v) := seq (reset v) (Allocation.place (bank v) (scan K))

theorem stable {v} (K : Kernel v) : Stable (body K) := by
  have init : Stable (reset v) := series_stable _ (by intro x h; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> exact assign_stable _ _)
  exact growth_seq init (Allocation.growth _ (growth_seq (PacketSweep.stable K) (PacketGate.stable K)))

theorem polynomial {v} (K : Kernel v) : Poly (body K) := by
  have init : Poly (reset v) := series_poly _ (by intro x h; simp at h; rcases h with rfl|rfl|rfl|rfl|rfl <;> exact assign_poly _ _)
  exact poly_seq init (Allocation.polynomial _ (poly_seq (PacketSweep.polynomial K) (PacketGate.polynomial K)))

theorem fixedFree {v} (K : Kernel v) (j : Fin 8) : fixedPort v j∉(body K).writes := by
  simp [body,reset,seq,series,skip,assign,Allocation.place,Finset.mem_map]

private theorem resetFree {v} (j : Reg) (h : j∉([0,2,3,17,18]:List Reg)) :
    bank v (aux v j)∉(reset v).writes := by
  simp [reset,series,seq,skip,assign,pub] at h ⊢
  tauto

attribute [local irreducible] PacketTerm.program PacketGate.program PacketDigit.program PacketGate.test

theorem preservedAux {v} (K : Kernel v) (j : Reg)
    (d : j∉PacketDigit.program.writes) (g : j∉PacketGate.test.writes)
    (protect_ : j∉([0,2,3,17,18]:List Reg)) : bank v (aux v j)∉(body K).writes := by
  have a : aux v j∉(PacketTerm.program K).writes := protectedAux K j d (fun eq=>protect_ (eq.symm ▸ (by decide : (3:Reg)∈[0,2,3,17,18])))
  have b : aux v j∉(PacketGate.program K).writes := PacketGate.preserved K j g (fun eq=>protect_ (eq.symm ▸ (by decide : (18:Reg)∈[0,2,3,17,18])))
  have n17 : j≠17 := fun eq=>protect_ (eq.symm ▸ (by decide : (17:Reg)∈[0,2,3,17,18]))
  have step : aux v j∉(PacketSweep.loop K).writes := by
    change aux v j∉insert (aux v 17) (PacketTerm.program K).writes
    simpa only [Finset.mem_insert,aa,not_or] using And.intro n17 a
  have scan_ : aux v j∉(scan K).writes := fun h=>(Finset.mem_union.mp h).elim step b
  have lift_ : bank v (aux v j)∉(Allocation.place (bank v) (scan K)).writes := by
    intro h; obtain ⟨k,hk,e⟩ := Finset.mem_map.mp h
    exact scan_ ((bank v).injective e ▸ hk)
  exact fun h=>(Finset.mem_union.mp h).elim (resetFree j protect_) lift_

theorem resetFields {v} (s : Store (Scope v)) :
    let a := (reset v).proc.result s ∘ bank v
    a (pub v 0)=s (fixedPort v 0) ∧ a (aux v 2)=s (fixedPort v 1) ∧ a (aux v 17)=s (fixedPort v 2) ∧
    a (aux v 0)=s (fixedPort v 3) ∧ a (aux v 3)=s (bank v (pub v 8)) := by
  simp (disch := decide) [reset,series,seq,assign,skip,Function.update_apply,pub]

theorem resetCore {v} (s : Store (Scope v)) (j : Fin (v+32)) (h : j≠publicPort v 0) :
    (reset v).proc.result s (bank v (core v j))=s (bank v (core v j)) := by
  apply (reset v).frame
  simp [reset,series,seq,assign,skip,pub,h]

theorem resetAux {v} (s : Store (Scope v)) (j : Fin 24) (h : j∉([2,17,0,3]:List Reg)) :
    (reset v).proc.result s (bank v (aux v j))=s (bank v (aux v j)) := by
  apply (reset v).frame
  simp [reset,series,seq,assign,skip,pub] at *; tauto

theorem resetFrame {v w m A} (K : Kernel v) (params : Store v) (ops : RingCode A) (codec : TapeCodec A)
    (one : A) (bits : List Bool) (s : Store (Scope v))
    (f : Frame (w:=w) (m:=m) K params ops codec one bits (s ∘ bank v)) :
    Frame (w:=w) (m:=m) K params ops codec one bits ((reset v).proc.result s ∘ bank v) :=
  ⟨fun j hj=>(resetCore s (internal v j) (ip _ _)).trans (f.config j hj),(resetCore s _ ((publicPort v).injective.ne (by decide : (1:Reg)≠0))).trans f.args,
    (congrArg List.length (resetCore s _ ((publicPort v).injective.ne (by decide : (2:Reg)≠0)))).trans f.width,
    (resetCore s _ ((publicPort v).injective.ne (by decide : (3:Reg)≠0))).trans f.zero,
    (resetCore s _ ((publicPort v).injective.ne (by decide : (8:Reg)≠0))).trans f.unit,
    (congrArg List.length (resetCore s _ ((publicPort v).injective.ne (by decide : (10:Reg)≠0)))).trans f.modes⟩

theorem sweepAux {v} (K : Kernel v) (s : Store (Width v)) (j : Reg) (d : j∉PacketDigit.program.writes) (ne : j≠17) (nz : j≠3) :
    (PacketSweep.loop K).proc.result s (aux v j)=s (aux v j) := by
  apply (PacketSweep.loop K).frame
  simp [PacketSweep.loop,times,ne,protectedAux K j d nz]

end Ssc.D1.PacketCallback


