-- Prove2me | Definitions.hex_49.hex_28.Def_SscLeafSumMachine
-- name    : SscLeafSumMachine
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:15:27.882307+00:00
-- url     : https://prove2.me/theorems/49284725-4b47-5fc5-8d0c-a289297db8e6
-- title:
--   Assignment summation
-- statement:
--   Accumulate streamed vertex products using the coefficient kernel and a binary assignment counter.

import Definitions.hex_eb.hex_04.Def_SscLeafLedger
import Definitions.hex_42.hex_09.Def_SscWorkflowAssignment

namespace Ssc.D1.LeafSumMachine

set_option maxRecDepth 4096
attribute [local irreducible] CoefficientMachine.tower

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow LeafProduct WordRing WordPlan CoefficientProgram

def counterSlots : WordVisit.Slots LeafProduct.Size :=
  (⟨![3,4,5,6],by decide⟩ : Fin 4 ↪ Fin 8).trans extra

def reset : Block LeafProduct.Size := series [assign (data 0) (extra 1),assign counter (extra 2),
  assign (data 1) (extra 3),assign (reg 0) (reg 3)]
def plus := WordPlan.call K (.ring .add 4 4 0)
def collect := Allocation.place arithmetic plus
def term {q} (M : Machine q) := Bracket.routine reset (LeafProduct.program M) collect
def routine {q} (M : Machine q) := Assignment.routine counterSlots (term M)

theorem resetPoly : Poly reset := series_poly _ (by intro x h; simp at h; rcases h with rfl|rfl|rfl|rfl <;> exact assign_poly _ _)
theorem resetStable : Stable reset := series_stable _ (by intro x h; simp at h; rcases h with rfl|rfl|rfl|rfl <;> exact assign_stable _ _)
theorem plusPoly : Poly collect := Allocation.polynomial _ (WordPlan.callPoly K _)
theorem plusStable : Stable collect := Allocation.growth _ (KernelIterations.ringStable K .add 4 4 0)

theorem sources (s : Store LeafProduct.Size) :
    let a := reset.proc.result s
    a (data 0)=s (extra 1) ∧ a counter=s (extra 2) ∧ a (data 1)=s (extra 3) ∧ a (reg 0)=s (reg 3) := by
  simp (disch := decide) [reset,series,seq,assign,skip,Function.update_apply]

theorem resetFree (s : Store LeafProduct.Size) (j : Fin LeafProduct.Size)
    (a : j≠data 0) (b : j≠counter) (c : j≠data 1) (d : j≠reg 0) : reset.proc.result s j=s j :=
  reset.frame j (by simp [reset,series,seq,skip,assign,a,b,c,d]) s

theorem addAt {A} (params : Store 139) (ops : RingCode A) (c : TapeCodec A) (valid : Implements K params ops c.write)
    (s : Store LeafProduct.Size) (sum prod : A) (conf : Config params s) (lhs : s (reg 4)=c.write sum) (rhs : s (reg 0)=c.write prod) :
    let t := collect.proc.result s
    Config params t ∧ t (reg 4)=c.write (ops.add sum prod) := by
  let small := s ∘ arithmetic
  let vis := small ∘ publicPort 139
  have frame : Represents K params small vis := ⟨fun _=>rfl,conf⟩
  have run := WordPlan.runOne K params ops c.write valid frame (One.ring sum prod .add 4 4 0 lhs rhs)
  have at_ (i : Fin 171) : collect.proc.result s (arithmetic i)=plus.proc.result small i := Allocation.atPort arithmetic s _ i
  have val : plus.proc.result small (publicPort 139 4)=c.write (ops.add sum prod) := (run.visible 4).trans (Function.update_self ..)
  exact ⟨fun i h=>(at_ (internal 139 i)).trans (run.settings i h),(at_ (publicPort 139 4)).trans val⟩

theorem afterVertex (s : Store LeafProduct.Size) (i : Fin VertexCall.Size) : collect.proc.result s (vertex i)=s (vertex i) :=
  Allocation.away arithmetic s (plus.proc.result (s ∘ arithmetic)) _ (by rintro ⟨j,h⟩; exact va i j h.symm)

theorem afterExtra (s : Store LeafProduct.Size) (i : Fin 8) : collect.proc.result s (extra i)=s (extra i) :=
  Allocation.away arithmetic s (plus.proc.result (s ∘ arithmetic)) _ (by rintro ⟨j,h⟩; exact ae j i h)

theorem afterReg (s : Store LeafProduct.Size) (i : Reg) (keep : i≠4) :
    collect.proc.result s (reg i)=s (reg i) :=
  (Allocation.atPort arithmetic s (plus.proc.result (s ∘ arithmetic)) (publicPort 139 i)).trans
    (plus.frame _ (fun bad=>keep ((callWrites K (.ring .add 4 4 0) i).mp bad)) (s ∘ arithmetic))

def advance := Assignment.advance counterSlots

theorem afterInc (s : Store LeafProduct.Size) (i : Fin LeafProduct.Size) (h : ¬∃j,counterSlots j=i) :
    advance.proc.result s i=s i := Allocation.away counterSlots s (WordCounter.program.proc.result (s ∘ counterSlots)) _ h

theorem incVertex (s : Store LeafProduct.Size) (i : Fin VertexCall.Size) : advance.proc.result s (vertex i)=s (vertex i) :=
  afterInc s _ (by rintro ⟨j,e⟩; exact ve i _ e.symm)

theorem incRing (s : Store LeafProduct.Size) (i : Fin 171) : advance.proc.result s (arithmetic i)=s (arithmetic i) :=
  afterInc s _ (by rintro ⟨j,e⟩; exact ae i _ e.symm)

set_option maxRecDepth 4096 in
theorem incExtra (s : Store LeafProduct.Size) (i : Fin 8) (h : i∈([1,2]:List (Fin 8))) :
    advance.proc.result s (extra i)=s (extra i) := by
  apply afterInc
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> decide

def assignment (n j : ℕ) (i : Fin n) := j.testBit i.val

theorem assignmentWord (n j : ℕ) : List.ofFn (assignment n j)=ChunkChoice.digits n j := by simp [assignment,List.ofFn_eq_map,ChunkChoice.digits]

noncomputable def total {n d k} (I : D1.Input) (entry : Entry I) (word : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) word).Monic)
    (q : ℕ) (rows : List (Row n I.left I.right d k)) (j : ℕ) :=
  let ops := RingCode.tower (t:=k) q (RingCode.bitVector (p:=q) word)
  let one := RingCode.towerScalar (t:=k) (RingCode.bitVector (p:=q) word) 1
  rows.foldl (fun z r=>ops.mul z (factor I entry word mon q (assignment n j) r)) one

noncomputable def prefixSum {n d k} (I : D1.Input) (entry : Entry I) (word : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) word).Monic)
    (q : ℕ) (rows : List (Row n I.left I.right d k)) : ℕ→SampleBlock d k q
  | 0 => (RingCode.tower (t:=k) q (RingCode.bitVector (p:=q) word)).zero
  | j+1 => (RingCode.tower (t:=k) q (RingCode.bitVector (p:=q) word)).add (prefixSum I entry word mon q rows j) (total I entry word mon q rows j)

end Ssc.D1.LeafSumMachine


