-- Prove2me | Definitions.hex_66.hex_49.Def_SscLeafProduct
-- name    : SscLeafProduct
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:13:15.136763+00:00
-- url     : https://prove2.me/theorems/66493981-5f88-5ed1-aa0d-698cf9e94dc3
-- title:
--   Serialized vertex product
-- statement:
--   Visit the vertex records in port order and multiply their values for a fixed assignment.

import Definitions.hex_db.hex_8f.Def_SscVertexContracts
import Definitions.hex_f0.hex_5b.Def_SscKernelIterations
import Definitions.hex_d3.hex_6d.Def_SscNativeStream
import Definitions.hex_11.hex_f2.Def_SscWorkflowPlacedThen

namespace Ssc.D1.LeafProduct

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow WordRing WordPlan CoefficientProgram
open OAI.Algorithms.SubexponentialSAT

abbrev Size := (VertexCall.Size+171)+8
def middle : Fin (VertexCall.Size+171) ↪ Fin Size := Fin.castAddEmb 8
def vertex : Fin VertexCall.Size ↪ Fin Size := (Fin.castAddEmb 171).trans middle
def arithmetic : Fin 171 ↪ Fin Size := (Fin.natAddEmb VertexCall.Size).trans middle
def extra : Fin 8 ↪ Fin Size := Fin.natAddEmb (VertexCall.Size+171)
def counter := extra 0
def data (j : Fin 9) := vertex (VertexCall.arg j)
def reg (j : Reg) := arithmetic (publicPort 139 j)
def K := CoefficientMachine.tower

@[simp] theorem va (i : Fin VertexCall.Size) (j : Fin 171) : vertex i≠arithmetic j := by
  intro h; have a := congrArg Fin.val h; change i.val=VertexCall.Size+j.val at a; have := i.isLt; omega
@[simp] theorem ve (i : Fin VertexCall.Size) (j : Fin 8) : vertex i≠extra j := by
  intro h; have a := congrArg Fin.val h; change i.val=VertexCall.Size+171+j.val at a; have := i.isLt; omega
@[simp] theorem ae (i : Fin 171) (j : Fin 8) : arithmetic i≠extra j := by
  intro h; have a := congrArg Fin.val h; change VertexCall.Size+i.val=VertexCall.Size+171+j.val at a; have := i.isLt; omega

def loadFactor := assign (reg 1) (data 7)
def multiply := WordPlan.call K (.ring .mul 0 0 1)
def consume := seq (Allocation.place arithmetic multiply) (Block.tail counter)
def finish := seq loadFactor consume
def body {s} (M : Machine s) := placedThen vertex (VertexCall.routine M) finish
def program {s} (M : Machine s) := Stream.routine counter (body M)

theorem finishPoly : Poly finish := poly_seq (assign_poly _ _) (poly_seq
  (Allocation.polynomial _ (WordPlan.callPoly K _)) (tail_poly _))

theorem finishStable : Stable finish := growth_seq (assign_stable _ _) (growth_seq
  (Allocation.growth _ (KernelIterations.ringStable K .mul 0 0 1)) (tail_stable _))

attribute [local irreducible] CoefficientMachine.tower

private theorem loaded (s : Store Size) (i : Fin Size) (h : i≠reg 1) : loadFactor.proc.result s i=s i :=
  (assign (reg 1) (data 7)).frame i (by simp only [assign,Finset.mem_singleton]; exact h) s

private theorem counted (s : Store Size) (i : Fin Size) (h : i≠counter) : (Block.tail counter).proc.result s i=s i :=
  (Block.tail counter).frame i (by simp only [Block.tail,Finset.mem_singleton]; exact h) s

set_option maxRecDepth 4096 in
theorem rest {s : Store Size} (j : Fin VertexCall.Size) : finish.proc.result s (vertex j)=s (vertex j) := by
  let a := loadFactor.proc.result s
  let b := (Allocation.place arithmetic multiply).proc.result a
  have one : a (vertex j)=s (vertex j) := loaded s _ (va j (publicPort 139 1))
  exact (counted b _ (ve j 0)).trans
    ((Allocation.away arithmetic a (multiply.proc.result (a ∘ arithmetic)) _ (by rintro ⟨i,h⟩; exact va j i h.symm)).trans one)

theorem count (s : Store Size) : finish.proc.result s counter=(s counter).tail := by
  let a := loadFactor.proc.result s
  let b := (Allocation.place arithmetic multiply).proc.result a
  have first : a counter=s counter := loaded s counter (ae (publicPort 139 1) 0).symm
  have second : b counter=a counter := Allocation.away arithmetic a (multiply.proc.result (a ∘ arithmetic)) counter (by rintro ⟨i,h⟩; exact ae i 0 h)
  change Function.update b counter (b counter).tail counter=_
  rw [Function.update_self,second,first]

def Config (params : Store 139) (s : Store Size) := Agrees K.settings (s ∘ arithmetic ∘ internal 139) params

theorem calculated {A} (params : Store 139) (ops : RingCode A) (c : TapeCodec A) (valid : Implements K params ops c.write)
    (s : Store Size) (a b : A) (conf : Config params s) (lhs : s (reg 0)=c.write a) (rhs : s (data 7)=c.write b) :
    let t := finish.proc.result s
    Config params t ∧ t (reg 0)=c.write (ops.mul a b) := by
  let u := loadFactor.proc.result s
  let v := u ∘ arithmetic
  let p := multiply.proc.result v
  let y := (Allocation.place arithmetic multiply).proc.result u
  let vis := v ∘ publicPort 139
  have copy : u (reg 1)=s (data 7) := PacketTerm.copyValue (reg 1) (data 7) s
  have left : vis 0=c.write a := (loaded s (reg 0) (by decide)).trans lhs
  have right : vis 1=c.write b := copy.trans rhs
  have cfg (i : Fin 139) (hi : i∈K.settings) : v (internal 139 i)=params i :=
    (loaded s (arithmetic (internal 139 i)) (arithmetic.injective.ne (WordPlan.ip i 1))).trans (conf i hi)
  have frame : Represents K params v vis := ⟨fun _=>rfl,cfg⟩
  have actual := WordPlan.runOne K params ops c.write valid frame (One.ring a b .mul 0 0 1 left right)
  have end_ (i : Fin 171) : finish.proc.result s (arithmetic i)=p i :=
    (counted y _ (ae i 0)).trans (Allocation.atPort arithmetic u p i)
  have output : p (publicPort 139 0)=c.write (ops.mul a b) := (actual.visible 0).trans (Function.update_self ..)
  exact ⟨fun i hi=>(end_ (internal 139 i)).trans (actual.settings i hi),(end_ (publicPort 139 0)).trans output⟩

abbrev Row (n l r d k : ℕ) := List (Fin n)×VertexRecord l r d k
def tape {n l r d k} (rows : List (Row n l r d k)) (tail : List Bool) :=
  rows.flatMap (fun row=>row.2.withPorts row.1)++tail

@[simp] theorem tapeNil {n l r d k} (tail : List Bool) : tape ([]:List (Row n l r d k)) tail=tail := rfl
theorem tapeCons {n l r d k} (x : Row n l r d k) (xs) (tail) :
    tape (x::xs) tail=x.2.withPorts x.1++tape xs tail := by simp [tape,List.append_assoc]

noncomputable def factor {n d k} (I : D1.Input) (entry : Entry I) (word : Fin (d+1)→Bool)
    (mon : (wordPolynomial (R:=ℤ) word).Monic) (q : ℕ) (x : Fin n→Bool) (r : Row n I.left I.right d k) :=
  RingCode.encodeTower d k mon q (towerTransfer (residueHom q) (wordPolynomial word) (k+1)
    (VertexCall.value I entry word mon r.2 (r.1.map x)))

end Ssc.D1.LeafProduct


