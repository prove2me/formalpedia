-- Prove2me | Definitions.hex_66.hex_0b.Def_SscRootDriver
-- name    : SscRootDriver
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:18:33.994144+00:00
-- url     : https://prove2.me/theorems/660be5d0-f315-5a3c-a73c-980c6484e651
-- title:
--   End-to-end original graph contraction
-- statement:
--   A fixed workflow prepares an original network, invokes the complete graph evaluator, and projects its answer back to the input ring.

import Definitions.hex_89.hex_5c.Def_SscRootParameters
import Definitions.hex_e4.hex_48.Def_SscRootOutput
import Definitions.hex_e1.hex_cb.Def_SscLeafMachine

namespace Ssc.D1.RootDriver

open WordCode WordCode.Block WordCode.Resources WordCode.WordProcedure StackCode StackCode.Workflow

set_option maxRecDepth 7000
set_option maxHeartbeats 1100000

abbrev Size := 74+LeafInstall.Size
def control : Fin 74 ↪ Fin Size := Fin.castAddEmb _
def inner : Fin LeafInstall.Size ↪ Fin Size := Fin.natAddEmb 74
def publicPort := (visible 8 66).trans control
def projection := ((Fin.castAddEmb 55 : Fin 11 ↪ Fin 66).trans (scratch 8 66)).trans control
def port := LeafInstall.outer.trans inner

theorem separate (i : Fin 74) (j : Fin LeafInstall.Size) : control i≠inner j := by
  intro h; have e := congrArg Fin.val h; change i.val=74+j.val at e; have := i.isLt; omega

def inputs : List (Fin 32 × Fin 8) := [(0,1),(8,2),(9,4),(10,3),(11,3),(30,0)]
def pass := Wiring.program port publicPort inputs
def prepare (C : ℕ) := seq (Allocation.place control (RootParameters.prepare C).code) pass

theorem openPoly (C : ℕ) : Poly (prepare C) :=
  poly_seq (Allocation.polynomial _ (RootParameters.prepare C).polynomial) (Wiring.poly ..)

structure Prepared (C : ℕ) (I : Input) (s : Store Size) : Prop where
  caller : RootParameters.Values C I (s ∘ publicPort)
  raw : s (port 0)=RootFrame.rootWord I
  modulus : s (port 8)=RootParameters.selected C I.s
  order : (s (port 9)).length=I.ell
  precision : (s (port 10)).length=I.prec
  baseline : (s (port 11)).length=I.prec
  original : s (port 30)=NativeStack.bodyBits (encode I)

attribute [local irreducible] RootParameters.prepare

theorem prepared (C : ℕ) (I : Input) (s : Store Size) (raw : s 0=(encode I).flatMap symbolBits) :
    Prepared C I ((prepare C).proc.result s) := by
  let cmd := RootParameters.prepare C
  let a := (Allocation.place control cmd.code).proc.result s
  let t := pass.proc.result a
  have executed : a ∘ publicPort=cmd.eval ((s ∘ control) ∘ visible 8 66) := by
    funext i
    change Allocation.overlay control s (cmd.code.proc.result (s ∘ control)) (control (visible 8 66 i))=_
    rw [Allocation.atPort]
    exact congrFun (cmd.result (s ∘ control)) i
  have h : RootParameters.Values C I (a ∘ publicPort) := executed ▸ RootParameters.values C I _ raw
  have apart (i : Fin 32) (j : Fin 8) : port i≠publicPort j := (separate (visible 8 66 j) (LeafInstall.outer i)).symm
  have keep : t ∘ publicPort=a ∘ publicPort := funext (fun j=>Wiring.away port publicPort inputs _ (fun i=>apart i j) a)
  have wire {i : Fin 32} {j : Fin 8} (read : Wiring.lookup i inputs=some j) : t (port i)=a (publicPort j) :=
    Wiring.routed port publicPort apart inputs a read
  change Prepared C I t
  refine ⟨keep ▸ h,(wire (i:=0) (j:=1) rfl).trans h.frame,(wire (i:=8) (j:=2) rfl).trans h.modulus,
    (congrArg List.length (wire (i:=9) (j:=4) rfl)).trans h.order,
    (congrArg List.length (wire (i:=10) (j:=3) rfl)).trans h.precision,
    (congrArg List.length (wire (i:=11) (j:=3) rfl)).trans h.precision,(wire (i:=30) (j:=0) rfl).trans h.source⟩

def returnSrc : Fin 4→Fin Size := ![port 31,publicPort 5,publicPort 3,publicPort 4]
def outputs : List (Fin 11×Fin 4) := [(0,0),(1,1),(2,2),(3,2),(4,3)]
def route := Wiring.program projection returnSrc outputs
def finish : Block Size := series [route,Allocation.place projection Repack.program,assign 0 (projection 5)]
theorem closePoly : Poly finish := poly_seq (Wiring.poly ..) (poly_seq (Allocation.polynomial _ Repack.polynomial) (poly_seq (assign_poly _ _) poly_skip))

theorem finished {C d k} (I : Input) (w : Fin (d+1)→Bool) (modulus : RootParameters.selected C I.s=List.ofFn w)
    (len : I.ell=k+1) (s : Store Size) (o : Store LeafInstall.Size) (a : SampleBlock d k I.prec) (h : Prepared C I s)
    (value : o (LeafInstall.outer 31)=(TapeCodec.block d k I.prec).write a) :
    finish.proc.result (Allocation.overlay inner s o) 0=RootOutput.bits a := by
  let x := Allocation.overlay inner s o
  let y := route.proc.result x
  let z := y ∘ projection
  have apart (i : Fin 11) (j : Fin 4) : projection i≠returnSrc j := by
    fin_cases j
    · exact separate _ _
    all_goals exact (fun eq=>WordProcedure.separate _ _ (control.injective eq).symm)
  have wire (i : Fin 11) (j : Fin 4) (pin : Wiring.lookup i outputs=some j) : z i=x (returnSrc j) :=
    Wiring.routed projection returnSrc apart outputs x pin
  have keep (j : Fin 8) : x (publicPort j)=s (publicPort j) := Allocation.away inner s o _ (fun ⟨i,eq⟩=>separate _ i eq.symm)
  have result : z 0=(TapeCodec.block d k I.prec).write a++[] := by
    rw [List.append_nil,wire 0 0 rfl]
    exact (Allocation.atPort inner s o (LeafInstall.outer 31)).trans value
  have stride : (z 1).length=(d+1)*I.prec := by
    rw [wire 1 1 rfl]; change (x (publicPort 5)).length=_; rw [keep]
    have eq := h.caller.width
    simp only [modulus,List.length_ofFn,Function.comp_apply] at eq; exact eq
  have prec (i : Fin 11) (pin : Wiring.lookup i outputs=some 2) : (z i).length=I.prec := by
    rw [wire i 2 pin]; change (x (publicPort 3)).length=_; rw [keep]; exact h.caller.precision
  have order : (z 4).length=k+1 := by
    rw [wire 4 3 rfl]; change (x (publicPort 4)).length=_; rw [keep]; exact h.caller.order.trans len
  have env := RootOutput.extract a z [] result stride (prec 2 rfl) (prec 3 rfl) order
  let projected := (Allocation.place projection Repack.program).proc.result y
  change Function.update projected (0:Fin Size) (projected (projection 5)) 0=_
  rw [Function.update_self]
  exact (Allocation.atPort projection y (Repack.program.proc.result z) 5).trans env.2

def run (C : ℕ) {q} (M : Machine q) := window inner (prepare C) (LeafMachine.routine M) finish

end Ssc.D1.RootDriver


