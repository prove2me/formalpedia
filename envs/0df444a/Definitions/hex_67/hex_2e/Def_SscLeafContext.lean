-- Prove2me | Definitions.hex_67.hex_2e.Def_SscLeafContext
-- name    : SscLeafContext
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:16:12.391207+00:00
-- url     : https://prove2.me/theorems/672e93f8-8854-5a20-98c8-584c8601526f
-- title:
--   Leaf execution parameters
-- statement:
--   Specify the modulus, precision, coefficient buffers and original input needed during a leaf call.

import Definitions.hex_49.hex_28.Def_SscLeafSumMachine

namespace Ssc.D1.LeafSumMachine

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow LeafProduct CoefficientProgram WordPlan

set_option maxRecDepth 4096
attribute [local irreducible] CoefficientMachine.tower

def inputs : List (Fin 9) := [2,3,4,5,6,8]

structure Same (s t : Store LeafProduct.Size) : Prop where
  argument : ∀i∈inputs,t (data i)=s (data i)
  stream : t (extra 1)=s (extra 1)
  count : t (extra 2)=s (extra 2)
  one : t (reg 3)=s (reg 3)

theorem Same.trans {a b c : Store LeafProduct.Size} (x : Same a b) (y : Same b c) : Same a c :=
  ⟨fun i h=>(y.argument i h).trans (x.argument i h),y.stream.trans x.stream,y.count.trans x.count,y.one.trans x.one⟩

theorem resetInput (s : Store LeafProduct.Size) : Same s (reset.proc.result s) := by
  refine ⟨?_,resetFree s _ (by decide) (by decide) (by decide) (by decide),
    resetFree s _ (by decide) (by decide) (by decide) (by decide),resetFree s _ (by decide) (by decide) (by decide) (by decide)⟩
  intro i h
  have n0 : i≠0 := by rintro rfl; exact (by decide : (0:Fin 9)∉inputs) h
  have n1 : i≠1 := by rintro rfl; exact (by decide : (1:Fin 9)∉inputs) h
  exact resetFree s _ (vertex.injective.ne (VertexCall.arg.injective.ne n0)) (ve _ 0)
    (vertex.injective.ne (VertexCall.arg.injective.ne n1)) (va _ _)

theorem resetConfig {params : Store 139} {s : Store LeafProduct.Size} (h : Config params s) : Config params (reset.proc.result s) :=
  fun i hi=>(resetFree s _ (va _ _).symm (ae _ 0) (va _ _).symm (arithmetic.injective.ne (WordPlan.ip i 0))).trans (h i hi)

theorem productInput {s t : Store LeafProduct.Size} (p : Preserves s t) : Same s t := by
  refine ⟨?_,p.side 1 (by decide),p.side 2 (by decide),p.rings 3 (by decide) (by decide)⟩
  intro i hi
  exact p.input i (fun h=>(by decide : (0:Fin 9)∉inputs) (h ▸ hi)) (fun h=>(by decide : (7:Fin 9)∉inputs) (h ▸ hi))

theorem afterAdd (s : Store LeafProduct.Size) : Same s (collect.proc.result s) :=
  ⟨fun i _=>afterVertex s _,afterExtra s _,afterExtra s _,afterReg s _ (by decide)⟩

theorem afterAdvance (s : Store LeafProduct.Size) : Same s (advance.proc.result s) :=
  ⟨fun i _=>incVertex s _,incExtra s 1 (by decide),incExtra s 2 (by decide),incRing s _⟩

theorem advanceConfig {params : Store 139} {s : Store LeafProduct.Size} (h : Config params s) : Config params (advance.proc.result s) :=
  fun i hi=>(incRing s _).trans (h i hi)

structure Header {n d k} (I : D1.Input) (w : Fin (d+1)→Bool) (q : ℕ) (rows : List (Row n I.left I.right d k))
    (tail : List Bool) (s : Store LeafProduct.Size) : Prop where
  network : s (data 2)=NativeStack.bodyBits (encode I)
  modulus : s (data 3)=List.ofFn w
  order : (s (data 4)).length=k+1
  precision : (s (data 5)).length=q
  original : (s (data 6)).length=I.prec
  row : (s (data 8)).length=(d+1)*q
  stream : s (extra 1)=tape rows tail
  count : (s (extra 2)).length=rows.length
  unit : s (reg 3)=(TapeCodec.block d k q).write (RingCode.towerScalar (RingCode.bitVector (p:=q) w) 1)
  config : Config (CoefficientMachine.parameters d k q (RingCode.bitVector w)) s

theorem Header.copy {n d k q} {I : D1.Input} {w : Fin (d+1)→Bool} {rows : List (Row n I.left I.right d k)} {tail : List Bool}
    {s t : Store LeafProduct.Size} (h : Header I w q rows tail s) (save : Same s t)
    (cfg : Config (CoefficientMachine.parameters d k q (RingCode.bitVector w)) t) : Header I w q rows tail t :=
  ⟨(save.argument 2 (by decide)).trans h.network,(save.argument 3 (by decide)).trans h.modulus,
    (congrArg List.length (save.argument 4 (by decide))).trans h.order,(congrArg List.length (save.argument 5 (by decide))).trans h.precision,
    (congrArg List.length (save.argument 6 (by decide))).trans h.original,(congrArg List.length (save.argument 8 (by decide))).trans h.row,
    save.stream.trans h.stream,(congrArg List.length save.count).trans h.count,save.one.trans h.unit,cfg⟩

theorem Header.environment {n d k q} {I : D1.Input} {w : Fin (d+1)→Bool} {rows : List (Row n I.left I.right d k)} {tail : List Bool}
    {s : Store LeafProduct.Size} (h : Header I w q rows tail s) (x : Fin n→Bool) (bits : s (data 1)=List.ofFn x) :
    VertexCall.InputWords I w x k q (s ∘ vertex) := ⟨bits,h.network,h.modulus,h.order,h.precision,h.original,h.row⟩

theorem boundedSum (a d f : ℕ) : ∃ D : ℕ, ∀ B,2≤B → (LeafProduct.Size+3)*(B+1)+B^a+B^d+B^f+(B^d+3)*B+12≤B^D := by
  let X := Bound.size
  let C := Bound.const
  let cost := Bound.add (.add (.add (.add (.add (.mul (C (LeafProduct.Size+3)) (.add X (C 1))) (Bracket.powerOf X a))
    (Bracket.powerOf X d)) (Bracket.powerOf X f)) (.mul (.add (Bracket.powerOf X d) (C 3)) X)) (C 12)
  obtain ⟨D,h⟩ := cost.power
  exact ⟨D,fun B big=>by simpa only [cost,C,X,Bound.eval,Bracket.powerOfEval] using h B big⟩

end Ssc.D1.LeafSumMachine


