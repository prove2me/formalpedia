-- Prove2me | Definitions.hex_eb.hex_04.Def_SscLeafLedger
-- name    : SscLeafLedger
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:14:20.43075+00:00
-- url     : https://prove2.me/theorems/eb0483d4-02da-5e7a-b261-fa41cdfa329f
-- title:
--   Bounds on a vertex product
-- statement:
--   Bound the vertex stream and partial products independently of the number of iterations.

import Definitions.hex_66.hex_49.Def_SscLeafProduct

namespace Ssc.D1.LeafProduct

open WordCode WordCode.Block WordCode.Resources StackCode StackCode.Workflow WordRing WordPlan CoefficientProgram

set_option maxRecDepth 8192
attribute [local irreducible] CoefficientMachine.tower

structure Preserves (s t : Store Size) : Prop where
  input : ∀i,i≠0 → i≠7 → t (data i)=s (data i)
  rings : ∀i,i≠0 → i≠1 → t (reg i)=s (reg i)
  side : ∀i,i≠0 → t (extra i)=s (extra i)

theorem Preserves.refl (s : Store Size) : Preserves s s := ⟨fun _ _ _=>rfl,fun _ _ _=>rfl,fun _ _=>rfl⟩

theorem Preserves.trans {s t u : Store Size} (a : Preserves s t) (b : Preserves t u) : Preserves s u :=
  ⟨fun i j k=>(b.input i j k).trans (a.input i j k),fun i j k=>(b.rings i j k).trans (a.rings i j k),
    fun i j=>(b.side i j).trans (a.side i j)⟩

theorem Preserves.env {d n k q} {I : D1.Input} {w : Fin (d+1)→Bool} {x : Fin n→Bool} {s t : Store Size}
    (a : Preserves s t) (h : VertexCall.InputWords I w x k q (s ∘ vertex)) : VertexCall.InputWords I w x k q (t ∘ vertex) :=
  ⟨(a.input 1 (by decide) (by decide)).trans h.assignment,(a.input 2 (by decide) (by decide)).trans h.network,
   (a.input 3 (by decide) (by decide)).trans h.modulus,(congrArg List.length (a.input 4 (by decide) (by decide))).trans h.truncation,
   (congrArg List.length (a.input 5 (by decide) (by decide))).trans h.current,
   (congrArg List.length (a.input 6 (by decide) (by decide))).trans h.source,
   (congrArg List.length (a.input 8 (by decide) (by decide))).trans h.row⟩

theorem overlayFits {v V B} (e : Fin v ↪ Fin V) (s : Store V) (t : Store v) (a : Fits s B) (b : Fits t B) :
    Fits (Allocation.overlay e s t) B := by
  intro j; by_cases image : ∃i,e i=j
  · obtain ⟨i,rfl⟩ := image; rw [Allocation.atPort]; exact b i
  · rw [Allocation.away e s t j image]; exact a j

theorem ringBefore (s : Store Size) (t : Store VertexCall.Size) (i : Fin 171) :
    Allocation.overlay vertex s t (arithmetic i)=s (arithmetic i) :=
  Allocation.away vertex s t _ (by rintro ⟨j,e⟩; exact va j i e)

theorem extraBefore (s : Store Size) (t : Store VertexCall.Size) (i : Fin 8) :
    Allocation.overlay vertex s t (extra i)=s (extra i) :=
  Allocation.away vertex s t _ (by rintro ⟨j,e⟩; exact ve j i e)

theorem intactRing (s : Store Size) (j : Reg) (j0 : j≠0) (j1 : j≠1) : finish.proc.result s (reg j)=s (reg j) := by
  let a := loadFactor.proc.result s
  let b := (Allocation.place arithmetic multiply).proc.result a
  have first : a (reg j)=s (reg j) := (assign (reg 1) (data 7)).frame _ (by
    simp only [assign,Finset.mem_singleton]; exact arithmetic.injective.ne ((publicPort 139).injective.ne j1)) s
  have untouched : publicPort 139 j∉multiply.writes := fun h=>j0 ((callWrites K (.ring .mul 0 0 1) j).mp h)
  have same : b (reg j)=a (reg j) := (Allocation.atPort arithmetic a (multiply.proc.result (a ∘ arithmetic)) (publicPort 139 j)).trans
    (multiply.frame _ untouched (a ∘ arithmetic))
  exact ((Block.tail counter).frame _ (by simp only [Block.tail,Finset.mem_singleton]; exact ae _ 0) b).trans (same.trans first)

theorem intactExtra (s : Store Size) (j : Fin 8) (j0 : j≠0) : finish.proc.result s (extra j)=s (extra j) := by
  let a := loadFactor.proc.result s
  let b := (Allocation.place arithmetic multiply).proc.result a
  have first : a (extra j)=s (extra j) := (assign (reg 1) (data 7)).frame _ (by simp only [assign,Finset.mem_singleton]; exact (ae _ j).symm) s
  have same : b (extra j)=a (extra j) := Allocation.away arithmetic a (multiply.proc.result (a ∘ arithmetic)) (extra j)
    (by rintro ⟨i,e⟩; exact ae i j e)
  exact ((Block.tail counter).frame _ (by simp only [Block.tail,Finset.mem_singleton]; exact extra.injective.ne j0) b).trans (same.trans first)

theorem saved {s : Store Size} {o : Store VertexCall.Size} {tail value : List Bool} (post : VertexCall.Output (s ∘ vertex) o tail value) :
    Preserves s (finish.proc.result (Allocation.overlay vertex s o)) := by
  let z := Allocation.overlay vertex s o
  exact ⟨fun i a b=>(rest (s:=z) (VertexCall.arg i)).trans ((Allocation.atPort vertex s o _).trans (post.frame i a b)),
    fun i a b=>(intactRing z i a b).trans (ringBefore s o _),fun i a=>(intactExtra z i a).trans (extraBefore s o i)⟩

theorem width (d k q : ℕ) (a : SampleBlock d k q) : ((TapeCodec.block d k q).write a).length=(k+1)*((d+1)*q) :=
  Pointwise.length _ (Pointwise.length _ (fun z : ZMod (2^q)=>by change ((TapeCodec.residue q).write z).length=q; simp [TapeCodec.residue])) a

end Ssc.D1.LeafProduct


