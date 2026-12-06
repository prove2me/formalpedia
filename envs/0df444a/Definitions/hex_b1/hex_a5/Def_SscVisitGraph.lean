-- Prove2me | Definitions.hex_b1.hex_a5.Def_SscVisitGraph
-- name    : SscVisitGraph
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:23:57.787569+00:00
-- url     : https://prove2.me/theorems/b1a5ae90-e6c5-5136-a55f-230c0c4a69f6
-- title:
--   Encoded graphs with valid vertex records
-- statement:
--   Relate a recursive directory and its leaf requests to the original entry machine.

import Definitions.hex_bc.hex_fd.Def_SscLeafRequestTape
import Definitions.hex_79.hex_cb.Def_SscReachableLeaf
import Definitions.hex_7f.hex_a9.Def_SscRootDirectory
import Definitions.hex_89.hex_5c.Def_SscRootParameters

namespace Ssc.D1.VisitGraph

open WordCode WordFunction

variable (I : Input) (entry : Entry I) {d k : ℕ} (w : Fin (d+1)→Bool) (mon : (wordPolynomial (R:=ℤ) w).Monic)

structure Description (k : ℕ) where
  graph : PortNetwork (integralTower (wordPolynomial w) (k+1))
  refs : (Fin graph.left ⊕ Fin graph.right)→VertexRecord I.left I.right d k
  ready : ∀i,(refs i).write.length≤VertexRecord.bitBudget I.s I.edges I.prec d k (I.left+I.right) ∧
    (refs i).ValidAt (GraphRows.root k I entry w mon).arity I.s (I.prec+64*I.edges*I.s) (graph.arity i) ∧
    ∀args,(refs i).value mon (fun p=>RingCode.bitVector (p:=p) w) (GraphRows.root k I entry w mon) args=graph.entryOf i args

variable {I entry w mon}

def directory (D : Description I entry w mon k) := BirthDirectory.directory D.graph D.refs
noncomputable def answer (D : Description I entry w mon k) (p : ℕ) :=
  (TapeCodec.block d k p).write (RingCode.encodeTower d k mon p (towerTransfer (residueHom p) (wordPolynomial w) (k+1) D.graph.value))

variable (I entry w mon)
noncomputable def original (k : ℕ) : Description I entry w mon k where
  graph := GraphRows.root k I entry w mon
  refs := RootFrame.refs I d k
  ready := by
    have bound : I.left+I.right+3≤VertexRecord.bitBudget I.s I.edges I.prec d k (I.left+I.right) := by
      dsimp only [VertexRecord.bitBudget]; omega
    intro i
    cases i with
    | inl v =>
      refine ⟨?_,rfl,fun _=>rfl⟩
      change (false::false::TapeCodec.natural.write v.val).length≤_
      simp only [List.length_cons,TapeCodec.natural_size]
      exact (show v.val+1+1+1≤I.left+I.right+3 by have hi : v.val<I.left := v.isLt; omega).trans bound
    | inr v =>
      refine ⟨?_,rfl,fun _=>rfl⟩
      change (false::true::TapeCodec.natural.write v.val).length≤_
      simp only [List.length_cons,TapeCodec.natural_size]
      exact (show v.val+1+1+1≤I.left+I.right+3 by have hi : v.val<I.right := v.isLt; omega).trans bound

theorem rootDirectory (k : ℕ) : directory (original I entry w mon k)=RootDirectory.original I := rfl

noncomputable def native (k B cutoff : ℕ) (raw value : List Bool) := raw.length≤B ∧
  ∃(D : Description I entry w mon k) (p : ℕ) (trail : List Bool),D.graph.edges≤cutoff ∧
    raw=LeafRequestTape.request (directory D) (p+1) trail ∧ value=answer D (p+1)

def ctx (k cutoff points : ℕ) (I : Input) {d : ℕ} (w : Fin (d+1)→Bool) : NodeStore.Parameters :=
  ⟨List.ofFn w,k+1,I.s,cutoff,points,I.prec,NativeStack.bodyBits (encode I)⟩

end Ssc.D1.VisitGraph


