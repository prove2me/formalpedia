-- Prove2me | Definitions.hex_fd.hex_3d.Def_SscHamExternal
-- name    : SscHamExternal
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:39:08.272882+00:00
-- url     : https://prove2.me/theorems/fd3d8c1a-6582-55c5-897b-233c1577487e
-- title:
--   Reading the original directed graph
-- statement:
--   Decode the adjacency matrix and construct the endpoint masks of its canonically numbered arcs.

import Definitions.hex_10.hex_97.Def_SscHamStream
import Definitions.hex_7a.hex_63.Def_SscMatrixTape
import Definitions.hex_18.hex_52.Def_SscArcLabels
import Mathlib.Logic.Equiv.Fin.Basic

namespace Ssc.HamExternal

open D1 WordCode WordFunction SetMask TapeTask CoverQueryTask CoverTests HamCuts

def src (n : ℕ) (i : Fin (n*n)) : Fin n := (finProdFinEquiv.symm i).1
def dst (n : ℕ) (i : Fin (n*n)) : Fin n := (finProdFinEquiv.symm i).2
def labels {n : ℕ} (E : Arcs n) := E.map finProdFinEquiv.toEmbedding

theorem graph {n : ℕ} (E : Arcs n) : graphOf (src n) (dst n) (labels E)=E := by
  ext e
  simp only [graphOf,labels,Finset.mem_image,Finset.mem_map]
  constructor
  · rintro ⟨j,⟨v,inE,hv⟩,eq⟩
    subst j
    change ((finProdFinEquiv.symm (finProdFinEquiv v)).1,(finProdFinEquiv.symm (finProdFinEquiv v)).2)=e at eq
    have eqV : v=e := by simpa only [Equiv.symm_apply_apply,Prod.mk.eta] using eq
    exact eqV ▸ inE
  · intro h
    refine ⟨finProdFinEquiv e,⟨e,h,rfl⟩,?_⟩
    simp only [src,dst,Equiv.symm_apply_apply]

def endpointMatrix (n : ℕ) (to_ : Bool) := arrayWords (n*n) (fun j=>make n (fun u=>decide (u=if to_ then j%n else j/n)))
def edgeMask (n : ℕ) (data : List Bool) := make (n*n) (fun i=>atBit data (2*i))
def ctx (n : ℕ) (mask : List Bool) := rawWords (natWord n) (natWord (n*n)) (rawWords (endpointMatrix n false) (endpointMatrix n true) mask)
def external (w : List Bool) := ctx (MatrixTape.field w) (edgeMask (MatrixTape.field w) (MatrixTape.tail w))

variable {b : ℕ} {n : Store b→ℕ} {v : Store b→List Bool}
noncomputable def matrixCode (N : Number n) (to_ : Bool) : Routine (fun x=>endpointMatrix (n x) to_) := by
  let j := headIndex b
  let u := headIndex (b+1)
  let index : Number (fun s : Store (b+1)=>if to_ then (s 0).length%n (Fin.tail s) else (s 0).length/n (Fin.tail s)) := by
    cases to_
    · exact quotient j (lift N)
    · exact remainder j (lift N)
  cases to_ <;>
    apply (writeArray (tab (eqTest u (lift index)) (lift N)) (times N N)).convert <;>
    intro x <;> simp only [endpointMatrix,index,Fin.tail_cons,Fin.cons_zero,lengthNat,Bool.false_eq_true,if_false,if_true]
noncomputable def maskCode (N : Number n) (V : Routine v) : Routine (fun x=>edgeMask (n x) (v x)) := by
  apply (tab (get (lift V) (times (constant 2) (headIndex b))) (times N N)).convert
  intro s;simp only [edgeMask,Fin.tail_cons,Fin.cons_zero,lengthNat]
noncomputable def ctxCode (N : Number n) (V : Routine v) : Routine (fun x=>ctx (n x) (v x)) :=
  triple N (times N N) (triple (matrixCode N false) (matrixCode N true) V)
noncomputable def externalCode (V : Routine v) : Routine (fun x=>external (v x)) :=
  let n := MatrixTape.first V
  ctxCode n (maskCode n (MatrixTape.rest V))

theorem matrices (n : ℕ) (to_ : Bool) : endpointMatrix n to_=CoverMasks.matrix (fun j=>{(if to_ then dst n else src n) j}) := by
  apply arrayEq
  intro j
  apply same
  intro u
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Finset.mem_singleton]
  cases to_
  · change u.val=(src n j).val ↔ u=src n j; exact Fin.val_inj
  · change u.val=(dst n j).val ↔ u=dst n j; exact Fin.val_inj

theorem tape {n : ℕ} (E : Arcs n) :
    external ((encodeDigraph E).flatMap symbolBits)=HamMasks.context (src n) (dst n) (labels E) := by
  rw [external,MatrixTape.headerArcs,MatrixTape.readField,MatrixTape.readTail]
  have written : edgeMask n (MatrixTape.cells (fun i j=>decide ((i,j)∈E)))=write (labels E) := by
    apply same
    intro i
    have idx : (src n i).val*n+(dst n i).val=i.val := by
      change i.val/n*n+i.val%n=i.val
      rw [Nat.mul_comm,Nat.div_add_mod]
    rw [←idx,MatrixTape.location]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro h; exact Finset.mem_map.mpr ⟨(src n i,dst n i),h,finProdFinEquiv.apply_symm_apply i⟩
    · intro h;obtain ⟨p,hp,ep⟩ := Finset.mem_map.mp h
      have eq : finProdFinEquiv.symm i=p := by rw [←ep];exact finProdFinEquiv.symm_apply_apply _
      change ((finProdFinEquiv.symm i).1,(finProdFinEquiv.symm i).2)∈E
      rw [eq]; exact hp
  rw [ctx,written,matrices,matrices]
  rfl

end Ssc.HamExternal


