-- Prove2me | solution 1 for ssc_d1_machine_original_value
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:35.520726+00:00
-- url     : https://prove2.me/submissions/fb7aabfe-f5da-4a2d-ab58-5093536c2ba9

import Definitions.hex_c4.hex_a0.Def_SscOriginalValue
import Theorems.hex_f7.hex_f7.Thm_ssc_d1_machine_original_entry
import Theorems.hex_fd.hex_57.Thm_ssc_d1_machine_original_repack

open Ssc Ssc.D1 Ssc.WordCode Ssc.WordCode.Resources Ssc.StackCode Ssc.StackCode.Workflow
open OAI.Algorithms.SubexponentialSAT

/-- The complete original-vertex branch of a leaf: select incident bits, run the supplied
entry TM and convert its answer to an encoded coefficient array at the recursive precision. -/
theorem solution {states : ℕ} (M : Machine states) : ∃ D E : ℕ,
    ∀ {f : Polynomial ℤ} (mon : f.Monic) {n d k q A b : ℕ} (I : Input) (entry : Entry I)
    (eval : Evaluates M A b I entry) (v : Vertex I) (port : List (Fin n)) (x : Fin n→Bool)
    (tail : List Bool) (s : Store 32) (B : ℕ),
    let size := I.s+(encode I).length+2
    let localSpace := 19*(B^D+B+1)+B^D+8*size^b+12
    let workspace := 35*(B+1)+localSpace+2
    let budget := workspace^E
    let val := entry v (port.map x)
    let frozen := freezeEntry mon (k+1) I.prec (intoTower (integralModulus f (ZMod (2^I.prec))) (k+1) val)
    f.natDegree=d+1 → 0<I.prec → I.ell=k+1 → 2≤B → Fits s B → port.length=(ports I v).length →
    s 0=VertexRecord.withPorts port (OriginalFetch.tag I d k v)++tail →
    s 1=NativeStack.bodyBits (encode I) → s 11=List.ofFn x →
    (s 16).length=I.prec → (s 17).length=q → (s 18).length=(d+1)*q → (s 19).length=k+1 →
    ∃ (vtime steps : ℕ) (out : Store 32),
      (vtime:ℝ)≤(size:ℝ)^b*(2:ℝ)^((A:ℝ)*(I.s:ℝ)^(9/10:ℝ)) ∧
      steps≤B^D+4*vtime+7*size^b+budget+16 ∧
      (OriginalValue.routine M).Returns (workspace+budget+1) (ListRegisterProgram.wordStore s) steps (ListRegisterProgram.wordStore out) ∧
      out 0=tail ∧ out 1=s 1 ∧ out 11=s 11 ∧ out 20=(TapeCodec.block d k q).write
        (RingCode.encodeTower d k mon q (towerTransfer (residueHom q) f (k+1) frozen)) := by
  obtain ⟨D,fetch⟩ := ssc_d1_machine_original_entry M
  obtain ⟨p,cost⟩ := OriginalValue.poly
  obtain ⟨E,hE⟩ := p.power
  refine ⟨D,E,?_⟩
  intro f mon n d k q A b I entry eval v port x tail s B
  dsimp only
  intro dim positive ell enough fits arity raw net assignment old new_ ambient count
  let size := I.s+(encode I).length+2
  let localSpace := 19*(B^D+B+1)+B^D+8*size^b+12
  let workspace := 35*(B+1)+localSpace+2
  let budget := workspace^E
  let small := s ∘ OriginalValue.caller
  have fit : Fits small B := fun j=>fits _
  obtain ⟨tv,u,o,ht,hu,returned,remaining,network,assn,coeff⟩ :=
    fetch I entry eval v port x tail small B enough fit arity raw net assignment
  let t := Allocation.overlay OriginalValue.caller s o
  have first := wordPlaced OriginalValue.caller (OriginalFetch.routine M) s o returned
  have room := packedSize s fits
  change (ListRegisterProgram.wordStore s |> pack).length≤35*(B+1) at room
  have lim : (pack (ListRegisterProgram.wordStore s)).length+localSpace≤workspace := by dsimp [workspace]; omega
  have F := widen _ first lim
  have used : (pack (ListRegisterProgram.wordStore t)).length≤workspace := endBound F
  have big : 2≤workspace := by dsimp [workspace]; omega
  have price : OriginalValue.recode.proc.bound t≤budget := (cost workspace t big (fitsPacked used)).1.trans (hE workspace big)
  obtain ⟨z,hz,rst⟩ := wordReturns OriginalValue.recode.proc t (B:=workspace+budget+1) (by omega)
  let out := OriginalValue.recode.proc.result t
  have both := sequenceReturns _ _ F rst
  rw [max_eq_right (by omega)] at both
  have at_ (i : Fin 16) : t (OriginalValue.caller i)=o i := Allocation.atPort OriginalValue.caller s o i
  have far (j : Fin 32) (h : 16≤ j.val) : t j=s j := OriginalValue.external s o j h
  let a := (Block.assign (26:Fin 32) 19).proc.result t ∘ OriginalValue.fields
  obtain ⟨src,width,precision,block_,num⟩ := OriginalValue.localStore t
  let value := entry v (port.map x)
  have record_ : a 0=(List.finRange (k+1)).flatMap (fun j=>(TapeCodec.residue I.prec).write (value.coeff j.val))++[] := by
    rw [show a 0=t 3 from src,show t 3=o 3 from at_ 3,coeff]
    simpa only [record,value,TapeCodec.residue,List.append_nil] using congrArg
      (fun l=>(List.finRange l).flatMap (fun j=>(TapeCodec.residue I.prec).write (value.coeff j.val))) ell
  have rep := ssc_d1_machine_original_repack mon d k I.prec q dim positive value [] a record_
    (by change (a 1).length=_; rw [show a 1=t 16 from width,far 16 (by decide),old])
    (by change (a 2).length=_; rw [show a 2=t 17 from precision,far 17 (by decide),new_])
    (by change (a 3).length=_; rw [show a 3=t 18 from block_,far 18 (by decide),ambient])
    (by change (a 4).length=_; rw [show a 4=t 19 from num,far 19 (by decide),count])
  have preserve (i : Fin 32) (away : i∉OriginalValue.recode.writes) : out i=t i := OriginalValue.recode.frame i away t
  refine ⟨tv,u+1+(z+1),out,ht,?_,both,?_,?_,?_,(OriginalValue.output t).trans rep.2⟩
  · change u+1+(z+1)≤B^D+4*tv+7*size^b+budget+16
    change u≤B^D+4*tv+7*size^b+13 at hu
    omega
  · exact (preserve 0 (by decide)).trans ((at_ 0).trans remaining)
  · exact (preserve 1 (by decide)).trans ((at_ 1).trans network)
  · exact (preserve 11 (by decide)).trans ((at_ 11).trans assn)
