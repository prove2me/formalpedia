-- Prove2me | Definitions.hex_e0.hex_c5.Def_SscOriginalSideRun
-- name    : SscOriginalSideRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:18.237562+00:00
-- url     : https://prove2.me/theorems/e0c5816d-9d4c-5866-bd00-654b2f3425ef
-- title:
--   Correctness of the side traversal
-- statement:
--   After the last vertex the cursor is at the prescribed suffix and the output consists of exactly the compact rows in numerical order.

import Definitions.hex_9c.hex_e3.Def_SscOriginalSide

namespace Ssc.D1.OriginalSide

open WordCode WordCode.WordProcedure WordCode.Resources OriginalRows

set_option maxRecDepth 4096

structure Ready (side : Bool) (index : ℕ) (vs : List Descriptor) (tail : List Bool) (s : Store 9) : Prop where
  count : (s 1).length=vs.length
  cursor : s 0=stream vs tail
  number : s 3=List.replicate index true
  tag : s 5=[false,side]
  terminator : s 8=[false]
  fits : Fits s (s 7).length
  output : (s 4).length+(rows side index vs).length≤(s 7).length
  indices : index+vs.length≤(s 7).length

private theorem move {side index v vs tail s} (b : Bool) (bs : List Bool) (h : Ready side index (v::vs) tail s) (ct : s 1=b::bs) :
    let a := Function.update s (1:Fin 9) bs
    let t := step.eval a
    (WordLimit.clipped (by decide : 9≤18) 7 1 step).eval a=t ∧ t 1=bs ∧
      t 4=s 4++row side index v ∧ Ready side (index+1) vs tail t := by
  let a := Function.update s (1:Fin 9) bs
  let t := step.eval a
  have props := OriginalRows.portValues v (stream vs tail)
  have x : a 0=raw v (stream vs tail) := (Function.update_of_ne (by decide) ..).trans h.cursor
  have skipped_ : skipWord (a 0)=stream vs tail := x ▸ skipped v (stream vs tail)
  have port : portWord (a 0)=OriginalRows.ports v := x ▸ props.1
  have eq := advanced a
  have next : t 0=stream vs tail := (congrFun eq 0).trans skipped_
  have cnt : t 1=bs := congrFun eq 1
  have saved2 : t 2=s 2 := congrFun eq 2
  have num : t 3=List.replicate (index+1) true := by
    have same : t 3=true::s 3 := congrFun eq 3
    rw [same,h.number,List.replicate_succ]
  have append_ : t 4=s 4++row side index v := by
    have upd := congrFun eq 4
    change t 4=a 4++portWord (a 0)++a 5++a 3++a 8 at upd
    rw [upd,port]
    simp (disch := decide) [a,row,TapeCodec.natural,h.tag,h.number,h.terminator,Function.update_of_ne,List.append_assoc]
  have tag : t 5=[false,side] := (show t 5=s 5 from congrFun eq 5).trans h.tag
  have read_ : t 6=OriginalRows.ports v := (congrFun eq 6).trans port
  have bound : t 7=s 7 := congrFun eq 7
  have stop : t 8=[false] := (show t 8=s 8 from congrFun eq 8).trans h.terminator
  have length_ : bs.length=vs.length := by simpa [ct] using h.count
  have cap := h.output
  change (s 4).length+(row side index v++rows side (index+1) vs).length≤(s 7).length at cap
  rw [List.length_append] at cap
  have indices := h.indices
  rw [List.length_cons] at indices
  have room := rowRoom v (stream vs tail)
  have old := h.fits 0
  rw [h.cursor] at old
  change (raw v (stream vs tail)).length≤(s 7).length at old
  have extent : (t 4).length+(rows side (index+1) vs).length≤(s 7).length := by rw [append_,List.length_append]; omega
  have fit : Fits t (t 7).length := by
    intro j; rw [bound]; fin_cases j
    · change (t 0).length≤_; rw [next]; omega
    · change (t 1).length≤_; rw [cnt,length_]; omega
    · change (t 2).length≤_; rw [saved2]; exact h.fits _
    · change (t 3).length≤_; rw [num,List.length_replicate]; omega
    · change (t 4).length≤_; omega
    · change (t 5).length≤_; rw [tag,←h.tag]; exact h.fits _
    · change (t 6).length≤_; rw [read_]; omega
    · change (t 7).length≤_; rw [bound]
    · change (t 8).length≤_; rw [stop,←h.terminator]; exact h.fits _
  have completion : Ready side (index+1) vs tail t := by
    refine ⟨(congrArg List.length cnt).trans length_,next,num,tag,stop,fit,?_,?_⟩
    · rw [bound]; exact extent
    · rw [bound]; omega
  exact ⟨WordLimit.within _ 7 1 step a fit,cnt,append_,completion⟩

private theorem visit (side : Bool) (vs : List Descriptor) (tail : List Bool) (index : ℕ) (s : Store 9)
    (h : Ready side index vs tail s) :
    let out := iterate 1 (WordLimit.clipped (by decide : 9≤18) 7 1 step).eval (s 1) s
    out 0=tail ∧ out 4=s 4++rows side index vs := by
  induction vs generalizing index s with
  | nil =>
    have no : s 1=[] := List.length_eq_zero_iff.mp h.count
    dsimp only; rw [no]; simpa [rows,iterate] using (show s 0=tail ∧ s 4=s 4 from ⟨h.cursor,rfl⟩)
  | cons v vs ih =>
    cases ct : s 1 with
    | nil => have c := h.count; simp [ct] at c
    | cons b bs =>
      obtain ⟨clip,cnt,app,ready⟩ := move b bs h ct
      let a := Function.update s (1:Fin 9) bs
      let t := step.eval a
      have rest := ih (index+1) t ready
      change t 1=bs at cnt
      change t 4=s 4++row side index v at app
      dsimp only at rest
      rw [cnt] at rest
      dsimp only
      simp only [iterate,clip]
      exact ⟨rest.1,rest.2.trans (by rw [app]; simp [rows,List.append_assoc])⟩

private theorem square (x n : ℕ) :
    x+n*(n+3)≤(x+n+3)^2 ∧ x+n+3≤(x+n+3)^2 := by
  let B := x+n+3
  have a : x≤B := by dsimp [B]; omega
  have b : n+3≤B := by dsimp [B]; omega
  have c : 1+n≤B := by dsimp [B]; omega
  change _≤B^2 ∧ B≤B^2
  rw [pow_two]
  constructor
  · calc
      _ ≤ 1*B+n*B := by rw [one_mul]; exact Nat.add_le_add a (Nat.mul_le_mul_left n b)
      _ = (1+n)*B := (Nat.add_mul ..).symm
      _ ≤ B*B := Nat.mul_le_mul_right B c
  · simpa only [one_mul] using Nat.mul_le_mul_right B (by dsimp [B]; omega : 1≤B)

theorem result (side : Bool) (vs : List Descriptor) (tail : List Bool) (s : Store 9)
    (input : s 0=stream vs tail) (count : (s 1).length=vs.length) (flag : s 2=[side]) :
    let out := program.eval s
    out 0=tail ∧ out 4=rows side 0 vs := by
  let a := setup.eval s
  have p := prepared s
  have cursor : a 0=stream vs tail := (congrFun p 0).trans input
  have cnt : (a 1).length=vs.length := (congrArg List.length (congrFun p 1)).trans count
  have tag : a 5=[false,side] := (congrFun p 5).trans (congrArg (false::·) flag)
  have lim : (a 7).length=((stream vs tail).length+vs.length+3)^2 := (congrArg List.length (congrFun p 7)).trans
    ((amountSize ..).trans (by rw [input,count]))
  have sq := square (stream vs tail).length vs.length
  have fit : Fits a (a 7).length := by
    intro j; rw [lim]; change ((setup.eval s) j).length≤_; rw [p]; fin_cases j <;> simp [input,count,flag,amountSize] <;> omega
  have needed := sizeBound side 0 vs tail
  have start : Ready side 0 vs tail a := by
    refine ⟨cnt,cursor,congrFun p 3,tag,congrFun p 8,fit,?_,?_⟩
    · rw [lim,show a 4=[] from congrFun p 4]; simp only [List.length_nil,Nat.zero_add] at needed ⊢; omega
    · rw [lim]; omega
  obtain ⟨done_,out⟩ := visit side vs tail 0 a start
  exact ⟨done_,out.trans (by rw [show a 4=[] from congrFun p 4,List.nil_append])⟩

end Ssc.D1.OriginalSide


