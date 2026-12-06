-- Prove2me | Definitions.hex_f6.hex_4a.Def_SscFieldRepack
-- name    : SscFieldRepack
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:36.236302+00:00
-- url     : https://prove2.me/theorems/f64aa233-83be-5027-9888-5bdd7fdb4321
-- title:
--   Resizing streamed coefficient fields
-- statement:
--   A polynomial-time program reads coefficients at their stored width, resizes each to the requested precision and pads it to the width of its ambient block.

import Definitions.hex_08.hex_36.Def_SscWordChunk
import Definitions.hex_d2.hex_f3.Def_SscFieldGrowth
import Definitions.hex_d8.hex_67.Def_SscWordAllocation

namespace Ssc.WordCode.Repack

open Block Resources

/-- A scalar is read at its stored precision, resized to the new precision, then padded
to the full width of the ambient coefficient block. The two widths may differ. -/
def source : Fin 5 ↪ Fin 11 := ⟨![0,1,6,9,10],by decide⟩
def resized : Fin 5 ↪ Fin 11 := ⟨![6,2,7,9,10],by decide⟩
def ambient : Fin 5 ↪ Fin 11 := ⟨![7,3,8,9,10],by decide⟩
def crop (e : Fin 5 ↪ Fin 11) := Allocation.place e WordChunk.program

theorem cropRun (e : Fin 5 ↪ Fin 11) (s : Store 11) :
    let t := (crop e).proc.result s
    t (e 2)=WordChunk.padded (s (e 1)).length (s (e 0)) ∧ t (e 0)=(s (e 0)).drop (s (e 1)).length := by
  have at_ (j : Fin 5) : (crop e).proc.result s (e j)=WordChunk.program.proc.result (s ∘ e) j := Allocation.atPort e s _ j
  have x := WordChunk.run (s ∘ e)
  exact ⟨(at_ 2).trans x.1,(at_ 0).trans x.2.1⟩

def prep : Block 11 := series [crop source,crop resized,crop ambient]
def step : Block 11 := seq prep (append 5 8)
def loop : Block 11 := times 4 step
def program : Block 11 := seq (clear 5) loop

def recode (w h : ℕ) (x : List Bool) := WordChunk.padded h (WordChunk.padded w x)

theorem prepared (s : Store 11) :
    let t := prep.proc.result s
    t 0=(s 0).drop (s 1).length ∧
    t 8=recode (s 2).length (s 3).length (WordChunk.padded (s 1).length (s 0)) := by
  let a := (crop source).proc.result s
  let b := (crop resized).proc.result a
  let c := (crop ambient).proc.result b
  have ⟨read,tail⟩ := cropRun source s
  change a 6=WordChunk.padded (s 1).length (s 0) at read
  change a 0=(s 0).drop (s 1).length at tail
  have mid := (cropRun resized a).1
  change b 7=WordChunk.padded (a 2).length (a 6) at mid
  have last := (cropRun ambient b).1
  change c 8=WordChunk.padded (b 3).length (b 7) at last
  have a2 : a 2=s 2 := (crop source).frame 2 (by decide) s
  have b3 : b 3=s 3 := ((crop resized).frame 3 (by decide) a).trans ((crop source).frame 3 (by decide) s)
  change c 0=_ ∧ c 8=_
  refine ⟨((crop ambient).frame 0 (by decide) b).trans (((crop resized).frame 0 (by decide) a).trans tail),?_⟩
  simpa only [mid,a2,read,b3,recode] using last

private theorem prepStable : Stable prep := growth_seq (Allocation.growth source WordChunk.stable)
  (growth_seq (Allocation.growth resized WordChunk.stable) (growth_seq (Allocation.growth ambient WordChunk.stable) stable_skip))

theorem polynomial : Poly program := by
  have pp : Poly prep := poly_seq (Allocation.polynomial source WordChunk.polynomial)
    (poly_seq (Allocation.polynomial resized WordChunk.polynomial) (poly_seq (Allocation.polynomial ambient WordChunk.polynomial) poly_skip))
  have room : FieldGrowth step 3 1 := by
    intro n s hn fit
    let t := prep.proc.result s
    have bounded := prepStable n s hn fit
    have width : (t 8).length=(s 3).length := by
      rw [show t 8=_ from (prepared s).2]; simp [recode]
    apply fits_update (fits_mono bounded (by omega)) 5
    change (t 5++t 8).length≤n+1*(s 3).length
    have cap : (t 5).length≤n := bounded 5
    simp [width]; omega
  exact poly_seq (clear_poly _) (poly_fields 4 step (by decide) 3 (by decide) (step.frame 3 (by decide)) 1
    (poly_seq pp (append_poly _ _)) room)

private theorem one (s : Store 11) (x tail : List Bool) (raw : s 0=x++tail) (w : (s 1).length=x.length) :
    step.proc.result s 0=tail ∧ step.proc.result s 5=s 5++recode (s 2).length (s 3).length x := by
  have h := prepared s
  have ih : prep.proc.result s 0=tail := by simpa [raw,w,List.drop_append_length] using h.1
  have val := h.2
  rw [raw,w,WordChunk.readPrefix] at val
  have acc := prep.frame 5 (by decide) s
  simp (disch := decide) [step,seq,append,Function.update_of_ne,val,ih,acc]

private theorem allFields (xs : List (List Bool)) (tail : List Bool) (s : Store 11)
    (input : s 0=xs.flatten++tail) (count : (s 4).length=xs.length) (fixed : ∀ x∈xs,x.length=(s 1).length) :
    loop.proc.result s 0=tail ∧ loop.proc.result s 5=s 5++xs.flatMap (recode (s 2).length (s 3).length) := by
  have safe : (4:Fin 11)∉step.writes := by decide
  induction xs generalizing s with
  | nil =>
    have e := (Proc.repeat_empty 4 step.proc (step.frame 4 safe) s (List.length_eq_zero_iff.mp count)).1
    change loop.proc.result s=s at e
    simpa only [e,List.flatten_nil,List.nil_append,List.flatMap_nil,List.append_nil,and_true] using input
  | cons x xs ih =>
    obtain ⟨b,bs,eq⟩ := List.exists_cons_of_ne_nil (l:=s 4) (by intro e; simp [e] at count)
    let a := Function.update s (4:Fin 11) bs
    let t := step.proc.result a
    have more := (Proc.repeat_step 4 step.proc (step.frame 4 safe) s b bs eq).1
    change loop.proc.result s=loop.proc.result t at more
    have frame (j : Fin 11) (h : j≠4) : a j=s j := Function.update_of_ne h ..
    have stay (j : Fin 11) (h : j∉step.writes) (ne : j≠4) : t j=s j := (step.frame j h a).trans (frame j ne)
    have src : a 0=x++(xs.flatten++tail) := by rw [frame 0 (by decide),input]; simp [List.append_assoc]
    have size : (a 1).length=x.length := by rw [frame 1 (by decide)]; exact (fixed x (by simp)).symm
    obtain ⟨tr,z⟩ := one a x _ src size
    have tc : t 4=bs := (step.frame 4 safe a).trans (Function.update_self ..)
    have len : (t 4).length=xs.length := by rw [tc]; simpa [eq] using count
    have same1 := stay 1 (by decide) (by decide)
    have same2 := stay 2 (by decide) (by decide)
    have same3 := stay 3 (by decide) (by decide)
    have fx (w) (hit : w∈xs) : w.length=(t 1).length := by rw [same1]; exact fixed w (by simp [hit])
    obtain ⟨r,o⟩ := ih t tr len fx
    change t 5=a 5++recode (a 2).length (a 3).length x at z
    rw [more]
    exact ⟨r,by simpa (disch := decide) [List.flatMap_cons,List.append_assoc,z,frame,same2,same3] using o⟩

theorem run (xs : List (List Bool)) (tail : List Bool) (s : Store 11)
    (input : s 0=xs.flatten++tail) (count : (s 4).length=xs.length) (fixed : ∀ x∈xs,x.length=(s 1).length) :
    program.proc.result s 0=tail ∧ program.proc.result s 5=xs.flatMap (recode (s 2).length (s 3).length) := by
  let a := (clear (5:Fin 11)).proc.result s
  have keep (j : Fin 11) (h : j≠5) : a j=s j := Function.update_of_ne h ..
  have raw : a 0=xs.flatten++tail := (keep 0 (by decide)).trans input
  have num : (a 4).length=xs.length := by rw [keep 4 (by decide),count]
  have spec := allFields xs tail a raw num (by intro x h; rw [keep 1 (by decide)]; exact fixed x h)
  have empty : a 5=[] := by simp [a,clear]
  change loop.proc.result a 0=tail ∧ loop.proc.result a 5=_
  simpa (disch := decide) [keep,empty] using spec

end Ssc.WordCode.Repack


