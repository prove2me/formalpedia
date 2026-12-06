-- Prove2me | Definitions.hex_4b.hex_57.Def_SscDividedRows
-- name    : SscDividedRows
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:05:26.176572+00:00
-- url     : https://prove2.me/theorems/4b570718-cf1e-54df-9835-e2ac80c46e05
-- title:
--   Semantics of the divided-difference sweep
-- statement:
--   The word routine processes the specified rows in order and returns the expected packed divided differences.

import Definitions.hex_49.hex_1b.Def_SscDividedSweep
import Definitions.hex_7a.hex_8d.Def_SscNewtonTable

namespace Ssc.D1.DividedSweep

open WordCode WordCode.Block WordRing WordPlan CoefficientProgram

def pairBytes {A} (enc : A→List Bool) (p : A×A) := enc p.1++enc p.2

structure Setup {v A} (K : Kernel v) (params : Store v) (enc : A→List Bool) (one : A) (p d w : ℕ)
    (head : A×A) (s : Store (v+32)) : Prop where
  env : Agrees K.settings (s ∘ internal v) params
  hx : s (publicPort v 8)=enc head.1
  hy : s (publicPort v 9)=enc head.2
  unit : s (publicPort v 12)=enc one
  prec : (s (publicPort v 13)).length=p
  degree : (s (publicPort v 14)).length=d
  width : (s (publicPort v 18)).length=w

theorem preserve {v A p d w} {K : Kernel v} {params : Store v} {enc : A→List Bool} {one : A}
    {head : A×A} {s} (h : Setup K params enc one p d w head s) : Setup K params enc one p d w head ((row K).proc.result s) := by
  have keep (i : Reg) (good : i∈([8,9,12,13,14,18,20]:List Reg)) := (row K).frame (publicPort v i) (rowFree K i good) s
  exact ⟨fun j hj=>((row K).frame _ (settings K j hj) s).trans (h.env j hj),(keep _ (by decide)).trans h.hx,
    (keep _ (by decide)).trans h.hy,(keep _ (by decide)).trans h.unit,(congrArg List.length (keep _ (by decide))).trans h.prec,
    (congrArg List.length (keep _ (by decide))).trans h.degree,(congrArg List.length (keep _ (by decide))).trans h.width⟩

theorem single {v A p d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (one : A) (h r : A×A)
    (tail : List Bool) (s : Store (v+32)) (setup : Setup K params enc one p d w h s)
    (input : s (publicPort v 17)=pairBytes enc r++tail) :
    let u := (row K).proc.result s
    let updated := ops.dividedValue (DifferenceProgram.reciprocal ops one d p) h r
    u (publicPort v 17)=tail ∧ u (publicPort v 19)=s (publicPort v 19)++pairBytes enc updated := by
  let t := (load v).proc.result s
  have ready := loaded s
  have raw : s (publicPort v 17)=enc r.1++(enc r.2++tail) := by simpa [pairBytes,List.append_assoc] using input
  have first : t (publicPort v 10)=enc r.1 := by rw [show t (publicPort v 10)=_ from ready.1,setup.width,raw,←fixed r.1,WordChunk.readPrefix]
  have second : (s (publicPort v 17)).drop w=enc r.2++tail := by rw [raw,←fixed r.1]; simp
  have last : t (publicPort v 17)=tail := by rw [show t (publicPort v 17)=_ from ready.2.2,setup.width,second,←fixed r.2]; simp
  have ord : t (publicPort v 11)=enc r.2 := by rw [show t (publicPort v 11)=_ from ready.2.1,setup.width,second,←fixed r.2,WordChunk.readPrefix]
  have same (j : Reg) (h : j∉([10,11,17,21,22]:List Reg)) := (load v).frame (publicPort v j) (loadFree _ _ h) s
  have params' : Agrees K.settings (t ∘ internal v) params := fun j hj=>
    ((load v).frame _ (by simp [load,seq,fieldWrites]) s).trans (setup.env j hj)
  let b := (DifferenceProgram.program K).proc.result t
  let update := ops.dividedValue (DifferenceProgram.reciprocal ops one d p) h r
  have res : b (publicPort v 15)=enc update.2 := DifferenceProgram.run K params ops enc valid one d p h r t
    params' ((same 8 (by decide)).trans setup.hx) ((same 9 (by decide)).trans setup.hy) first ord
    ((same 12 (by decide)).trans setup.unit) ((congrArg List.length (same 13 (by decide))).trans setup.prec)
    ((congrArg List.length (same 14 (by decide))).trans setup.degree)
  have wt : (b (publicPort v 18)).length=w := (congrArg List.length
    (((DifferenceProgram.program K).frame _ (by rw [DifferenceProgram.writesPublic]; decide) t).trans (same 18 (by decide)))).trans setup.width
  let z := (work K).proc.result s
  have y : z (publicPort v 15)=enc update.2 := by
    rw [show z (publicPort v 15)=_ from shrinkValue b,wt,res,←fixed update.2]
    simpa using WordChunk.readPrefix (enc update.2) []
  have x : z (publicPort v 10)=enc update.1 := (unaffected K s 10 (by decide)).trans first
  have out : z (publicPort v 19)=s (publicPort v 19) := (work K).frame _ (workFree K 19 (by decide)) s
  have left : z (publicPort v 17)=tail := (unaffected K s 17 (by decide)).trans last
  constructor
  · exact ((appendPair v).frame _ (by simp (disch := decide) [appendPair,seq,append]) z).trans left
  · change (appendPair v).proc.result z (publicPort v 19)=s (publicPort v 19)++pairBytes enc update
    simp only [appendPair,seq,Proc.seq_result,append,Proc.append_result,Function.update_self,
      Function.update_of_ne ((publicPort v).injective.ne (by decide : (15:Reg)≠19)),out,x,y,pairBytes,List.append_assoc]

private theorem headIteration {v} (b : Block v) (i : Fin v) (safe : i∉b.writes) (s : Store v)
    (f : Bool) (fs : List Bool) (start : s i=f::fs) : (times i b safe).proc.result s=
      (times i b safe).proc.result (b.proc.result (Function.update s i fs)) :=
  (Proc.repeat_step i b.proc (b.frame _ safe) s f fs start).1

attribute [local irreducible] DividedSweep.row

theorem run {v A p d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (valid : Implements K params ops enc) (one : A) (h : A×A)
    (pairs : List (A×A)) (tail : List Bool) (s : Store (v+32)) (marks : List Bool)
    (setup : Setup K params enc one p d w h s) (count : s (publicPort v 20)=marks) (size : marks.length=pairs.length)
    (input : s (publicPort v 17)=pairs.flatMap (pairBytes enc)++tail) :
    let updated := pairs.map (ops.dividedValue (DifferenceProgram.reciprocal ops one d p) h)
    let t := (rows K).proc.result s
    t (publicPort v 17)=tail ∧ t (publicPort v 19)=s (publicPort v 19)++updated.flatMap (pairBytes enc) := by
  let framed := (row K).frame (publicPort v 20) (rowFree K 20 (by decide))
  induction pairs generalizing s marks with
  | nil =>
    have emp : marks=[] := List.length_eq_zero_iff.mp (by simpa using size)
    have e : (rows K).proc.result s=s := (Proc.repeat_empty _ _ framed s (count.trans emp)).1
    simp only [e,List.map_nil,List.flatMap_nil,List.append_nil]
    exact ⟨by simpa using input,trivial⟩
  | cons r rs ih =>
    cases marks with
    | nil => simp at size
    | cons b bs =>
      let a := Function.update s (publicPort v 20) bs
      have same (j : Reg) (n : j≠20) : a (publicPort v j)=s (publicPort v j) :=
        Function.update_of_ne ((publicPort v).injective.ne n) _ _
      have env : Agrees K.settings (a ∘ internal v) params := by
        intro j hj
        change Function.update s (publicPort v 20) bs (internal v j)=_
        rw [Function.update_of_ne (ip j 20)]; exact setup.env j hj
      have before : Setup K params enc one p d w h a := ⟨env,(same _ (by decide)).trans setup.hx,(same _ (by decide)).trans setup.hy,
        (same _ (by decide)).trans setup.unit,(congrArg List.length (same _ (by decide))).trans setup.prec,
        (congrArg List.length (same _ (by decide))).trans setup.degree,(congrArg List.length (same _ (by decide))).trans setup.width⟩
      let t := (row K).proc.result a
      obtain ⟨rest,emit⟩ := single K params ops enc fixed valid one h r (rs.flatMap (pairBytes enc)++tail) a before
        ((same 17 (by decide)).trans (by simpa only [List.flatMap_cons,List.append_assoc] using input))
      have remain : t (publicPort v 20)=bs := (framed a).trans (Function.update_self ..)
      have next := ih t bs (preserve before) remain (by simpa using size) rest
      have go : (rows K).proc.result s=(rows K).proc.result t :=
        headIteration (row K) (publicPort v 20) (rowFree K 20 (by decide)) s b bs count
      dsimp only at next ⊢
      rw [go]
      refine ⟨next.1,?_⟩
      rw [next.2,show t (publicPort v 19)=_ from emit,same 19 (by decide)]
      simp only [List.map_cons,List.flatMap_cons,List.append_assoc]

end Ssc.D1.DividedSweep


