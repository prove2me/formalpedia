-- Prove2me | Definitions.hex_fc.hex_a5.Def_SscHornerArithmetic
-- name    : SscHornerArithmetic
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:04:18.481904+00:00
-- url     : https://prove2.me/theorems/fca51832-3d1e-582a-80ed-596aba10db65
-- title:
--   Correctness of the quotient arithmetic interface
-- statement:
--   Addition, subtraction and Horner multiplication compute each monic quotient operation; the validated coefficient encoding is preserved exactly.

import Definitions.hex_8c.hex_40.Def_SscHornerRun

namespace Ssc.D1.HornerRun

open WordCode WordCode.Block WordRing WordPlan Pointwise HornerWords HornerProgram CoefficientProgram

theorem zerosPacked {A} (enc : A→List Bool) (z : A) (w m : ℕ) (zero : enc z=List.replicate w false) :
    words enc (Vector.replicate m z)=List.replicate (m*w) false := by
  rw [←constWord,zero]
  induction m with
  | zero => simp [BinaryWord.copies]
  | succ m ih => rw [BinaryWord.copies_succ,ih,Nat.succ_mul,Nat.add_comm,List.replicate_add]

private theorem initial {v A d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (valid : Implements K params (algebra ops (d+1)) (words enc))
    (low x y : Vector A (d+1)) (s : Store (v+32)) (h : Setup K params enc w low x s)
    (arg : s (publicPort v 1)=words enc y) :
    let t := (program K HornerProgram.init).proc.result s
    Setup K params enc w low x t ∧ t (publicPort v 6)=words enc (Vector.replicate (d+1) ops.zero) ∧
      t (publicPort v 7)=y.toList.reverse.flatMap (fun a=>(enc a).reverse) ∧ t (publicPort v 8)=s (publicPort v 4) := by
  let view := s ∘ publicPort v
  have st : Represents K params s view := ⟨fun _=>rfl,h.settings⟩
  let after0 := Function.update view 6 (words enc (Vector.replicate (d+1) ops.zero))
  have zin : BinaryWord.zeros.eval (view 0) (view 0)=words enc (Vector.replicate (d+1) ops.zero) := by
    change List.replicate (s (publicPort v 0)).length false=_
    rw [h.lhs,Pointwise.length enc fixed,zerosPacked enc ops.zero _ _ zero]
  have first : One (algebra ops (d+1)) (words enc) view (.bits BinaryWord.zeros 6 0 0) after0 := by
    simpa only [after0,←zin] using (One.bits (ops:=algebra ops (d+1)) (enc:=words enc) (s:=view) BinaryWord.zeros 6 0 0)
  let revY := y.toList.reverse.flatMap (fun a=>(enc a).reverse)
  let after1 := Function.update after0 7 revY
  have revEq : BinaryWord.rev.eval (after0 1) (after0 1)=revY := by
    have eq : after0 1=s (publicPort v 1) := Function.update_of_ne (by decide : (1:Reg)≠6) _ _
    change (after0 1).reverse=_
    rw [eq,arg]; exact reverseFields enc y.toList
  have second : One (algebra ops (d+1)) (words enc) after0 (.bits BinaryWord.rev 7 1 1) after1 := by
    simpa only [after1,←revEq] using (One.bits (ops:=algebra ops (d+1)) (enc:=words enc) (s:=after0) BinaryWord.rev 7 1 1)
  let after2 := Function.update after1 8 (s (publicPort v 4))
  have numEq : BinaryWord.copy.eval (after1 4) (after1 4)=s (publicPort v 4) := by
    simp (disch := decide) [after1,after0,BinaryWord.copy,Function.update_of_ne,view]
  have third : One (algebra ops (d+1)) (words enc) after1 (.bits BinaryWord.copy 8 4 4) after2 := by
    simpa only [after2,←numEq] using (One.bits (ops:=algebra ops (d+1)) (enc:=words enc) (s:=after1) BinaryWord.copy 8 4 4)
  have trace : Trace (algebra ops (d+1)) (words enc) view HornerProgram.init after2 :=
    .cons first (.cons second (.cons third (.nil _)))
  have run_ := WordPlan.sound K params _ _ valid st trace
  have keep (i : Reg) (h : i=0 ∨ i=3 ∨ i=4 ∨ i=5) : after2 i=s (publicPort v i) := by
    rcases h with rfl|rfl|rfl|rfl <;> simp (disch := decide) [after2,after1,after0,view,Function.update_of_ne]
  have stable (i) (hi) := (run_.visible i).trans (keep i hi)
  refine ⟨⟨run_.settings,(stable 0 (by decide)).trans h.lhs,(congrArg List.length (stable 3 (by decide))).trans h.width,
    (congrArg List.length (stable 4 (by decide))).trans h.count,(stable 5 (by decide)).trans h.monic⟩,?_,?_,?_⟩
  · exact (run_.visible 6).trans (by simp (disch := decide) [after2,after1,after0,Function.update_of_ne])
  · exact (run_.visible 7).trans (by simp (disch := decide) [after2,after1,revY,Function.update_of_ne])
  · exact (run_.visible 8).trans (by simp [after2])

theorem calculate {v A d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (valid : Implements K params (algebra ops (d+1)) (words enc))
    (low x y : Vector A (d+1)) (op : Op) (s : Store (v+32)) (h : Setup K params enc w low x s)
    (arg : s (publicPort v 1)=words enc y) :
    (calculation K op).proc.result s (publicPort v 17)=words enc (act (ops.quotient low) op x y) := by
  let view := s ∘ publicPort v
  have st : Represents K params s view := ⟨fun _=>rfl,h.settings⟩
  cases op with
  | add =>
    have actual := WordPlan.runOne K params _ _ valid st
      (One.ring x y .add 17 0 1 h.lhs arg)
    exact (actual.visible 17).trans (Function.update_self ..)
  | sub =>
    have actual := WordPlan.runOne K params _ _ valid st
      (One.ring x y .sub 17 0 1 h.lhs arg)
    exact (actual.visible 17).trans (Function.update_self ..)
  | mul =>
    let a := (program K HornerProgram.init).proc.result s
    obtain ⟨init_,start,ys,num⟩ := initial K params ops enc fixed zero valid low x y s h arg
    let r := (rounds K).proc.result a
    have result : r (publicPort v 6)=words enc (ops.product low x y) := by
      have loop_ := fold K params ops enc fixed zero valid low x y.toList.reverse _ a _ init_ start ys num (by simpa using h.count)
      simpa [RingCode.product,List.foldl_reverse,next,Function.flip_def] using loop_
    have rparams : Agrees K.settings (r ∘ internal v) params := by
      intro i hi
      have safe : internal v i∉(rounds K).writes := by simp [rounds,times,stepSafe K i hi]
      exact ((rounds K).frame _ safe a).trans (init_.settings i hi)
    have actual := WordPlan.runOne K params _ _ valid (s:=r) (x:=r ∘ publicPort v)
      ⟨fun _=>rfl,rparams⟩ (One.bits BinaryWord.copy 17 6 6)
    exact (actual.visible 17).trans ((Function.update_self ..).trans result)

theorem implements {v A d w} (K : Kernel v) (params : Store (v+32)) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (valid : Implements K (params ∘ internal v) (algebra ops (d+1)) (words enc))
    (low : Vector A (d+1)) (width : (params (publicPort v 3)).length=w)
    (count : (params (publicPort v 4)).length=d+1) (modulus : params (publicPort v 5)=words enc low) :
    Implements (HornerProgram.kernel K) params (ops.quotient low) (words enc) := by
  intro op x y s env lhs rhs
  have param (i : Fin v) (hi : i∈K.settings) : s (internal v i)=params (internal v i) :=
    env _ (by change _∈HornerProgram.configuration K; simp [HornerProgram.configuration,hi])
  have safe (j : Reg) (h : j=3 ∨ j=4 ∨ j=5) : s (publicPort v j)=params (publicPort v j) :=
    env _ (by change _∈HornerProgram.configuration K; rcases h with rfl|rfl|rfl <;> simp [HornerProgram.configuration])
  have ini : Setup K (params ∘ internal v) enc w low x s := ⟨param,lhs,
    (congrArg List.length (safe 3 (by decide))).trans width,(congrArg List.length (safe 4 (by decide))).trans count,
    (safe 5 (by decide)).trans modulus⟩
  have raw := calculate K _ ops enc fixed zero valid low x y op s ini rhs
  have result := LocalOutput.output (exportPort v) (calculation K op) s
  change (HornerProgram.code K op).proc.result s (publicPort v 2)=
    WordChunk.padded ((calculation K op).proc.result s (publicPort v 0)).length
      ((calculation K op).proc.result s (publicPort v 17)) at result
  rw [(calculation K op).frame _ (untouched K op 0 (Or.inl rfl)),ini.lhs,Pointwise.length enc fixed,raw,
    ←Pointwise.length enc fixed (act (ops.quotient low) op x y)] at result
  exact result.trans (by simpa using WordChunk.readPrefix (words enc (act (ops.quotient low) op x y)) [])

end Ssc.D1.HornerRun


