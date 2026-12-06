-- Prove2me | Definitions.hex_8c.hex_40.Def_SscHornerRun
-- name    : SscHornerRun
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:03:56.701099+00:00
-- url     : https://prove2.me/theorems/8c40ccb3-a095-5005-a970-9964c77690d6
-- title:
--   Reading all multiplier coefficients
-- statement:
--   A counted loop consumes every packed coefficient from the most significant end and evaluates the specified Horner fold.

import Definitions.hex_7d.hex_d6.Def_SscHornerTrace

namespace Ssc.D1.HornerRun

open WordCode WordCode.Block WordRing WordPlan Pointwise HornerWords HornerProgram CoefficientProgram

structure Setup {A v d} (K : Kernel v) (params : Store v) (enc : A→List Bool) (w : ℕ)
    (low x : Vector A (d+1)) (s : Store (v+32)) : Prop where
  settings : Agrees K.settings (s ∘ internal v) params
  lhs : s (publicPort v 0)=words enc x
  width : (s (publicPort v 3)).length=w
  count : (s (publicPort v 4)).length=d+1
  monic : s (publicPort v 5)=words enc low

theorem setupStep {A v d w} {K : Kernel v} {params : Store v} {enc : A→List Bool} {low x : Vector A (d+1)}
    {s} (h : Setup K params enc w low x s) : Setup K params enc w low x ((step K).proc.result s) := by
  have keep (i : Reg) (hi : i=0 ∨ i=3 ∨ i=4 ∨ i=5) : (step K).proc.result s (publicPort v i)=s (publicPort v i) :=
    (step K).frame _ (by rw [stepPort]; rcases hi with rfl|rfl|rfl|rfl <;> decide) s
  exact ⟨fun j hj=>((step K).frame _ (stepSafe K j hj) s).trans (h.settings j hj),
    (keep _ (by decide)).trans h.lhs,(congrArg List.length (keep _ (by decide))).trans h.width,
    (congrArg List.length (keep _ (by decide))).trans h.count,(keep _ (by decide)).trans h.monic⟩

theorem loopStep {A v d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (valid : Implements K params (algebra ops (d+1)) (words enc))
    (low x acc : Vector A (d+1)) (b : A) (rest : List Bool) (s : Store (v+32))
    (init : Setup K params enc w low x s) (current : s (publicPort v 6)=words enc acc)
    (digits : s (publicPort v 7)=(enc b).reverse++rest) :
    let t := (step K).proc.result s
    t (publicPort v 6)=words enc (next ops low x b acc) ∧ t (publicPort v 7)=rest := by
  let view := s ∘ publicPort v
  obtain ⟨done_,trace,out⟩ := HornerTrace.nextTrace ops enc fixed zero low x acc b rest view
    init.lhs init.width init.count init.monic current digits
  have rep : Represents K params s view := ⟨fun _=>rfl,init.settings⟩
  have actual := WordPlan.sound K params _ _ valid rep trace
  have raw : (program K nextCommands).proc.result s (publicPort v 17)=words enc (next ops low x b acc) :=
    (actual.visible 17).trans out
  let z := (core K).proc.result s
  have result := LocalOutput.output (trim v) (program K nextCommands) s
  change z (publicPort v 6)=WordChunk.padded ((program K nextCommands).proc.result s (publicPort v 0)).length
      ((program K nextCommands).proc.result s (publicPort v 17)) at result
  rw [(program K nextCommands).frame _ (inputFree K),init.lhs,Pointwise.length enc fixed,raw] at result
  let target := words enc (next ops low x b acc)
  have size : target.length=(d+1)*w := Pointwise.length enc fixed _
  rw [←size] at result
  have correct : z (publicPort v 6)=target := result.trans (by simpa [target] using WordChunk.readPrefix target [])
  have before : Represents K params z (z ∘ publicPort v) :=
    ⟨fun _=>rfl,fun j hj=>((core K).frame _ (coreSafe K j hj) s).trans (init.settings j hj)⟩
  have feed := WordPlan.runOne K params _ _ valid before (One.bits BinaryWord.drop 7 7 3)
  have guard_ (j : Reg) (hint : j=3 ∨ j=7) : z (publicPort v j)=s (publicPort v j) :=
    (core K).frame _ (by rw [corePort]; rcases hint with rfl|rfl <;> decide) s
  constructor
  · exact (feed.visible 6).trans ((Function.update_of_ne (by decide : (6:Reg)≠7) _ _).trans correct)
  · have r := feed.visible 7
    change (step K).proc.result s (publicPort v 7)=_ at r
    rw [Function.update_self] at r
    change (step K).proc.result s (publicPort v 7)=(z (publicPort v 7)).drop (z (publicPort v 3)).length at r
    rw [guard_ 7 (Or.inr rfl),guard_ 3 (Or.inl rfl),digits,init.width,←fixed b] at r
    simpa using r

private theorem iterHead {v} (p : Block v) (i : Fin v) (safe : i∉p.writes) (s : Store v) (b : Bool) (rest : List Bool)
    (start : s i=b::rest) : (times i p safe).proc.result s=(times i p safe).proc.result (p.proc.result (Function.update s i rest)) :=
  (Proc.repeat_step i p.proc (p.frame _ safe) s b rest start).1

attribute [local irreducible] HornerProgram.step

theorem fold {A v d w} (K : Kernel v) (params : Store v) (ops : RingCode A) (enc : A→List Bool)
    (fixed : ∀ a,(enc a).length=w) (zero : enc ops.zero=List.replicate w false)
    (valid : Implements K params (algebra ops (d+1)) (words enc))
    (low x : Vector A (d+1)) (bs : List A) (acc : Vector A (d+1)) (s : Store (v+32)) (marks : List Bool)
    (h : Setup K params enc w low x s) (current : s (publicPort v 6)=words enc acc)
    (digits : s (publicPort v 7)=bs.flatMap (fun a=>(enc a).reverse))
    (count : s (publicPort v 8)=marks) (num : marks.length=bs.length) :
    (rounds K).proc.result s (publicPort v 6)=words enc (bs.foldl (fun z b=>next ops low x b z) acc) := by
  let frame_ := (step K).frame (publicPort v 8) (guardFree K)
  induction bs generalizing acc s marks with
  | nil =>
    have end_ : marks=[] := List.length_eq_zero_iff.mp (by simpa using num)
    have stop := Proc.repeat_empty _ _ frame_ s (count.trans end_)
    change (rounds K).proc.result s=s ∧ _ at stop
    rw [stop.1]; exact current
  | cons b bs ih =>
    cases marks with
    | nil => simp at num
    | cons marker rest =>
      let a := Function.update s (publicPort v 8) rest
      have same (j : Reg) (neq : j≠8) : a (publicPort v j)=s (publicPort v j) :=
        Function.update_of_ne ((publicPort v).injective.ne neq) _ _
      have settings : Agrees K.settings (a ∘ internal v) params := by
        intro j hj
        change Function.update s (publicPort v 8) rest (internal v j)=params j
        rw [Function.update_of_ne (ip j 8)]
        exact h.settings j hj
      have ha : Setup K params enc w low x a := ⟨settings,(same 0 (by decide)).trans h.lhs,
        (congrArg List.length (same 3 (by decide))).trans h.width,(congrArg List.length (same 4 (by decide))).trans h.count,
        (same 5 (by decide)).trans h.monic⟩
      let t := (step K).proc.result a
      obtain ⟨out,remain⟩ := loopStep K params ops enc fixed zero valid low x acc b _ a ha
        ((same 6 (by decide)).trans current) ((same 7 (by decide)).trans digits)
      have smaller : t (publicPort v 8)=rest := (frame_ a).trans (by simp [a])
      have exec : (rounds K).proc.result s=(rounds K).proc.result t :=
        iterHead (step K) (publicPort v 8) (guardFree K) s marker rest count
      rw [exec]
      exact ih _ t rest (setupStep ha) out remain smaller (by simpa using num)

end Ssc.D1.HornerRun


