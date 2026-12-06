-- Prove2me | Definitions.hex_08.hex_36.Def_SscWordChunk
-- name    : SscWordChunk
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T05:00:18.777632+00:00
-- url     : https://prove2.me/theorems/08364e4c-a93f-5ea3-8017-0732d1c46858
-- title:
--   Fixed-width reads from packed bit records
-- statement:
--   The reader returns a zero-padded field and leaves the unread suffix in the source.

import Definitions.hex_81.hex_2f.Def_SscWordArithmeticBounds

namespace Ssc.WordChunk

open WordCode WordCode.Block WordCode.Resources

abbrev src : Fin 5 := 0
abbrev width : Fin 5 := 1
abbrev dst : Fin 5 := 2
abbrev rev : Fin 5 := 3
abbrev count : Fin 5 := 4

def step : Block 5 := seq (WordArithmetic.select src (push rev)) (Block.tail src)
def loop : Block 5 := times count step
def program : Block 5 := series [clear rev,assign count width,loop,clear dst,moveRev rev dst]

/-- Read exactly n bits. Missing input positions give zero and the unread suffix stays in place. -/
def padded : ℕ → List Bool → List Bool
  | 0,_ => []
  | n+1,w => w.headD false::padded n w.tail

@[simp] theorem length (n : ℕ) (w : List Bool) : (padded n w).length=n := by
  induction n generalizing w <;> simp_all [padded]

theorem readPrefix (x y : List Bool) : padded x.length (x++y)=x := by induction x <;> simp_all [padded]

private theorem once (s : Store 5) :
    step.proc.result s src=(s src).tail ∧ step.proc.result s rev=(s src).headD false::s rev := by
  cases h : s src with
  | nil => simp [step,WordArithmetic.select,branch,seq,push,Block.tail,Proc.choose,h,show src≠rev by decide,show rev≠src by decide]
  | cons x xs => cases x <;> simp [step,WordArithmetic.select,branch,seq,push,Block.tail,Proc.choose,h,show src≠rev by decide,show rev≠src by decide]

private theorem afterReads (w : List Bool) (s : Store 5) (co : s count=w) :
    let t := loop.proc.result s
    t src=(s src).drop w.length ∧ t rev=(padded w.length (s src)).reverse++s rev ∧ t count=[] := by
  dsimp only
  induction w generalizing s with
  | nil =>
    have h := Proc.repeat_empty count step.proc (step.frame count (by decide)) s co
    change loop.proc.result s=s ∧ _ at h
    simp [h.1,padded,co]
  | cons b bs ih =>
    let a := Function.update s count bs
    let u := step.proc.result a
    have h := Proc.repeat_step count step.proc (step.frame count (by decide)) s b bs co
    change loop.proc.result s=loop.proc.result u ∧ _ at h
    have live : u count=bs := (step.frame _ (by decide) a).trans (by simp [a])
    have x : a src=s src := Function.update_of_ne (by decide) _ _
    have y : a rev=s rev := Function.update_of_ne (by decide) _ _
    obtain ⟨xs,rs⟩ := once a
    change u src=_ at xs
    change u rev=_ at rs
    rw [x] at xs rs; rw [y] at rs
    obtain ⟨t₁,t₂,t₃⟩ := ih u live
    rw [h.1,t₁,t₂,t₃,xs,rs]
    simp [padded,List.append_assoc,List.drop_tail]

theorem run (s : Store 5) :
    let t := program.proc.result s
    let n := (s width).length
    t dst=padded n (s src) ∧ t src=(s src).drop n ∧ t rev=[] ∧ t count=[] ∧ t width=s width := by
  let a := (assign count width).proc.result ((clear rev).proc.result s)
  have aa : a count=s width := by simp [a,assign,clear,show width≠rev by decide]
  have ax : a src=s src := by simp [a,assign,clear,show src≠count by decide,show src≠rev by decide]
  have ar : a rev=[] := by simp [a,assign,clear,show rev≠count by decide]
  let b := loop.proc.result a
  obtain ⟨one,two,three⟩ := afterReads _ a aa
  change b src=_ at one
  change b rev=_ at two
  change b count=[] at three
  rw [ax] at one two; simp only [ar,List.append_nil] at two
  have aw : a width=s width := by simp [a,assign,clear,show width≠count by decide,show width≠rev by decide]
  have bw : b width=s width := (loop.frame width (by decide) a).trans aw
  let c := (clear dst).proc.result b
  let t := (moveRev rev dst).proc.result c
  change t dst=_ ∧ t src=_ ∧ t rev=[] ∧ t count=[] ∧ t width=_
  simp (disch := decide) [t,c,moveRev,transfer,clear,one,two,three,bw] <;>
    simp (disch := decide) [Function.update_of_ne,one,two,three,bw]

theorem polynomial : Poly program :=
  poly_seq (clear_poly _) (poly_seq (assign_poly _ _) (poly_seq (times_poly _ _ _
    (poly_seq (branch_poly _ (push_poly _ _) (push_poly _ _) (push_poly _ _)) (tail_poly _))
    (growth_seq (branch_growth _ (push_growth _ _) (push_growth _ _) (push_growth _ _)) (tail_stable _)))
    (poly_seq (clear_poly _) (poly_seq (move_poly _ _ _) poly_skip))))

theorem stable : Stable program := by
  intro n s hn hs j
  obtain ⟨d,x,r,c,w⟩ := run s
  fin_cases j
  · change (program.proc.result s src).length≤n; rw [x,List.length_drop]; have := hs src; omega
  · change (program.proc.result s width).length≤n; rw [w]; exact hs width
  · change (program.proc.result s dst).length≤n; rw [d,length]; exact hs width
  · change (program.proc.result s rev).length≤n; rw [r]; simp
  · change (program.proc.result s count).length≤n; rw [c]; simp

end Ssc.WordChunk


