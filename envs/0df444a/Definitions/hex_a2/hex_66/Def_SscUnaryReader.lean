-- Prove2me | Definitions.hex_a2.hex_66.Def_SscUnaryReader
-- name    : SscUnaryReader
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:57:21.145411+00:00
-- url     : https://prove2.me/theorems/a26693a4-40a4-5448-9d3b-ee32fcde7aa9
-- title:
--   Parsing a self-delimiting integer
-- statement:
--   A fixed stack program reads a unary field from the two-bit symbol stream, with exact time and a frame rule.

import Definitions.hex_b4.hex_cb.Def_SscWordRepeat

namespace Ssc.D1.UnaryReader

open Ssc.WordCode Ssc.WordCode.Proc

structure Slots (v : ℕ) where
  src : Fin v
  dst : Fin v
  flag : Fin v
  sd : src≠dst
  sf : src≠flag
  df : dst≠flag

def encoded (n : ℕ) (rest : List Bool) : List Bool := (unary n).flatMap symbolBits++rest

theorem zero_encoded (rest : List Bool) : encoded 0 rest=true::true::rest := rfl

theorem succ_encoded (n : ℕ) (rest : List Bool) :
    encoded (n+1) rest=true::false::encoded n rest := by
  simp [encoded,unary,List.replicate_succ,symbolBits]

def frame {v} (p : Slots v) (s : Store v) (input output active : List Bool) : Store v :=
  Function.update (Function.update (Function.update s p.src input) p.dst output) p.flag active

def step {v} (p : Slots v) : Proc v :=
  thenDo (tail p.src) (branch p.src (clear p.flag)
    (thenDo (tail p.src) (push p.dst true)) (thenDo (tail p.src) (clear p.flag)))

def measure {v} (p : Slots v) (s : Store v) := (s p.src).length+(s p.flag).length

theorem decreases {v} (p : Slots v) (s : Store v) (go : s p.flag≠[]) :
    measure p ((step p).result s)<measure p s := by
  have pos : 0<(s p.flag).length := by cases h : s p.flag <;> simp_all
  cases hx : s p.src with
  | nil => simp [measure,step,choose,hx,p.sf,p.df,Ne.symm p.sf,Ne.symm p.df,p.sd,Ne.symm p.sd] <;> omega
  | cons a xs =>
    cases xs with
    | nil => simp [measure,step,choose,hx,p.sf,p.df,Ne.symm p.sf,Ne.symm p.df,p.sd,Ne.symm p.sd] <;> omega
    | cons b ys =>
      cases b <;> simp [measure,step,choose,hx,p.sf,p.df,Ne.symm p.sf,Ne.symm p.df,p.sd,Ne.symm p.sd] <;> omega

def loop {v} (p : Slots v) : Proc v := whileNonempty p.flag (step p) (measure p) (decreases p)

def init {v} (p : Slots v) : Proc v := thenDo (clear p.dst) (thenDo (clear p.flag) (push p.flag true))

def program {v} (p : Slots v) : Proc v := thenDo (init p) (loop p)

@[simp] theorem fsrc {v} (p : Slots v) (s : Store v) (x y z : List Bool) : frame p s x y z p.src=x := by
  simp [frame,p.sf,p.sd]
@[simp] theorem fdst {v} (p : Slots v) (s : Store v) (x y z : List Bool) : frame p s x y z p.dst=y := by
  simp [frame,p.df]
@[simp] theorem fflag {v} (p : Slots v) (s : Store v) (x y z : List Bool) : frame p s x y z p.flag=z := by
  simp [frame]

private theorem next {v} (p : Slots v) (s : Store v) (rest d : List Bool) :
    let a := frame p s (true::false::rest) d [true]
    (step p).result a=frame p s rest (true::d) [true] ∧ (step p).bound a=10 := by
  dsimp only
  constructor
  · funext j
    by_cases x : j=p.src <;> by_cases y : j=p.dst <;> by_cases z : j=p.flag <;>
      simp_all [step,choose,fsrc,fdst,fflag,frame,p.sf,p.sd,p.df,Ne.symm p.sf,Ne.symm p.sd,Ne.symm p.df]
  · simp [step,choose,fsrc]

private theorem doneStep {v} (p : Slots v) (s : Store v) (rest d : List Bool) :
    let a := frame p s (true::true::rest) d [true]
    (step p).result a=frame p s rest d [] ∧ (step p).bound a=13 := by
  dsimp only
  constructor
  · funext j
    by_cases x : j=p.src <;> by_cases y : j=p.dst <;> by_cases z : j=p.flag <;>
      simp_all [step,choose,fsrc,fdst,fflag,frame,p.sf,p.sd,p.df,Ne.symm p.sf,Ne.symm p.sd,Ne.symm p.df]
  · simp [step,choose,fsrc,fflag,Ne.symm p.sf]

theorem consume {v} (p : Slots v) (s : Store v) (rest : List Bool) (n : ℕ) (d : List Bool) :
    let a := frame p s (encoded n rest) d [true]
    (loop p).result a=frame p s rest (List.replicate n true++d) [] ∧ (loop p).bound a=13*n+19 := by
  dsimp only
  induction n generalizing d with
  | zero =>
    have a := while_step p.flag (step p) (measure p) (decreases p) (frame p s (encoded 0 rest) d [true]) (by simp [fflag])
    change (loop p).result _=(loop p).result _ ∧ (loop p).bound _=_+3+(loop p).bound _ at a
    rw [zero_encoded] at a ⊢
    have up := doneStep p s rest d
    dsimp only at up
    rw [up.1,up.2] at a
    have halt := while_empty p.flag (step p) (measure p) (decreases p) (frame p s rest d []) (by simp [fflag])
    change (loop p).result _=_ ∧ (loop p).bound _=3 at halt
    simpa [halt.1,halt.2] using a
  | succ n ih =>
    have a := while_step p.flag (step p) (measure p) (decreases p) (frame p s (encoded (n+1) rest) d [true]) (by simp [fflag])
    change (loop p).result _=(loop p).result _ ∧ (loop p).bound _=_+3+(loop p).bound _ at a
    rw [succ_encoded] at a ⊢
    have up := next p s (encoded n rest) d
    dsimp only at up
    rw [up.1,up.2] at a
    have sub := ih (true::d)
    simp only [sub.1,sub.2] at a
    have rep : List.replicate n true++(true::d)=List.replicate (n+1) true++d := by
      rw [List.replicate_add]
      simp [List.append_assoc]
    rw [rep] at a
    exact ⟨a.1,by omega⟩

theorem read {v} (p : Slots v) (s : Store v) (n : ℕ) (rest : List Bool) (input : s p.src=encoded n rest) :
    (program p).result s=frame p s rest (List.replicate n true) [] ∧
    (program p).bound s=2*(s p.dst).length+2*(s p.flag).length+13*n+27 := by
  have start : (init p).result s=frame p s (encoded n rest) [] [true] := by
    funext j
    by_cases x : j=p.src <;> by_cases y : j=p.dst <;> by_cases z : j=p.flag <;>
      simp_all [init,frame,p.sf,p.sd,p.df,Ne.symm p.sf,Ne.symm p.sd,Ne.symm p.df]
  have cost : (init p).bound s=2*(s p.dst).length+2*(s p.flag).length+8 := by
    simp [init,Ne.symm p.df]; omega
  have data := consume p s rest n []
  dsimp only at data
  simp only [program,seq_result,seq_bound,start,cost,data.1,data.2,List.append_nil]
  exact ⟨trivial,by omega⟩

theorem preserves {v} (p : Slots v) {j : Fin v} (a : j≠p.src) (b : j≠p.dst) (c : j≠p.flag) :
    Preserves (program p) j := by
  apply keeps_then (keeps_then (keeps_clear b) (keeps_then (keeps_clear c) (keeps_push c true)))
  apply keeps_while
  exact keeps_then (keeps_tail a) (keeps_branch (keeps_clear c)
    (keeps_then (keeps_tail a) (keeps_push b true)) (keeps_then (keeps_tail a) (keeps_clear c)))

end Ssc.D1.UnaryReader


