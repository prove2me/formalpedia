-- Prove2me | Definitions.hex_bb.hex_aa.Def_SscRepeatedProgram
-- name    : SscRepeatedProgram
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:58:26.892683+00:00
-- url     : https://prove2.me/theorems/bbaa59eb-e6b8-59f8-a5d0-5158f7438a41
-- title:
--   Repeated calls with bounded working storage
-- statement:
--   A finite controller returns from a fixed program, checks a designated stack and either restarts or halts.

import Definitions.hex_77.hex_aa.Def_SscWordResourceBounds

namespace Ssc.StackCode

private def inLoop {Q : Type} : Op Q → Op (Option Q)
  | .push x q => .push x (some q)
  | .peek a b c => .peek (some a) (some b) (some c)
  | .pop a b c => .pop (some a) (some b) (some c)

/-- When the body returns, inspect the selected stack. An empty stack terminates the
outer loop. A nonempty stack restarts the same finite instruction table. -/
def repeatTable {k : ℕ} {Q : Type} (P : Program k Q) (entry : Q) (test : Fin k) :
    Program k (Option Q)
  | none => .halt
  | some q => match P q with
    | .halt => .access test (.peek none (some entry) (some entry))
    | .jump next => .jump (some next)
    | .access i op => .access i (inLoop op)

theorem Run.concatenate {k} {Q : Type} {P : Program k Q} {B t u : ℕ} {a b c : Q × Banks k}
    (run : Run P B a t b) (more : Run P B b u c) : Run P B a (t+u) c := by
  induction run with
  | stop => simpa using more
  | next bounded step tail ih => simpa [Nat.succ_add] using Run.next bounded step (ih more)

theorem Run.endSize {k} {Q : Type} {P : Program k Q} {B t : ℕ} {a b : Q × Banks k}
    (run : Run P B a t b) : (pack b.2).length≤B := by
  induction run with
  | stop _ h => exact h
  | next _ _ _ ih => exact ih

private def embed {k} {Q : Type} (c : Q × Banks k) : Option Q × Banks k := (some c.1,c.2)

private theorem embedAct {k} {Q : Type} (i : Fin k) (op : Op Q) (s : Banks k) :
    act i (inLoop op) s=embed (act i op s) := by
  cases op with
  | push => rfl
  | peek a b c => cases h : s i with
    | nil => simp [inLoop,embed,act,h]
    | cons x xs => cases x <;> simp [inLoop,embed,act,h]
  | pop a b c => cases h : s i with
    | nil => simp [inLoop,embed,act,h]
    | cons x xs => cases x <;> simp [inLoop,embed,act,h]

private theorem embedStep {k} {Q : Type} (P : Program k Q) (entry : Q) (test : Fin k)
    {a b : Q × Banks k} (h : exec P a=some b) :
    exec (repeatTable P entry test) (embed a)=some (embed b) := by
  obtain ⟨q,s⟩ := a
  cases code : P q with
  | halt => simp [exec,code] at h
  | jump d => have eq : (d,s)=b := by simpa [exec,code] using h
              subst b; simp [exec,embed,repeatTable,code]
  | access i op => have eq : act i op s=b := by simpa [exec,code] using h
                   subst b; simp [exec,embed,repeatTable,code,embedAct]

theorem embedRun {k} {Q : Type} {P : Program k Q} (entry : Q) (test : Fin k)
    {a b : Q × Banks k} {B t} (run : Run P B a t b) :
    Run (repeatTable P entry test) B (some a.1,a.2) t (some b.1,b.2) := by
  induction run with
  | stop _ hb => exact Run.stop _ hb
  | next hb step tail ih => exact Run.next hb (embedStep P entry test step) ih

theorem repeatTest {k} {Q : Type} (P : Program k Q) (entry finish : Q) (test : Fin k) (s : Banks k)
    (return_ : P finish=.halt) :
    exec (repeatTable P entry test) (some finish,s)=some (if (s test).isEmpty then none else some entry,s) := by
  cases h : s test with
  | nil => simp [exec,repeatTable,return_,act,h]
  | cons x xs => cases x <;> simp [exec,repeatTable,return_,act,h]

end Ssc.StackCode

namespace Ssc.WordCode

open StackCode OAI.Algorithms.SubexponentialSAT

/-- Only the logical words at the start of each round and the duration of one round
are bounded. The number of rounds can grow faster than every polynomial. -/
inductive Rounds {v} (p : Proc v) (test : Fin v) (width cost : ℕ) : Store v → ℕ → Store v → Prop
  | finish {s} (size : Resources.Fits s width) (time : p.bound s≤cost) (stops : p.result s test=[]) :
      Rounds p test width cost s 1 (p.result s)
  | more {s n out} (size : Resources.Fits s width) (time : p.bound s≤cost) (continues : p.result s test≠[])
      (rest : Rounds p test width cost (p.result s) n out) : Rounds p test width cost s (n+1) out

theorem rawStore {k} (word : List Symbol) :
    ListRegisterProgram.wordStore (initialBanks k word)=initialBanks (k+3) word := by
  have firstOnly {m} (j : Fin (m+1)) : initialBanks m word j=if j=0 then word.flatMap symbolBits else [] := by
    refine Fin.cases ?_ (fun i => ?_) j <;> simp [initialBanks]
  funext i
  refine Fin.addCases (m:=k+1) (n:=3) ?_ ?_ i
  · intro j
    change ListRegisterProgram.wordStore (initialBanks k word) (ListRegisterProgram.port j)=_
    rw [ListRegisterProgram.wordStore_port,firstOnly,firstOnly]
    by_cases h : j=0
    · subst j; simp [Fin.ext_iff]
    · have ne : (Fin.castAdd 3 j : Fin (k+3+1))≠0 := by
        intro eq; apply h; apply Fin.ext; simpa using congrArg Fin.val eq
      simp [h,ne]
  · intro j
    change ListRegisterProgram.wordStore (initialBanks k word) (ListRegisterProgram.temp (k+1) j)=_
    rw [ListRegisterProgram.wordStore_temp,firstOnly]
    have ne : (Fin.natAdd (k+1) j : Fin (k+3+1))≠0 := by
      intro eq; have h := congrArg Fin.val eq; simp at h
    simp [ne]

theorem packedSize {v n} (s : Store v) (fit : Resources.Fits s n) :
    (pack (ListRegisterProgram.wordStore s)).length≤(v+3)*(n+1) := by
  rw [BitControl.wordSize]
  have bound (i : Fin (v+3)) : (ListRegisterProgram.wordStore s i).length≤n := by
    refine Fin.addCases (m:=v) (n:=3) ?_ ?_ i
    · intro j
      change (ListRegisterProgram.wordStore s (ListRegisterProgram.port j)).length≤n
      simpa using fit j
    · intro j
      change (ListRegisterProgram.wordStore s (ListRegisterProgram.temp v j)).length≤n
      simp
  have sums := Finset.sum_le_sum (s:=Finset.univ) (fun j _ => bound j)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] at sums
  rw [Nat.mul_succ]
  omega

end Ssc.WordCode


