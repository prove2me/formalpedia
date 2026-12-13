-- Prove2me | Definitions.hex_ca.hex_16.Def_DSubmissionAdaptiveNativeLinearCoverTapRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverTapRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T19:00:09.381658+00:00
-- url     : https://prove2.me/theorems/ca169edb-e383-5911-8c9b-636820739367
-- title:
--   D module Submission.AdaptiveNative.LinearCoverTapRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7e.hex_cc.Def_DSubmissionAdaptiveNativeLinearCoverFamilyRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Read a first-hit tap from the computed colour history

The classifier returns zero before any successful round, and otherwise
the first separating round plus one. It uses the same integer score as the
greedy planner. Scanning this history is preparation work on label data.
-/

namespace AdaptiveDFT.LinearCoverTapRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveLinearCondition (Difference filled rounds family roundBudget values)
open AdaptiveLinearCover (separates firstHit)
open LinearCoverScoreRAM (Rows tupleCoefficients tupleDifference tupleScore)
open LinearCoverFamilyRAM (Colours history)
noncomputable section

abbrev Input := p Colours Rows
abbrev AtRound := p Input (p w w)

def fst {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .fst)
def snd {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .snd)
def lit {u : Ty} (n : ℕ) : Prog false u w := .atom (.lit n)
def get {u v : Ty} (f : Prog false u (a v)) (i : Prog false u w) :=
  Code.comp (.fork f i) (.atom .look)
def index : Prog false AtRound w := fst (.atom .snd)
def saved : Prog false AtRound w := snd (.atom .snd)
def args : Prog false AtRound LinearCoverScoreRAM.TupleInput :=
  .fork (get (fst (.atom .fst)) index) (snd (.atom .fst))
def score : Prog false AtRound w := args.comp tupleScore
def next : Prog false AtRound w :=
  .comp (.fork index (lit 1)) (.atom (.int .add))
def body : Prog false AtRound w :=
  .ifz saved (.ifz score (lit 0) next) saved
def size : Prog false Input w := .comp (.atom .fst) (.atom .len)

/-- Classify a difference without consults to the physical row data. -/
def classify : Prog false Input w := .loop size (lit 0) body

def firstCode {s b : ℕ} (z : Difference s b) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let seen := firstCode z i
    if seen = 0 then
      (by classical exact if separates (AdaptiveLinearCondition.forms (rounds Finset.univ i)) (values z)
        then i+1 else 0)
    else seen

theorem firstCode_bound {s b : ℕ} (z : Difference s b) (i : ℕ) : firstCode z i ≤ i := by
  classical
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [firstCode]
    split <;> (try split) <;> omega

theorem firstCode_zero {s b : ℕ} (z : Difference s b) (n : ℕ) :
    firstCode z n = 0 ↔
      ∀ i<n, ¬ separates (AdaptiveLinearCondition.forms (rounds Finset.univ i)) (values z) := by
  classical
  induction n with
  | zero => simp [firstCode]
  | succ n ih =>
    rw [firstCode]
    by_cases hp : firstCode z n = 0
    · rw [if_pos hp]
      constructor
      · intro h i hi
        rcases lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi|rfl
        · exact ih.mp hp i hi
        · intro hh
          rw [if_pos hh] at h
          omega
      · intro h
        rw [if_neg (h n (Nat.lt_succ_self _))]
    · rw [if_neg hp]
      exact ⟨fun h => (hp h).elim, fun h => (hp (ih.mpr fun i hi => h i (by omega))).elim⟩

theorem firstCode_unchanged {s b : ℕ} (z : Difference s b) (n i : ℕ)
    (h : firstCode z n ≠ 0) : firstCode z (n+i) = firstCode z n := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.add_succ,firstCode,ih,if_neg h]

theorem firstCode_matches {s b : ℕ} (z : Difference s b) (j : Fin (roundBudget b s))
    (hj : firstHit (family s b) j (values z)) : firstCode z (roundBudget b s) = j.val+1 := by
  classical
  have hz : firstCode z j.val = 0 :=
    (firstCode_zero z j.val).2 fun i hi => hj.2 ⟨i, hi.trans j.isLt⟩ hi
  have hh : firstCode z (j.val+1) = j.val+1 := by
    have h := hj.1
    change separates (AdaptiveLinearCondition.forms (rounds Finset.univ j.val)) (values z) at h
    rw [firstCode,if_pos hz,if_pos h]
  obtain ⟨rest,he⟩ := Nat.exists_eq_add_of_le j.isLt
  calc
    firstCode z (roundBudget b s) = firstCode z ((j.val+1)+rest) := congrArg (firstCode z) he
    _ = firstCode z (j.val+1) := firstCode_unchanged z (j.val+1) rest (by rw [hh]; omega)
    _ = j.val+1 := hh

theorem firstCode_iff {s b : ℕ} (z : Difference s b) (j : Fin (roundBudget b s)) :
    firstCode z (roundBudget b s) = j.val+1 ↔ firstHit (family s b) j (values z) := by
  refine ⟨?_, firstCode_matches z j⟩
  intro h
  obtain ⟨i,hi,_⟩ := AdaptiveLinearCondition.family_firstHit z
  have he := firstCode_matches z i hi
  have hj : i=j := Fin.ext (by omega)
  exact hj ▸ hi

theorem seq {u v t : Ty} {f : Prog false u v} {g : Prog false v t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

set_option maxHeartbeats 450000 in
theorem classify_ok {s b : ℕ} (z : Difference s b) (n : ℕ) :
    (run classify (history (Finset.univ : Finset (Difference s b)) n,tupleDifference z)).OK
      (firstCode z n)
      ((n+1)*(150*(s+1)*(b+1)+55)) (s+b+2^s+n+6) := by
  classical
  let cap := s+b+2^s+n+6
  have hN : n ≤ cap := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  let x : Input.T := (history (Finset.univ : Finset (Difference s b)) n,tupleDifference z)
  let f (i c : ℕ) := run body (x,i,c)
  have hstep (i : ℕ) (hi : i<n) :
      (f i (firstCode z i)).OK (firstCode z (i+1)) (150*(s+1)*(b+1)+48) cap := by
    let c := firstCode z i
    let y : AtRound.T := (x,i,c)
    let U := rounds (Finset.univ : Finset (Difference s b)) i
    have hcap : i+1 ≤ cap := hi.trans_le hN
    have hPrev : (run saved y).OK c 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [saved,snd,y,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
    have ha : (run args y).OK (tupleCoefficients (filled U),tupleDifference z) 18 cap := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [args,index,U,get,fst,snd,x,y,history,hi,run,Code.run,Atom.run,Bill.one,
          Bill.pass,Bill.pay,Tape.look_tab,Ty.blank]
    have hScore := seq ha ((LinearCoverScoreRAM.tupleScore_matches (filled U) z).mono le_rfl
      (show s+b+2^s+5≤cap by dsimp [cap]; omega))
    have hNext : (run next y).OK (i+1) 7 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [next,index,fst,lit,y,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hcap]
    let choose (r : ℕ) := if r=0 then Bill.word 0 else run next y
    have hn : 0 < 2^s := Nat.two_pow_pos _
    have hg : (choose (AdaptiveLinearCondition.score (filled U) z)).OK
        (if separates (AdaptiveLinearCondition.forms U) (values z) then i+1 else 0) 7 cap := by
      by_cases h : separates (AdaptiveLinearCondition.forms U) (values z)
      · simpa [choose,AdaptiveLinearCondition.final_score,h,ne_of_gt hn] using hNext
      · simpa [choose,AdaptiveLinearCondition.final_score,h] using
          (Bill.word_ok (Nat.zero_le cap)).mono (show 1 ≤ 7 by decide) le_rfl
    have hy : (run (.ifz score (lit 0) next) y).OK
        (if separates (AdaptiveLinearCondition.forms U) (values z) then i+1 else 0)
        (150*(s+1)*(b+1)+27) cap := by
      exact ((hScore.pass (f := choose) hg).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl
    let branch (r : ℕ) := if r=0 then run (.ifz score (lit 0) next) y else run saved y
    have hz : (branch c).OK (firstCode z (i+1)) (150*(s+1)*(b+1)+27) cap := by
      by_cases h : c=0
      · simpa only [branch,firstCode,← show c=firstCode z i from rfl,if_pos h] using hy
      · simpa only [branch,firstCode,← show c=firstCode z i from rfl,if_neg h] using
          hPrev.mono (by omega : 3≤150*(s+1)*(b+1)+27) le_rfl
    exact ((hPrev.pass (f := branch) hz).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl
  have hsize : (run size x).OK n 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [size,x,history,run,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hN]
  have hinit : (run (lit 0 : Prog false Input w) x).OK (firstCode z 0) 1 cap :=
    Bill.word_ok (Nat.zero_le _)
  have hsteps := Bill.native_steps_ok (v := firstCode z) (f := f) (fun _ => 150*(s+1)*(b+1)+48)
    n cap hN hstep
  let loop (i : ℕ) := (run (lit 0 : Prog false Input w) x).pass fun c => Bill.steps c f i
  exact (((hsize.pass (f := loop) (hinit.pass hsteps)).pay (t := 1)
    (Nat.zero_le cap)).mono (by
    simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]
    ring_nf
    omega) le_rfl)

abbrev AtTap := p w Input
abbrev Comparison := p w w
def roundPlusOne : Prog false AtTap w :=
  .comp (.fork (.atom .fst) (lit 1)) (.atom (.int .add))
def compareArgs : Prog false AtTap Comparison :=
  .fork (.comp (.atom .snd) classify) roundPlusOne
def distance : Prog false Comparison w :=
  .comp (.fork
    (.comp (.fork (.atom .fst) (.atom .snd)) (.atom (.int .sub)))
    (.comp (.fork (.atom .snd) (.atom .fst)) (.atom (.int .sub)))) (.atom (.int .add))
def equalScalar : Prog false Comparison sc :=
  .ifz distance (.atom .cone) (.atom (.cz .scalar))

/-- Return the scalar tap for the given round and translated difference. -/
def tap : Prog false AtTap sc := compareArgs.comp equalScalar

theorem tap_ok {s b : ℕ} (z : Difference s b) (j : Fin (roundBudget b s)) :
    (run tap (j.val,history (Finset.univ : Finset (Difference s b)) (roundBudget b s),
      tupleDifference z)).OK
      (if values z ∈ AdaptiveLinearCondition.hitTuples s b j then 1 else 0)
      ((roundBudget b s+1)*(150*(s+1)*(b+1)+55)+60)
      (s+b+2^s+roundBudget b s+6) := by
  classical
  let n := roundBudget b s
  let cap := s+b+2^s+n+6
  let input : Input.T := (history (Finset.univ : Finset (Difference s b)) n,tupleDifference z)
  let x : AtTap.T := (j.val,input)
  let c := firstCode z n
  have hc := firstCode_bound z n
  have hB : n ≤ cap := (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have hj := j.isLt
  change j.val < n at hj
  have hh : j.val+1 ≤ cap := hj.trans_le hB
  have h1 : (run (.atom .snd : Prog false AtTap Input) x).OK input 1 cap :=
    Bill.one_ok _ _
  have ha := seq h1 (classify_ok z n)
  have hb : (run roundPlusOne x).OK (j.val+1) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [roundPlusOne,x,lit,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,
        Bill.pass,Bill.pay,hh]
  let k := j.val+1
  have he : (run equalScalar (c,k)).OK (if c=k then (1:ℂ) else 0) 22 cap := by
    have hd : c-k+(k-c) ≤ cap := by
      have hC : c ≤ cap := hc.trans hB
      omega
    have hdist : (run distance (c,k)).OK (c-k+(k-c)) 13 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [distance,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,
          Bill.pay,hd]
    let branch (d : ℕ) : Bill ℂ := if d=0 then Bill.one 1 else Bill.one 0
    have heq : c-k+(k-c)=0 ↔ c=k := by omega
    have hbranch : (branch (c-k+(k-c))).OK (if c=k then (1:ℂ) else 0) 1 cap := by
      by_cases h : c=k
      · simpa only [branch,heq,if_pos h] using Bill.one_ok (1:ℂ) cap
      · simpa only [branch,heq,if_neg h] using Bill.one_ok (0:ℂ) cap
    exact ((hdist.pass (f := branch) hbranch).pay (t := 1) (Nat.zero_le cap)).mono
      (by decide) le_rfl
  have hargs : (run compareArgs x).OK (c,k)
      ((n+1)*(150*(s+1)*(b+1)+55)+8) cap := by
    have h := ha.pass (f := fun r => (run roundPlusOne x).pass fun i => Bill.one (r,i))
      (hb.pass (Bill.one_ok (c,k) cap))
    exact h.mono (by omega) le_rfl
  have heq : c=k ↔ values z ∈ AdaptiveLinearCondition.hitTuples s b j :=
    (firstCode_iff z j).trans (AdaptiveLinearCondition.hitTuples_iff j _).symm
  exact (seq hargs (by simpa only [heq] using he)).mono (by
    change (n+1)*(150*(s+1)*(b+1)+55)+8+22+1 ≤
      (n+1)*(150*(s+1)*(b+1)+55)+60
    omega) le_rfl

end
end AdaptiveDFT.LinearCoverTapRAM


