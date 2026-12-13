-- Prove2me | Definitions.hex_cd.hex_de.Def_DSubmissionAdaptiveNativeLinearCoverChoiceRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverChoiceRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:37:05.290147+00:00
-- url     : https://prove2.me/theorems/cdded04c-0633-57cc-ab6b-46991018b423
-- title:
--   D module Submission.AdaptiveNative.LinearCoverChoiceRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7c.hex_6b.Def_DSubmissionAdaptiveNativeLinearCoverScoreRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Commit the greedy coefficient in the growing linear cover

Only the affected row of the assignment needs a new bit tape. Each
candidate is scored on the same pending tuples. A strict improvement
selects one, and a tie selects zero, as in the abstract cover proof.
-/

namespace AdaptiveDFT.LinearCoverChoiceRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearCoverScoreRAM (Rows Bank DifferenceBank Pending totalScore totalCap totalScore_matches
  tupleCoefficients pendingTape coefficients row code)
open AdaptiveLinearCondition (State Difference put total)
noncomputable section

abbrev WriteArgs := p (p w (p w w)) Rows
abbrev ChooseInput := p (p w w) (p Rows DifferenceBank)
abbrev Both := p (p Rows Rows) DifferenceBank

def fst {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .snd)
def len {s u : Ty} (f : Prog false s (a u)) := Code.comp f (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork f i) (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) :=
  Code.comp (.fork f g) (.atom (.int o))
def distance {s : Ty} (f g : Prog false s w) :=
  op .add (op .sub f g) (op .sub g f)
def writeBit : Prog false (p (p (p w w) (a w)) w) w :=
  .ifz (distance (fst (fst (.atom .fst))) (.atom .snd))
    (snd (fst (.atom .fst))) (get (snd (.atom .fst)) (.atom .snd))
def writeRow : Prog false (p (p w w) (a w)) (a w) :=
  .tab (len (.atom .snd)) writeBit
def existing : Prog false (p WriteArgs w) (a w) :=
  get (snd (.atom .fst)) (.atom .snd)
def changeRow : Prog false (p WriteArgs w) (a w) :=
  .comp (.fork (snd (fst (.atom .fst))) existing) writeRow
def writeEntry : Prog false (p WriteArgs w) (a w) :=
  .ifz (distance (fst (fst (.atom .fst))) (.atom .snd)) changeRow existing

/-- Write one coefficient code, retaining the other row references. -/
def write : Prog false WriteArgs Rows := .tab (len (.atom .snd)) writeEntry

def makeCandidate (v : ℕ) : Prog false ChooseInput Rows :=
  .comp (.fork (.fork (fst (.atom .fst)) (.fork (snd (.atom .fst)) (.atom (.lit v))))
    (fst (.atom .snd))) write
def bothCandidates : Prog false ChooseInput Both :=
  .fork (.fork (makeCandidate 1) (makeCandidate 2)) (snd (.atom .snd))
def scoreZero : Prog false Both w :=
  .comp (.fork (fst (.atom .fst)) (.atom .snd)) totalScore
def scoreOne : Prog false Both w :=
  .comp (.fork (snd (.atom .fst)) (.atom .snd)) totalScore
def betterOne : Prog false Both w := op .lt scoreZero scoreOne
def pick : Prog false Both Rows := .ifz betterOne (fst (.atom .fst)) (snd (.atom .fst))
def chosenCell : Prog false ChooseInput w :=
  get (get (fst (.atom .snd)) (fst (.atom .fst))) (snd (.atom .fst))

def choose : Prog false ChooseInput Rows :=
  .ifz chosenCell (.comp bothCandidates pick) (fst (.atom .snd))

theorem seq {s t u : Ty} {f : Prog false s t} {g : Prog false t u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem pair {s t u : Ty} {f : Prog false s t} {g : Prog false s u}
    {x : s.T} {y : t.T} {z : u.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem tabulate {s u : Ty} (d : Prog false s w) (f : Prog false (p s w) u)
    (arg : s.T) (n c cap : ℕ) (out : ℕ → u.T) (charge : ℕ → ℕ)
    (hD : (run d arg).OK n c cap) (hN : n ≤ cap)
    (hF : ∀ i<n, (run f (arg,i)).OK (out i) (charge i) cap) :
    (run (.tab d f) arg).OK (Tape.tab n out)
      (c+(1+∑ i ∈ Finset.range n, (charge i+3)+(1+n))+1) cap :=
  (hD.pass (f := fun k => Bill.tab k u.blank fun i => run f (arg,i))
    (Bill.tab_ok charge n cap u.blank hN hF)).pay (Nat.zero_le cap)

theorem writeRow_ok (T : Tape ℕ) (j v cap : ℕ) (hc : T.len+j+4 ≤ cap) :
    (run writeRow ((j,v),T)).OK (T.set j v) (90*(T.len+1)) cap := by
  let y : (p (p w w) (a w)).T := ((j,v),T)
  have hcell (i : ℕ) (hi : i<T.len) :
      (run writeBit (y,i)).OK (if i=j then v else T.look i 0) 74 cap := by
    have hd : j-i+(i-j) ≤ cap := by omega
    by_cases he : i=j
    · subst i
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [writeBit, distance, op, fst, snd, y, run, Code.run, Atom.run, NOp.run,
          Bill.one, Bill.word, Bill.pass, Bill.pay]
    · have hz : ¬ (j-i=0 ∧ i-j=0) := by omega
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [writeBit, distance, op, fst, snd, get, y, run, Code.run, Atom.run, NOp.run,
          Bill.one, Bill.word, Bill.pass, Bill.pay, Ty.blank, he, hz]
      omega
  have hlen : (run (len (.atom .snd) : Prog false (p (p w w) (a w)) w) y).OK T.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, y, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
    omega
  have h := tabulate _ _ y T.len 3 cap _ _ hlen (by omega) hcell
  have he : Tape.tab T.len (fun i => if i=j then v else T.look i 0) = T.set j v := by
    apply Tape.ext_look (by rfl) 0
    intro i hi
    change i<T.len at hi
    simp [Tape.tab, hi, Tape.set, Tape.look]
  rw [he] at h
  exact h.mono (by simp; omega) le_rfl

set_option maxHeartbeats 500000 in
theorem write_ok (T : Bank) (i j v cap : ℕ) (hc : T.len+i+j+(row T i).len+8 ≤ cap) :
    (run write ((i,j,v),T)).OK (T.set i ((row T i).set j v))
      (140*(T.len+1)+100*((row T i).len+1)) cap := by
  let y : WriteArgs.T := ((i,j,v),T)
  let C := 100*((row T i).len+1)
  have hL (e : ℕ) (he : e<T.len) :
      (run writeEntry (y,e)).OK (if e=i then (row T i).set j v else row T e)
        (105+(if e=i then C else 0)) cap := by
    let test : Prog false (p WriteArgs w) w := distance (fst (fst (.atom .fst))) (.atom .snd)
    have ht : (run test (y,e)).OK (i-e+(e-i)) 42 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [test, distance, op, fst, y, run, Code.run, Atom.run,
        NOp.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
      omega
    let branch (k : ℕ) := if k=0 then run changeRow (y,e) else run existing (y,e)
    have hB : (branch (i-e+(e-i))).OK (if e=i then (row T i).set j v else row T e)
        (60+(if e=i then C else 0)) cap := by
      by_cases hx : e=i
      · subst e
        have hargs : (run (.fork (snd (fst (.atom .fst))) existing :
            Prog false (p WriteArgs w) (p (p w w) (a w))) (y,i)).OK ((j,v),row T i) 20 cap := by
          refine ⟨rfl, ?_, ?_, ?_⟩ <;>
            simp [existing, get, fst, snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
        have hrow := seq hargs (writeRow_ok (row T i) j v cap (by omega))
        simpa [branch, Nat.sub_self, changeRow] using
          hrow.mono (show 20+90*((row T i).len+1)+1 ≤ 60+C by dsimp [C]; omega) le_rfl
      · have hz : ¬ (i-e=0 ∧ e-i=0) := by omega
        refine ⟨?_, ?_, ?_, ?_⟩ <;>
          simp [branch, hx, hz, existing, get, snd, run, Code.run, Atom.run,
            Bill.one, Bill.pass, Bill.pay, row, Ty.blank, y]
    have hh := (ht.pass (f := branch) hB).pay (t := 1) (Nat.zero_le cap)
    exact hh.mono (by omega) le_rfl
  have hn : (run (len (.atom .snd) : Prog false WriteArgs w) y).OK T.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, y, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
    omega
  have h := tabulate _ _ y T.len 3 cap _ _ hn (by omega) hL
  have he : Tape.tab T.len (fun e => if e=i then (row T i).set j v else row T e) =
      T.set i ((row T i).set j v) := by
    apply Tape.ext_look (by rfl) (Tape.empty ℕ)
    intro e he
    change e<T.len at he
    simp [Tape.tab, he, Tape.set, Tape.look, row]
  rw [he] at h
  apply h.mono _ le_rfl
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul,
    Finset.sum_ite_eq']
  split <;> omega

theorem put_tape {s b : ℕ} (t : State s b) (i : Fin s) (j : Fin b)
    (v : AdaptiveLinearCover.Bit) :
    (tupleCoefficients t).set i.val ((row (tupleCoefficients t) i.val).set j.val (code (some v))) =
      tupleCoefficients (put t (i,j) v) := by
  have hrow : row (tupleCoefficients t) i.val = coefficients (t i) :=
    Tape.look_of_lt _ _ i.isLt
  rw [hrow]
  apply Tape.ext_look (by rfl) (Tape.empty ℕ)
  intro e he
  change e<s at he
  rw [Tape.look_of_lt _ _ he, Tape.look_of_lt _ _ he]
  by_cases h : e=i.val
  · simp only [Tape.set,h,ite_true,tupleCoefficients]
    apply Tape.ext_look (by rfl) 0
    intro p hp
    change p<b at hp
    rw [Tape.look_of_lt _ _ hp, Tape.look_of_lt _ _ hp]
    have hi : (⟨e,he⟩ : Fin s) = i := Fin.ext h
    subst e
    by_cases hj : (⟨p,hp⟩ : Fin b)=j
    · have hj' : p=j.val := congrArg Fin.val hj
      simp [coefficients,put,hj']
    · have hj' : p≠j.val := fun h => hj (Fin.ext h)
      simp [coefficients,put,hj,hj']
  · have hn : (⟨e,he⟩ : Fin s) ≠ i := fun h' => h (congrArg Fin.val h')
    simp [tupleCoefficients,Tape.set,put,h,hn]

theorem selected_cell {s b : ℕ} (t : State s b) (i : Fin s) (j : Fin b) :
    (row (tupleCoefficients t) i.val).look j.val 0 = code (t i j) := by
  have hrow : row (tupleCoefficients t) i.val = coefficients (t i) :=
    Tape.look_of_lt _ _ i.isLt
  rw [hrow]
  exact Tape.look_of_lt _ _ j.isLt

theorem candidate_ok {s b : ℕ} (t : State s b) (i : Fin s) (j : Fin b)
    (D : Pending) (v : AdaptiveLinearCover.Bit) (cap : ℕ)
    (hcap : 2*s+2*b+8 ≤ cap) :
    (run (makeCandidate (code (some v))) ((i.val,j.val),tupleCoefficients t,D)).OK
      (tupleCoefficients (put t (i,j) v)) (140*(s+1)+100*(b+1)+30) cap := by
  let x : ChooseInput.T := ((i.val,j.val),tupleCoefficients t,D)
  let vWord := code (some v)
  have hv : vWord ≤ 2 := by
    have h := v.val_lt
    dsimp [vWord,code]
    omega
  let init : Prog false ChooseInput WriteArgs :=
    .fork (.fork (fst (.atom .fst)) (.fork (snd (.atom .fst)) (.atom (.lit vWord))))
      (fst (.atom .snd))
  have hi : (run init x).OK ((i.val,j.val,vWord),tupleCoefficients t) 22 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [init, fst, snd, run, Code.run, Atom.run, Bill.one, Bill.word,
      Bill.pass, Bill.pay]
    omega
  have hh : (row (tupleCoefficients t) i.val).len = b := by
    have eq : row (tupleCoefficients t) i.val = coefficients (t i) :=
      Tape.look_of_lt _ _ i.isLt
    rw [eq]
    rfl
  have hb : (tupleCoefficients t).len+i.val+j.val+(row (tupleCoefficients t) i.val).len+8 ≤ cap := by
    rw [hh]
    change s+i.val+j.val+b+8 ≤ cap
    omega
  have hw := write_ok (tupleCoefficients t) i.val j.val vWord cap hb
  rw [put_tape t i j v, hh] at hw
  have hw' : (run write ((i.val,j.val,vWord),tupleCoefficients t)).OK
      (tupleCoefficients (put t (i,j) v)) (140*(s+1)+100*(b+1)) cap := hw
  exact (seq hi hw').mono (by omega) le_rfl

set_option maxHeartbeats 850000 in
/-- The recorded candidate scores and the tie break are those of the
checked conditional-expectation planner. The time bound charges both
passes over the supplied pending bank. -/
theorem choose_matches {s b : ℕ} (t : State s b) (i : Fin s) (j : Fin b)
    (U : Finset (Difference s b)) (order : Fin U.card ≃ U) :
    (run choose ((i.val,j.val),tupleCoefficients t,pendingTape order)).OK
      (tupleCoefficients (AdaptiveLinearCondition.choose t U (i,j)))
      (400*(U.card+1)*(s+1)*(b+1)+300*(s+1)+220*(b+1)+200)
      (totalCap s b U.card + s+b+12) := by
  let cap := totalCap s b U.card+s+b+12
  let x : ChooseInput.T := ((i.val,j.val),tupleCoefficients t,pendingTape order)
  let S₀ := put t (i,j) 0
  let S₁ := put t (i,j) 1
  let C₀ := tupleCoefficients S₀
  let C₁ := tupleCoefficients S₁
  let D := pendingTape order
  let z : Both.T := ((C₀,C₁),D)
  let toll := 200*(U.card+1)*(s+1)*(b+1)
  let wt := 2*toll+300*(s+1)+220*(b+1)+200
  have hs : 2*s+2*b+8 ≤ cap := by dsimp [cap,totalCap]; omega
  have hc : totalCap s b U.card ≤ cap := by dsimp [cap]; omega
  have h0 : (run (makeCandidate 1) x).OK C₀ (140*(s+1)+100*(b+1)+30) cap :=
    candidate_ok t i j D (0:AdaptiveLinearCover.Bit) cap hs
  have h1 : (run (makeCandidate 2) x).OK C₁ (140*(s+1)+100*(b+1)+30) cap :=
    candidate_ok t i j D (1:AdaptiveLinearCover.Bit) cap hs
  have hD : (run (snd (.atom .snd) : Prog false ChooseInput DifferenceBank) x).OK D 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have hBoth := pair (pair h0 h1) hD
  have arg0 : (run (.fork (fst (.atom .fst)) (.atom .snd) : Prog false Both LinearCoverScoreRAM.TotalInput)
      z).OK (C₀,D) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have arg1 : (run (.fork (snd (.atom .fst)) (.atom .snd) : Prog false Both LinearCoverScoreRAM.TotalInput)
      z).OK (C₁,D) 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  have sc0 : (run scoreZero z).OK (total S₀ U) (5+toll+1) cap :=
    seq arg0 ((totalScore_matches S₀ U order).mono le_rfl hc)
  have sc1 : (run scoreOne z).OK (total S₁ U) (5+toll+1) cap :=
    seq arg1 ((totalScore_matches S₁ U order).mono le_rfl hc)
  let vote := if total S₀ U < total S₁ U then 1 else 0
  have hv : vote ≤ cap := by dsimp [vote]; split <;> omega
  have hl : (run (.atom (.int .lt) : Prog false (p w w) w) (total S₀ U,total S₁ U)).OK vote 1 cap :=
    Bill.word_ok hv
  have htest : (run betterOne z).OK vote (2*toll+16) cap :=
    (seq (pair sc0 sc1) hl).mono (by omega) le_rfl
  let chosen := if total S₀ U < total S₁ U then C₁ else C₀
  let pickSide (n : ℕ) := if n=0 then run (fst (.atom .fst) : Prog false Both Rows) z
    else run (snd (.atom .fst) : Prog false Both Rows) z
  have hchoose : (pickSide vote).OK chosen 3 cap := by
    by_cases hlt : total S₀ U < total S₁ U <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [pickSide,vote,chosen,hlt,z,fst,snd,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hp : (run pick z).OK chosen (2*toll+20) cap := by
    have hn := (htest.pass (f := pickSide) hchoose).pay (t := 1) (Nat.zero_le cap)
    exact hn
  have hprepare : (run bothCandidates x).OK z (2*(140*(s+1)+100*(b+1)+30)+6) cap := by
    exact hBoth.mono (by omega) le_rfl
  have hread : (run chosenCell x).OK (code (t i j)) 22 cap := by
    have eq := selected_cell t i j
    rw [← eq]
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [chosenCell, get, fst, snd, run, Code.run, Atom.run,
      Bill.one, Bill.pass, Bill.pay]
  let branches (k : ℕ) := if k=0 then run (.comp bothCandidates pick) x
    else run (fst (.atom .snd) : Prog false ChooseInput Rows) x
  have hb : (branches (code (t i j))).OK (tupleCoefficients (AdaptiveLinearCondition.choose t U (i,j)))
      (wt-23) cap := by
    cases ht : t i j with
    | none =>
      have hh := seq hprepare hp
      have he : chosen = tupleCoefficients (AdaptiveLinearCondition.choose t U (i,j)) := by
        by_cases hlt : total S₀ U < total S₁ U
        · simp [AdaptiveLinearCondition.choose,ht,chosen,S₀,S₁,C₀,C₁,hlt]
        · simp [AdaptiveLinearCondition.choose,ht,chosen,S₀,S₁,C₀,C₁,hlt]
      rw [he] at hh
      simpa only [branches,ht,code,ite_true] using hh.mono (by dsimp [wt]; omega) le_rfl
    | some v =>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
        simp [branches,ht,code,AdaptiveLinearCondition.choose,fst,run,Code.run,Atom.run,
          Bill.one,Bill.pass,Bill.pay]
      dsimp [wt]
      omega
  have hwt : wt = 400*(U.card+1)*(s+1)*(b+1)+300*(s+1)+220*(b+1)+200 := by
    dsimp only [wt,toll]
    ring
  rw [← hwt]
  exact ((hread.pass (f := branches) hb).pay (t := 1) (Nat.zero_le cap)).mono (by dsimp [wt]; omega) le_rfl

abbrev FillInput := p (p w w) (p Rows DifferenceBank)
abbrev FillStep := p FillInput (p w Rows)

def dimensions : Prog false FillStep (p w w) := fst (.atom .fst)
def stepNumber : Prog false FillStep w := fst (.atom .snd)
def toChoice : Prog false FillStep ChooseInput :=
  .fork (.fork (op .div stepNumber (snd dimensions)) (op .mod stepNumber (snd dimensions)))
    (.fork (snd (.atom .snd)) (snd (snd (.atom .fst))))
def advance : Prog false FillStep Rows := .comp toChoice choose
def count : Prog false FillInput w :=
  op .mul (fst (.atom .fst)) (snd (.atom .fst))
def initial : Prog false FillInput Rows := fst (.atom .snd)

/-- Visit the coefficient bits in row-major order. The pending bank
stays fixed for one full greedy colouring pass. -/
def fill : Prog false FillInput Rows := .loop count initial advance

theorem fill_append {s b : ℕ} (U : Finset (Difference s b)) (a c : List (Fin s × Fin b))
    (t : State s b) :
    AdaptiveLinearCondition.fill U (a++c) t =
      AdaptiveLinearCondition.fill U c (AdaptiveLinearCondition.fill U a t) := by
  induction a generalizing t with
  | nil => rfl
  | cons p ps ih => exact ih _

def fillCap (s b n : ℕ) := s*b+totalCap s b n+s+b+20
def passWork (s b n : ℕ) := (s*b+1) *
  (400*(n+1)*(s+1)*(b+1)+300*(s+1)+220*(b+1)+280)

set_option maxHeartbeats 700000 in
theorem fill_matches {s b : ℕ} (t : State s b) (U : Finset (Difference s b))
    (order : Fin U.card ≃ U) :
    (run fill ((s,b),tupleCoefficients t,pendingTape order)).OK
      (tupleCoefficients (AdaptiveLinearCondition.fill U (AdaptiveLinearCondition.order s b) t))
      (passWork s b U.card) (fillCap s b U.card) := by
  let cap := fillCap s b U.card
  let x : FillInput.T := ((s,b),tupleCoefficients t,pendingTape order)
  let o := AdaptiveLinearCondition.order s b
  let stateAt (n : ℕ) := AdaptiveLinearCondition.fill U (o.take n) t
  let y (n : ℕ) := tupleCoefficients (stateAt n)
  let f (i : ℕ) (T : Bank) := run advance (x,i,T)
  let w := 400*(U.card+1)*(s+1)*(b+1)+300*(s+1)+220*(b+1)+200
  have hcap0 : totalCap s b U.card+s+b+12 ≤ cap := by dsimp [cap,fillCap]; omega
  have hcap1 : s*b ≤ cap := by dsimp [cap,fillCap]; omega
  have hcap2 : s+b ≤ cap := by dsimp [cap,fillCap]; omega
  have ho : o.length = s*b := by simp [o,AdaptiveLinearCondition.order]
  have hstep (n : ℕ) (hn : n < s*b) : (f n (y n)).OK (y (n+1)) (w+60) cap := by
    let idx := (finProdFinEquiv : Fin s × Fin b ≃ Fin (s*b)).symm ⟨n,hn⟩
    have hi : idx.1.val = n/b := rfl
    have hj : idx.2.val = n%b := rfl
    have hnum : o[n]'(by rwa [ho]) = idx := by
      simp [o,AdaptiveLinearCondition.order,idx]
    have hprefix : stateAt (n+1) = AdaptiveLinearCondition.choose (stateAt n) U idx := by
      dsimp [stateAt]
      rw [List.take_succ_eq_append_getElem (show n < o.length by rwa [ho]), hnum, fill_append]
      rfl
    have ha : (run toChoice (x,n,y n)).OK
        ((idx.1.val,idx.2.val),y n,pendingTape order) 48 cap := by
      have hdiv : n/b ≤ cap := (Nat.div_le_self n b).trans (hn.le.trans hcap1)
      have hmod : n%b ≤ cap := (Nat.mod_le n b).trans (hn.le.trans hcap1)
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [toChoice, op, stepNumber, dimensions, fst, snd, x, run, Code.run, Atom.run, NOp.run,
          Bill.one, Bill.word, Bill.pass, Bill.pay, hdiv, hmod]
    have hchoose := (choose_matches (stateAt n) idx.1 idx.2 U order).mono le_rfl hcap0
    rw [← hprefix] at hchoose
    exact (seq ha hchoose).mono (by change 48+w+1 ≤ _; omega) le_rfl
  have hn : (run count x).OK (s*b) 10 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [count,op,fst,snd,x,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,Bill.pay,hcap1]
  have hi : (run initial x).OK (y 0) 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [initial,fst,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have ht := Bill.native_steps_ok (v := y) (f := f) (fun _ => w+60) (s*b) cap hcap1 hstep
  let loop (n : ℕ) := (run initial x).pass fun T => Bill.steps T f n
  have h := (hn.pass (f := loop) (hi.pass ht)).pay (t := 1) (Nat.zero_le cap)
  have hy : y (s*b) = tupleCoefficients (AdaptiveLinearCondition.fill U o t) := by
    have hh : o.take (s*b) = o := List.take_of_length_le ho.le
    simp [y,stateAt,hh]
  rw [hy] at h
  have hw : passWork s b U.card = (s*b+1)*(w+80) := by
    dsimp [passWork,w]
  rw [hw]
  exact h.mono (by simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]; ring_nf; omega) le_rfl

end
end AdaptiveDFT.LinearCoverChoiceRAM


