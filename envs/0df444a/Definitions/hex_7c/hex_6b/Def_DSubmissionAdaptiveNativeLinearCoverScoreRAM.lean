-- Prove2me | Definitions.hex_7c.hex_6b.Def_DSubmissionAdaptiveNativeLinearCoverScoreRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverScoreRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:34:06.748219+00:00
-- url     : https://prove2.me/theorems/7c6b838d-67fd-50d2-a28a-c7fa6bb26c0d
-- title:
--   D module Submission.AdaptiveNative.LinearCoverScoreRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7c.hex_38.Def_DSubmissionAdaptiveNativeAdaptiveLinearCondition
import Definitions.hex_97.hex_84.Def_DSubmissionAdaptiveNativeCompatibility

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Integer scores for the deterministic linear-colour planner

A numeric coefficient is zero when unassigned, one for a committed zero,
and two for a committed one. A row stores the coefficients separately
from the bits of the difference letter. The evaluator scans the two
tapes once, counting unresolved active bits and committed active ones.
-/

namespace AdaptiveDFT.LinearCoverScoreRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty Finset
open AdaptiveLinearCover
noncomputable section

abbrev LetterInput := p (a w) (a w)
abbrev Counts := p w w
abbrev Scan := p LetterInput (p w Counts)

def fst {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .snd)
def len {s u : Ty} (f : Prog false s (a u)) := Code.comp f (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork f i) (.atom .look)
def op {s : Ty} (o : NOp) (f g : Prog false s w) :=
  Code.comp (.fork f g) (.atom (.int o))
def lit {s : Ty} (n : ℕ) : Prog false s w := .atom (.lit n)

def index : Prog false Scan w := fst (.atom .snd)
def args : Prog false Scan LetterInput := .atom .fst
def left : Prog false Scan w := get (fst args) index
def bit : Prog false Scan w := get (snd args) index
def acc : Prog false Scan Counts := snd (.atom .snd)
def addPending : Prog false Scan w := op .add (fst acc) (.ifz left bit (lit 0))
def addOnes : Prog false Scan w :=
  op .add (snd acc) (.ifz (op .sub (lit 2) left) bit (lit 0))
def step : Prog false Scan Counts := .fork addPending addOnes
def initial : Prog false LetterInput Counts := .fork (lit 0) (lit 0)
def scan : Prog false LetterInput Counts := .loop (len (.atom .fst)) initial step
def finish : Prog false Counts w :=
  .ifz (.atom .fst) (op .mul (lit 2) (op .mod (.atom .snd) (lit 2))) (lit 1)

def factor : Prog false LetterInput w := .comp scan finish

def pendingAt (t z : Tape ℕ) (i : ℕ) :=
  if t.look i 0 = 0 then z.look i 0 else 0
def oneAt (t z : Tape ℕ) (i : ℕ) :=
  if 2 ≤ t.look i 0 then z.look i 0 else 0
def counts (t z : Tape ℕ) (n : ℕ) :=
  (∑ i ∈ range n, pendingAt t z i, ∑ i ∈ range n, oneAt t z i)
def numericFactor (t z : Tape ℕ) :=
  let c := counts t z t.len
  if c.1 = 0 then 2*(c.2%2) else 1

def bitTape (z : Tape ℕ) := ∀ i < z.len, z.look i 0 ≤ 1

theorem counts_le (t z : Tape ℕ) {n : ℕ} (hz : bitTape z) (hn : n ≤ z.len) :
    (counts t z n).1 ≤ n ∧ (counts t z n).2 ≤ n := by
  have h (i : ℕ) (hi : i ∈ range n) := hz i ((mem_range.mp hi).trans_le hn)
  have h1 := sum_le_sum (g := fun (_ : ℕ) => (1:ℕ))
    (s := range n) (fun i hi => show pendingAt t z i ≤ 1 by unfold pendingAt; split <;> simp [h i hi])
  have h2 := sum_le_sum (g := fun (_ : ℕ) => (1:ℕ))
    (s := range n) (fun i hi => show oneAt t z i ≤ 1 by unfold oneAt; split <;> simp [h i hi])
  simpa [counts] using And.intro h1 h2

set_option maxHeartbeats 4000000 in
theorem factor_ok (t z : Tape ℕ) (hz : bitTape z) (hsize : z.len = t.len) :
    (run factor (t,z)).OK (numericFactor t z) (100*(t.len+1)) (t.len+4) := by
  let cap := t.len+4
  let f (i : ℕ) (c : Counts.T) := run step ((t,z),i,c)
  have hstep (i : ℕ) (hi : i < t.len) : (f i (counts t z i)).OK (counts t z (i+1)) 76 cap := by
    obtain ⟨hp,ho⟩ := counts_le t z hz (show i ≤ z.len by omega)
    simp only [counts, pendingAt, oneAt] at hp ho
    have hb := hz i (by omega)
    by_cases h2 : 2 ≤ t.look i 0 <;> by_cases h0 : t.look i 0 = 0 <;>
      refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [f, step, addPending, addOnes, acc, bit, left, args, index, fst, snd, get, op, lit,
        run, Code.run, Atom.run, NOp.run, Bill.one, Bill.word, Bill.pass, Bill.pay, Ty.blank,
        counts, pendingAt, oneAt, sum_range_succ, Nat.sub_eq_zero_iff_le, h0, h2] <;> omega
  have hs := Bill.native_steps_ok (v := counts t z) (f := f) (fun _ => 76) t.len cap (by omega) hstep
  have hn : (run (len (.atom .fst) : Prog false LetterInput w) (t,z)).OK t.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
    omega
  have hi : (run initial (t,z)).OK (counts t z 0) 3 cap := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [initial, counts, lit, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass]
  let loop (n : ℕ) := (run initial (t,z)).pass (fun c => Bill.steps c f n)
  have hscan : (run scan (t,z)).OK (counts t z t.len) (83*(t.len+1)) cap :=
    ((hn.pass (f := loop) (hi.pass hs)).pay (t := 1) (Nat.zero_le cap)).mono (by simp; omega) le_rfl
  have hfinish : (run finish (counts t z t.len)).OK (numericFactor t z) 16 cap := by
    have hq := Nat.mod_lt (counts t z t.len).2 (by decide : 0 < 2)
    by_cases hp : (counts t z t.len).1=0 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [finish, op, lit, run, Code.run, Atom.run, NOp.run, Bill.one, Bill.word, Bill.pass, Bill.pay,
        numericFactor, hp] <;>
      dsimp [cap] <;> omega
  exact ((hscan.pass (f := run finish) hfinish).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl

def code : Option Bit → ℕ
  | none => 0
  | some x => x.val+1

def coefficients {b : ℕ} (t : Fin b → Option Bit) : Tape ℕ := ⟨b, fun i => code (t i)⟩
def difference {b : ℕ} (z : Letter b) : Tape ℕ := ⟨b, fun i => (z i).val⟩

theorem readCoefficient {b : ℕ} (t : Fin b → Option Bit) (i : Fin b) :
    (coefficients t).look i.val 0 = code (t i) :=
  Tape.look_of_lt _ _ i.isLt

theorem readDifference {b : ℕ} (z : Letter b) (i : Fin b) :
    (difference z).look i.val 0 = (z i).val :=
  Tape.look_of_lt _ _ i.isLt

theorem difference_bits {b : ℕ} (z : Letter b) : bitTape (difference z) := by
  intro j hj
  change j < b at hj
  rw [readDifference z ⟨j,hj⟩]
  exact Nat.le_of_lt_succ (z ⟨j,hj⟩).val_lt

theorem binary : ∀ v : Bit, v = 0 ∨ v = 1 := by decide
theorem val_one : (1 : Bit).val = 1 := by decide
theorem one_ne_zero : (1 : Bit) ≠ 0 := by decide

theorem no_pending {b : ℕ} (t : Fin b → Option Bit) (z : Letter b) :
    (counts (coefficients t) (difference z) b).1 = 0 ↔
      ¬ AdaptiveLinearCondition.unresolved t z := by
  classical
  change (∑ i ∈ range b, pendingAt (coefficients t) (difference z) i) = 0 ↔ _
  rw [← Fin.sum_univ_eq_sum_range, Finset.sum_eq_zero_iff]
  unfold AdaptiveLinearCondition.unresolved
  push Not
  refine forall_congr' fun i => ?_
  simp only [mem_univ, true_implies, pendingAt, readCoefficient, readDifference]
  cases ht : t i with
  | none =>
    have h (v : Bit) : v.val = 0 ↔ v ≠ 1 := by
      rcases binary v with rfl|rfl <;> simp [val_one, Ne.symm one_ne_zero]
    simp [code,h]
  | some v => simp [code]

theorem committed_parity {b : ℕ} (t : Fin b → Option Bit) (z : Letter b) :
    (counts (coefficients t) (difference z) b).2 % 2 = (AdaptiveLinearCondition.parity t z).val := by
  change (∑ i ∈ range b, oneAt (coefficients t) (difference z) i) % 2 = _
  rw [← ZMod.val_natCast, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum]
  congr 1
  unfold AdaptiveLinearCondition.parity AdaptiveLinearCover.dot
  apply sum_congr rfl
  intro i hi
  simp only [oneAt, readCoefficient, readDifference]
  cases ht : t i with
  | none => simp [code]
  | some v =>
    rcases binary v with rfl|rfl <;> simp [code, val_one]

/-- The RAM factor is precisely the integer contribution in the proved
conditional-expectation rule, for any partial assignment. -/
theorem factor_matches {b : ℕ} (t : Fin b → Option Bit) (z : Letter b) :
    (run factor (coefficients t,difference z)).OK
      (AdaptiveLinearCondition.factor t z) (100*(b+1)) (b+4) := by
  classical
  have h := factor_ok (coefficients t) (difference z) (difference_bits z) rfl
  have eq : numericFactor (coefficients t) (difference z) = AdaptiveLinearCondition.factor t z := by
    unfold numericFactor AdaptiveLinearCondition.factor
    dsimp only [coefficients]
    change (if (counts (coefficients t) (difference z) b).1 = 0 then
      2*((counts (coefficients t) (difference z) b).2%2) else 1) = _
    rw [committed_parity]
    by_cases hp : AdaptiveLinearCondition.unresolved t z
    · have hn : (counts (coefficients t) (difference z) b).1 ≠ 0 :=
        fun hz => (no_pending t z).mp hz hp
      simp [hn,hp]
    · have hn := (no_pending t z).mpr hp
      rcases binary (AdaptiveLinearCondition.parity t z) with ha|ha <;>
        simp [hn,hp,ha,val_one, Ne.symm one_ne_zero]
  rw [eq] at h
  exact h

abbrev Rows := a (a w)
abbrev TupleInput := p Rows Rows
abbrev ProductStep := p TupleInput (p w w)
abbrev Bank := Tape (Tape ℕ)

def productIndex : Prog false ProductStep w := fst (.atom .snd)
def factorArgs : Prog false ProductStep LetterInput :=
  .fork (get (fst (.atom .fst)) productIndex) (get (snd (.atom .fst)) productIndex)
def timesFactor : Prog false ProductStep w :=
  op .mul (snd (.atom .snd)) (.comp factorArgs factor)

/-- One exact score for an entire difference tuple. -/
def tupleScore : Prog false TupleInput w :=
  .loop (len (.atom .fst)) (lit 1) timesFactor

def row (T : Bank) (i : ℕ) := T.look i (Tape.empty ℕ)
def tuplePrefix (T Z : Bank) (n : ℕ) :=
  ∏ i ∈ range n, numericFactor (row T i) (row Z i)

theorem numericFactor_le (t z : Tape ℕ) : numericFactor t z ≤ 2 := by
  dsimp only [numericFactor]
  have h := Nat.mod_lt (counts t z t.len).2 (by decide : 0 < 2)
  split <;> omega

theorem tuplePrefix_le (T Z : Bank) (n : ℕ) : tuplePrefix T Z n ≤ 2^n := by
  unfold tuplePrefix
  have h := Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i (_ : i ∈ range n) =>
    numericFactor_le (row T i) (row Z i))
  simpa only [prod_const, card_range] using h

theorem tupleScore_ok (T Z : Bank) (b cap : ℕ) (hcap : T.len+b+2^T.len+5 ≤ cap)
    (hfit : ∀ i < T.len, (row T i).len = b ∧ (row Z i).len = b ∧ bitTape (row Z i)) :
    (run tupleScore (T,Z)).OK (tuplePrefix T Z T.len) (150*(T.len+1)*(b+1)) cap := by
  have hpos : 0 < 2^T.len := Nat.pow_pos (by decide)
  have hsmall : b+4 ≤ cap := by omega
  have hncap : T.len ≤ cap := by omega
  have hunit : 1 ≤ cap := by omega
  let f (i p : ℕ) := run timesFactor ((T,Z),i,p)
  have hstep (i : ℕ) (hi : i<T.len) :
      (f i (tuplePrefix T Z i)).OK (tuplePrefix T Z (i+1)) (135*(b+1)) cap := by
    let u : ProductStep.T := ((T,Z),i,tuplePrefix T Z i)
    let v := numericFactor (row T i) (row Z i)
    have hf := hfit i hi
    have ha : (run factorArgs u).OK (row T i,row Z i) 24 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [factorArgs, productIndex, get, fst, snd, run, Code.run,
        Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hz := factor_ok (row T i) (row Z i) hf.2.2 (hf.2.1.trans hf.1.symm)
    rw [hf.1] at hz
    have hmul : tuplePrefix T Z i * v ≤ cap := by
      calc
        _ ≤ 2^i * 2 := Nat.mul_le_mul (tuplePrefix_le T Z i) (numericFactor_le ..)
        _ ≤ 2^T.len := by rw [← pow_succ]; exact Nat.pow_le_pow_right (by decide) hi
        _ ≤ cap := by omega
    let eval : Prog false ProductStep w := .comp factorArgs factor
    have hb : (run eval u).OK v (24+(100*(b+1))+1) cap :=
      (ha.pass (f := run factor) (hz.mono le_rfl hsmall)).pay (t := 1) (Nat.zero_le cap)
    have hp : (run (snd (.atom .snd) : Prog false ProductStep w) u).OK (tuplePrefix T Z i) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hn : (run (.atom (.int .mul) : Prog false (p w w) w) (tuplePrefix T Z i,v)).OK
        (tuplePrefix T Z (i+1)) 1 cap := by
      rw [show tuplePrefix T Z (i+1) = tuplePrefix T Z i*v by simp [tuplePrefix,prod_range_succ,v]]
      exact Bill.word_ok hmul
    have hpair := hp.pass
      (f := fun p => (run eval u).pass fun a => Bill.one (p,a))
      (hb.pass (Bill.one_ok (tuplePrefix T Z i,v) cap))
    exact ((hpair.pass (f := run (.atom (.int .mul))) hn).pay (t := 1)
      (Nat.zero_le cap)).mono (by omega) le_rfl
  have ht := Bill.native_steps_ok (v := tuplePrefix T Z) (f := f) (fun _ => 135*(b+1))
    T.len cap hncap hstep
  have hi : (Bill.word 1).OK (tuplePrefix T Z 0) 1 cap := by
    simpa [tuplePrefix] using (Bill.word_ok hunit)
  have hn : (run (len (.atom .fst) : Prog false TupleInput w) (T,Z)).OK T.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
    exact hncap
  let loop (n : ℕ) := (Bill.word 1).pass fun v => Bill.steps v f n
  exact ((hn.pass (f := loop) (hi.pass ht)).pay (t := 1) (Nat.zero_le cap)).mono
    (by simp only [sum_const,card_range,Nat.nsmul_eq_mul]; ring_nf; omega) le_rfl

def tupleCoefficients {s b : ℕ} (t : AdaptiveLinearCondition.State s b) : Bank :=
  ⟨s, fun i => coefficients (t i)⟩
def tupleDifference {s b : ℕ} (z : AdaptiveLinearCondition.Difference s b) : Bank :=
  ⟨s, fun i => difference (z i).val⟩

theorem tupleScore_matches {s b : ℕ} (t : AdaptiveLinearCondition.State s b)
    (z : AdaptiveLinearCondition.Difference s b) :
    (run tupleScore (tupleCoefficients t,tupleDifference z)).OK
      (AdaptiveLinearCondition.score t z) (150*(s+1)*(b+1)) (s+b+2^s+5) := by
  let T := tupleCoefficients t
  let Z := tupleDifference z
  have readT (i : Fin s) : row T i.val = coefficients (t i) :=
    Tape.look_of_lt _ _ i.isLt
  have readZ (i : Fin s) : row Z i.val = difference (z i).val :=
    Tape.look_of_lt _ _ i.isLt
  have hx : ∀ i < T.len, (row T i).len = b ∧ (row Z i).len = b ∧ bitTape (row Z i) := by
    intro i hi
    change i < s at hi
    rw [readT ⟨i,hi⟩,readZ ⟨i,hi⟩]
    exact ⟨rfl,rfl,difference_bits (z ⟨i,hi⟩).val⟩
  have hq := tupleScore_ok T Z b (s+b+2^s+5) le_rfl hx
  have he : tuplePrefix T Z s = AdaptiveLinearCondition.score t z := by
    unfold tuplePrefix AdaptiveLinearCondition.score
    rw [← Fin.prod_univ_eq_prod_range]
    apply prod_congr rfl
    intro i hi
    rw [readT,readZ]
    have hb := difference_bits (z i).val
    exact ((factor_ok (coefficients (t i)) (difference (z i).val) hb rfl).result.symm.trans
      (factor_matches (t i) (z i).val).result)
  change (run tupleScore (T,Z)).OK (tuplePrefix T Z s) _ _ at hq
  rw [he] at hq
  exact hq

abbrev DifferenceBank := a Rows
abbrev TotalInput := p Rows DifferenceBank
abbrev SumStep := p TotalInput (p w w)
abbrev Pending := Tape Bank

def tupleArgs : Prog false SumStep TupleInput :=
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) (fst (.atom .snd)))
def addScore : Prog false SumStep w :=
  op .add (snd (.atom .snd)) (.comp tupleArgs tupleScore)

/-- Sum the exact conditional scores on the supplied pending tuples. -/
def totalScore : Prog false TotalInput w := .loop (len (.atom .snd)) (lit 0) addScore

def pendingRow (D : Pending) (i : ℕ) := D.look i (Tape.empty _)
def sumPrefix (T : Bank) (D : Pending) (n : ℕ) :=
  ∑ i ∈ range n, tuplePrefix T (pendingRow D i) T.len
def totalCap (s b N : ℕ) := s+b+N+(N+1)*2^s+6

theorem sumPrefix_le (T : Bank) (D : Pending) (n : ℕ) :
    sumPrefix T D n ≤ n*2^T.len := by
  unfold sumPrefix
  calc
    _ ≤ ∑ _i ∈ range n, 2^T.len := sum_le_sum fun i _ => tuplePrefix_le T (pendingRow D i) T.len
    _ = _ := by simp

theorem totalScore_ok (T : Bank) (D : Pending) (b : ℕ)
    (hfit : ∀ j < D.len, ∀ i < T.len,
      (row T i).len = b ∧ (row (pendingRow D j) i).len = b ∧ bitTape (row (pendingRow D j) i)) :
    (run totalScore (T,D)).OK (sumPrefix T D D.len)
      (200*(D.len+1)*(T.len+1)*(b+1)) (totalCap T.len b D.len) := by
  let cap := totalCap T.len b D.len
  have hs : 0 < 2^T.len := Nat.pow_pos (by decide)
  have hm : D.len*2^T.len ≤ (D.len+1)*2^T.len := Nat.mul_le_mul_right _ (Nat.le_succ _)
  have hbase : 2^T.len ≤ (D.len+1)*2^T.len := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^T.len) (show 1 ≤ D.len+1 by omega)
  have hsCap : T.len+b+2^T.len+5 ≤ cap := by dsimp [cap,totalCap]; omega
  have hlenCap : D.len ≤ cap := by dsimp [cap,totalCap]; omega
  let f (i v : ℕ) := run addScore ((T,D),i,v)
  have hstep (i : ℕ) (hi : i<D.len) :
      (f i (sumPrefix T D i)).OK (sumPrefix T D (i+1)) (185*(T.len+1)*(b+1)) cap := by
    let args : SumStep.T := ((T,D),i,sumPrefix T D i)
    let v := tuplePrefix T (pendingRow D i) T.len
    have hA : (run tupleArgs args).OK (T,pendingRow D i) 15 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;>
        simp [tupleArgs, fst, snd, get, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    let calcTuple : Prog false SumStep w := .comp tupleArgs tupleScore
    have hT : (run calcTuple args).OK v (15+(150*(T.len+1)*(b+1))+1) cap :=
      (hA.pass (f := run tupleScore) (tupleScore_ok T _ b cap hsCap (hfit i hi))).pay
        (t := 1) (Nat.zero_le cap)
    have hPrev : (run (snd (.atom .snd) : Prog false SumStep w) args).OK (sumPrefix T D i) 3 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hn : sumPrefix T D (i+1) ≤ cap :=
      (sumPrefix_le T D _).trans ((Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hi)).trans (by
        dsimp [cap,totalCap]; omega))
    have hsum : (run (.atom (.int .add) : Prog false (p w w) w) (sumPrefix T D i,v)).OK
        (sumPrefix T D (i+1)) 1 cap := by
      have he : sumPrefix T D (i+1) = sumPrefix T D i + v := by simp [sumPrefix,sum_range_succ,v]
      rw [he] at hn ⊢
      exact Bill.word_ok hn
    have hp := hPrev.pass
      (f := fun p => (run calcTuple args).pass fun a => Bill.one (p,a))
      (hT.pass (Bill.one_ok (sumPrefix T D i,v) cap))
    exact ((hp.pass (f := run (.atom (.int .add))) hsum).pay (t := 1)
      (Nat.zero_le cap)).mono (by nlinarith) le_rfl
  have hl : (run (len (.atom .snd) : Prog false TotalInput w) (T,D)).OK D.len 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [len, run, Code.run, Atom.run, Bill.one, Bill.word, Bill.pass, Bill.pay]
    exact hlenCap
  have hi : (Bill.word 0).OK (sumPrefix T D 0) 1 cap := by
    simpa [sumPrefix] using Bill.word_ok (Nat.zero_le cap)
  have ht := Bill.native_steps_ok (v := sumPrefix T D) (f := f)
    (fun _ => 185*(T.len+1)*(b+1)) D.len cap hlenCap hstep
  let loop (n : ℕ) := (Bill.word 0).pass fun v => Bill.steps v f n
  exact ((hl.pass (f := loop) (hi.pass ht)).pay (t := 1) (Nat.zero_le cap)).mono
    (by simp only [sum_const,card_range,Nat.nsmul_eq_mul]; ring_nf; omega) le_rfl

def pendingTape {s b : ℕ} {U : Finset (AdaptiveLinearCondition.Difference s b)}
    (order : Fin U.card ≃ U) : Pending := ⟨U.card, fun i => tupleDifference (order i).val⟩

theorem totalScore_matches {s b : ℕ} (t : AdaptiveLinearCondition.State s b)
    (U : Finset (AdaptiveLinearCondition.Difference s b)) (order : Fin U.card ≃ U) :
    (run totalScore (tupleCoefficients t,pendingTape order)).OK
      (AdaptiveLinearCondition.total t U)
      (200*(U.card+1)*(s+1)*(b+1)) (totalCap s b U.card) := by
  let T := tupleCoefficients t
  let D := pendingTape order
  have readD (j : Fin U.card) : pendingRow D j.val = tupleDifference (order j).val :=
    Tape.look_of_lt _ _ j.isLt
  have readT (i : Fin s) : row T i.val = coefficients (t i) :=
    Tape.look_of_lt _ _ i.isLt
  have readZ (z : AdaptiveLinearCondition.Difference s b) (i : Fin s) :
      row (tupleDifference z) i.val = difference (z i).val :=
    Tape.look_of_lt _ _ i.isLt
  have fit (z : AdaptiveLinearCondition.Difference s b) :
      ∀ i < T.len, (row T i).len=b ∧ (row (tupleDifference z) i).len=b ∧
        bitTape (row (tupleDifference z) i) := by
    intro i hi
    change i < s at hi
    rw [readT ⟨i,hi⟩,readZ z ⟨i,hi⟩]
    exact ⟨rfl,rfl,difference_bits (z ⟨i,hi⟩).val⟩
  have hx : ∀ j < D.len, ∀ i < T.len,
      (row T i).len=b ∧ (row (pendingRow D j) i).len=b ∧ bitTape (row (pendingRow D j) i) := by
    intro j hj
    change j < U.card at hj
    rw [readD ⟨j,hj⟩]
    exact fit _
  have he : sumPrefix T D U.card = AdaptiveLinearCondition.total t U := by
    calc
      _ = ∑ j : Fin U.card, AdaptiveLinearCondition.score t (order j).val := by
        unfold sumPrefix
        rw [← Fin.sum_univ_eq_sum_range]
        apply sum_congr rfl
        intro j hj
        rw [readD]
        let z := (order j).val
        have ht := tupleScore_ok T (tupleDifference z) b (s+b+2^s+5) le_rfl (fit z)
        exact ht.result.symm.trans (tupleScore_matches t z).result
      _ = ∑ z : U, AdaptiveLinearCondition.score t z.val := Fintype.sum_equiv order _ _ (fun _ => rfl)
      _ = _ := (Finset.sum_subtype U (fun _ => Iff.rfl) (AdaptiveLinearCondition.score t)).symm
  have h := totalScore_ok T D b hx
  change (run totalScore (T,D)).OK (sumPrefix T D U.card) _ _ at h
  rw [he] at h
  exact h

end
end AdaptiveDFT.LinearCoverScoreRAM


