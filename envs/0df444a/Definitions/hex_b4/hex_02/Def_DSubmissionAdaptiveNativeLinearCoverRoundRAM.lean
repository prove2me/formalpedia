-- Prove2me | Definitions.hex_b4.hex_02.Def_DSubmissionAdaptiveNativeLinearCoverRoundRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverRoundRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:37:33.810664+00:00
-- url     : https://prove2.me/theorems/b4029a99-890f-5c12-8358-9f12d83f9780
-- title:
--   D module Submission.AdaptiveNative.LinearCoverRoundRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_cd.hex_de.Def_DSubmissionAdaptiveNativeLinearCoverChoiceRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # A complete greedy colouring pass and its separation flags

Start with every coefficient unassigned. Commit the entire colouring
on the supplied pending tuples, then evaluate the separation decision
for each of them. The emitted flags determine which tuples first hit
in this pass and which remain pending.
-/

namespace AdaptiveDFT.LinearCoverRoundRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open LinearCoverScoreRAM (Rows DifferenceBank coefficients tupleCoefficients tupleDifference
  pendingTape Pending tupleScore tupleScore_matches)
open AdaptiveLinearCondition (Difference filled hit)
noncomputable section

abbrev Input := p (p w w) DifferenceBank
abbrev Prepared := p Rows DifferenceBank
abbrev Output := p Rows (a w)
abbrev AtTuple := p Prepared w

def fst {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .fst)
def snd {s u v : Ty} (f : Prog false s (p u v)) := Code.comp f (.atom .snd)
def len {s u : Ty} (f : Prog false s (a u)) := Code.comp f (.atom .len)
def get {s u : Ty} (f : Prog false s (a u)) (i : Prog false s w) :=
  Code.comp (.fork f i) (.atom .look)
def blankCell : Prog false (p (p Input w) w) w := .atom (.lit 0)
def blankRow : Prog false (p Input w) (a w) :=
  .tab (snd (fst (.atom .fst))) blankCell
def blanks : Prog false Input Rows := .tab (fst (.atom .fst)) blankRow
def fromEmpty : Prog false Input Rows :=
  .comp (.fork (.atom .fst) (.fork blanks (.atom .snd))) LinearCoverChoiceRAM.fill
def tupleArgs : Prog false AtTuple LinearCoverScoreRAM.TupleInput :=
  .fork (fst (.atom .fst)) (get (snd (.atom .fst)) (.atom .snd))
def scored : Prog false AtTuple w := .comp tupleArgs tupleScore
def flag : Prog false AtTuple w := .ifz scored (.atom (.lit 0)) (.atom (.lit 1))
def flags : Prog false Prepared (a w) := .tab (len (.atom .snd)) flag

def colour : Prog false Input Output :=
  .comp (.fork fromEmpty (.atom .snd)) (.fork (.atom .fst) flags)

def marks {s b : ℕ} {U : Finset (Difference s b)} (order : Fin U.card ≃ U) : Tape ℕ :=
  by classical exact ⟨U.card, fun i => if (order i).val ∈ hit U then 1 else 0⟩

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

theorem blank_ok (s b cap : ℕ) (D : Pending) (hc : s+b+4 ≤ cap) :
    (run blanks ((s,b),D)).OK (tupleCoefficients (fun (_ : Fin s) (_ : Fin b) => none))
      (30*(s+1)*(b+1)) cap := by
  let x : Input.T := ((s,b),D)
  have hrow (i : ℕ) (_hi : i<s) :
      (run blankRow (x,i)).OK (Tape.tab b fun _ => 0) (18*(b+1)) cap := by
    let width : Prog false (p Input w) w := snd (fst (.atom .fst))
    have hw : (run width (x,i)).OK b 5 cap := by
      refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [width, snd, fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
    have hcell (j : ℕ) (_hj : j<b) : (run blankCell ((x,i),j)).OK 0 1 cap :=
      Bill.word_ok (Nat.zero_le _)
    exact (tabulate width blankCell (x,i) b 5 cap _ _ hw (by omega) hcell).mono
      (by simp; omega) le_rfl
  have hn : (run (fst (.atom .fst) : Prog false Input w) x).OK s 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [fst, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  exact (tabulate _ _ x s 3 cap _ _ hn (by omega) hrow).mono
    (by simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]; ring_nf; omega) le_rfl

theorem flags_ok {s b : ℕ} (U : Finset (Difference s b))
    (order : Fin U.card ≃ U) (cap : ℕ)
    (hcap : s+b+2^s+U.card+6 ≤ cap) :
    (run flags (tupleCoefficients (filled U),pendingTape order)).OK (marks order)
      ((U.card+1)*(150*(s+1)*(b+1)+35)) cap := by
  classical
  let T := tupleCoefficients (filled U)
  let D := pendingTape order
  let y : Prepared.T := (T,D)
  have hpos : 0 < 2^s := Nat.pow_pos (by decide)
  have hc : s+b+2^s+5 ≤ cap := by omega
  have hn : U.card ≤ cap := by omega
  have hf (i : ℕ) (hi : i<U.card) :
      (run flag (y,i)).OK (if (order ⟨i,hi⟩).val ∈ hit U then 1 else 0)
        (150*(s+1)*(b+1)+26) cap := by
    let z := (order ⟨i,hi⟩).val
    have hz : D.look i (Tape.empty _) = tupleDifference z := Tape.look_of_lt _ _ hi
    have ha : (run tupleArgs (y,i)).OK (T,tupleDifference z) 18 cap := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [tupleArgs, fst, snd, get, y, run, Code.run, Atom.run,
        Bill.one, Bill.pass, Bill.pay, Ty.blank, hz]
    have h := seq ha (g := tupleScore) ((tupleScore_matches (filled U) z).mono le_rfl hc)
    have hzU : z ∈ U := (order ⟨i,hi⟩).property
    have hzScore : AdaptiveLinearCondition.score (filled U) z = 0 ↔ z ∉ hit U := by
      rw [AdaptiveLinearCondition.final_score, hit, Finset.mem_filter]
      by_cases hs : AdaptiveLinearCover.separates (AdaptiveLinearCondition.forms U)
          (AdaptiveLinearCondition.values z) <;> simp [hs, hzU]
    let branch (n : ℕ) := if n=0 then Bill.word 0 else Bill.word 1
    have hb : (branch (AdaptiveLinearCondition.score (filled U) z)).OK
        (if z∈hit U then 1 else 0) 1 cap := by
      by_cases hc : z∈hit U
      · have hs : AdaptiveLinearCondition.score (filled U) z ≠ 0 :=
          fun h => (hzScore.mp h) hc
        simpa only [branch,if_neg hs,if_pos hc] using
          Bill.word_ok (show 1 ≤ cap by omega)
      · have hs := hzScore.mpr hc
        simpa only [branch,if_pos hs,if_neg hc] using Bill.word_ok (Nat.zero_le cap)
    exact ((h.pass (f := branch) hb).pay (t := 1) (Nat.zero_le cap)).mono (by omega) le_rfl
  have hl : (run (len (.atom .snd) : Prog false Prepared w) y).OK U.card 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [len,y,run,Code.run,Atom.run,Bill.one,Bill.word,Bill.pass,Bill.pay,D,pendingTape,hn]
  have hf' (i : ℕ) (hi : i<U.card) :
      (run flag (y,i)).OK ((marks order).look i 0) (150*(s+1)*(b+1)+26) cap := by
    rw [Tape.look_of_lt _ _ hi]
    exact hf i hi
  have hh := tabulate _ _ y U.card 3 cap _ _ hl hn hf'
  have he : Tape.tab U.card (fun i => (marks order).look i 0) = marks order := by
    apply Tape.ext_look (by rfl) 0
    intro i hi
    change i<U.card at hi
    rw [Tape.look_tab,if_pos hi]
  rw [he] at hh
  exact hh.mono (by simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]; ring_nf; omega) le_rfl

/-- One compiled round returns the exact abstract greedy colouring and
marks precisely the members of its first-hit set on this pending bank. -/
theorem colour_ok {s b : ℕ} (U : Finset (Difference s b)) (order : Fin U.card ≃ U) :
    (run colour ((s,b),pendingTape order)).OK
      (tupleCoefficients (filled U),marks order)
      (LinearCoverChoiceRAM.passWork s b U.card + 30*(s+1)*(b+1) +
        (U.card+1)*(150*(s+1)*(b+1)+35)+20) (LinearCoverChoiceRAM.fillCap s b U.card) := by
  let cap := LinearCoverChoiceRAM.fillCap s b U.card
  let D := pendingTape order
  let x : Input.T := ((s,b),D)
  let T := tupleCoefficients (filled U)
  have hs : s+b+2^s+U.card+6 ≤ cap := by
    have hp : 2^s ≤ (U.card+1)*2^s := by
      simpa only [one_mul] using Nat.mul_le_mul_right (2^s) (show 1 ≤ U.card+1 by omega)
    dsimp [cap,LinearCoverChoiceRAM.fillCap,LinearCoverScoreRAM.totalCap]
    omega
  have hzero : s+b+4 ≤ cap := by
    exact (show s+b+4 ≤ s+b+2^s+U.card+6 by
      have hp : 0 < 2^s := Nat.pow_pos (by decide)
      omega).trans hs
  have hb := blank_ok s b cap D hzero
  have hd : (run (.atom .snd : Prog false Input DifferenceBank) x).OK D 1 cap := Bill.one_ok _ _
  have hdim : (run (.atom .fst : Prog false Input (p w w)) x).OK (s,b) 1 cap := Bill.one_ok _ _
  have hf := LinearCoverChoiceRAM.fill_matches (fun _ _ => none) U order
  have hcolour := seq (pair hdim (pair hb hd)) (g := LinearCoverChoiceRAM.fill) hf
  have hflag := flags_ok U order cap hs
  have hFirst : (run (.atom .fst : Prog false Prepared Rows) (T,D)).OK T 1 cap :=
    Bill.one_ok _ _
  exact (seq (pair hcolour hd) (pair hFirst hflag)).mono (by omega) le_rfl

end
end AdaptiveDFT.LinearCoverRoundRAM


