-- Prove2me | Definitions.hex_7d.hex_c6.Def_DSubmissionAdaptiveNativeLinearCoverInitialRAM
-- name    : DSubmissionAdaptiveNativeLinearCoverInitialRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:35:51.593287+00:00
-- url     : https://prove2.me/theorems/7dc6f69b-9812-5975-b96b-986fe918a8b0
-- title:
--   D module Submission.AdaptiveNative.LinearCoverInitialRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7c.hex_6b.Def_DSubmissionAdaptiveNativeLinearCoverScoreRAM
import Definitions.hex_9f.hex_24.Def_DSubmissionRippleRoleMoves

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Initial difference bank for the linear cover

The outer address uses radix `2^b-1`. Each digit is the index of a
nonzero letter, obtained by adding one before extracting its binary
coordinates. There is one entry for each difference tuple and no
enumeration of ordered label pairs.
-/

namespace AdaptiveDFT.LinearCoverInitialRAM
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.RAM.Ty
open AdaptiveLinearCover (Letter)
open AdaptiveLinearCondition (Difference)
open LinearCoverScoreRAM (Rows DifferenceBank pendingTape tupleDifference difference)
noncomputable section

theorem loc_zero (b : ℕ) : (Binary.bits b).loc (0 : Letter b) = 0 := by
  rw [Binary.bits_loc]
  simp

def letters (b : ℕ) : Layout {v : Letter b // v ≠ 0} where
  n := 2^b-1
  loc := fun v => (Binary.bits b).loc v.val - 1
  bd := by
    intro v
    have h := (Binary.bits b).bd v.val
    have hp : (Binary.bits b).loc v.val ≠ 0 :=
      fun he => v.property ((Binary.bits b).inj (he.trans (loc_zero b).symm))
    change (Binary.bits b).loc v.val < 2^b at h
    omega
  inj := by
    intro v w h
    change (Binary.bits b).loc v.val - 1 = (Binary.bits b).loc w.val - 1 at h
    have positive (v : {v : Letter b // v ≠ 0}) : (Binary.bits b).loc v.val ≠ 0 :=
      fun he => v.property ((Binary.bits b).inj (he.trans (loc_zero b).symm))
    have hv := positive v
    have hw := positive w
    exact Subtype.ext ((Binary.bits b).inj (by omega))
  onto := by
    intro j
    have hj : j.val < 2^b-1 := j.isLt
    obtain ⟨v,hv⟩ := (Binary.bits b).onto ⟨j.val+1, by rw [Binary.bits_len]; omega⟩
    have hn : v ≠ 0 := by
      intro he
      rw [he,loc_zero] at hv
      exact Nat.succ_ne_zero j.val hv.symm
    exact ⟨⟨v,hn⟩, by change (Binary.bits b).loc v - 1 = j.val; rw [hv]; simp⟩

def tuples (s b : ℕ) : Layout (Difference s b) :=
  (Layout.std s).digits (letters b)

theorem tuples_len (s b : ℕ) : (tuples s b).n = (2^b-1)^s := rfl
theorem univ_card (s b : ℕ) :
    (Finset.univ : Finset (Difference s b)).card = (tuples s b).n := by
  rw [Finset.card_univ, AdaptiveLinearCondition.difference_count, tuples_len]

/-- The mixed-radix order used by the initial tape. -/
def order (s b : ℕ) : Fin (Finset.univ : Finset (Difference s b)).card ≃
    (Finset.univ : Finset (Difference s b)) :=
  (finCongr (univ_card s b)).trans
    ((tuples s b).index.symm.trans (Equiv.subtypeUnivEquiv (fun _ => Finset.mem_univ _)).symm)

def lit {u : Ty} (n : ℕ) : Prog false u w := .atom (.lit n)
def fst {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .fst)
def snd {u v t : Ty} (f : Prog false u (p v t)) := Code.comp f (.atom .snd)
def op {u : Ty} (o : NOp) (f g : Prog false u w) :=
  Code.comp (.fork f g) (.atom (.int o))

def multiply : Prog false (p (p w w) (p w w)) w :=
  op .mul (fst (.atom .fst)) (snd (.atom .snd))
/-- Multiply by the base once for each exponent step. -/
def power : Prog false (p w w) w :=
  .loop (.atom .snd) (lit 1) multiply

abbrev Size := p w w
abbrev Shape := p Size w
abbrev TupleIndex := p Shape w
abbrev LetterIndex := p TupleIndex w
abbrev DigitInput := p w w
abbrev AtBit := p DigitInput w

def radix : Prog false Size w :=
  op .sub (.comp (.fork (lit 2) (.atom .snd)) power) (lit 1)
def prepare : Prog false Size Shape := .fork (.atom .id) radix
def count : Prog false Shape w :=
  .comp (.fork (.atom .snd) (fst (.atom .fst))) power
def axisPower : Prog false LetterIndex w :=
  .comp (.fork (snd (fst (.atom .fst))) (.atom .snd)) power
def letterNumber : Prog false LetterIndex w :=
  op .add (lit 1) (op .mod (op .div (snd (.atom .fst)) axisPower)
    (snd (fst (.atom .fst))))
def bitPower : Prog false AtBit w :=
  .comp (.fork (lit 2) (.atom .snd)) power
def digit : Prog false AtBit w :=
  op .mod (op .div (snd (.atom .fst)) bitPower) (lit 2)
def asBits : Prog false DigitInput (a w) := .tab (.atom .fst) digit
def bitInput : Prog false LetterIndex DigitInput :=
  .fork (snd (fst (fst (.atom .fst)))) letterNumber
def letter : Prog false LetterIndex (a w) := .comp bitInput asBits
def tuple : Prog false TupleIndex Rows := .tab (fst (fst (.atom .fst))) letter
def bank : Prog false Shape DifferenceBank := .tab count tuple

/-- Enumerate the initial differences entirely in the trusted integer RAM. -/
def enumerate : Prog false Size DifferenceBank := .comp prepare bank

theorem seq {u v t : Ty} {f : Prog false u v} {g : Prog false v t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g y).OK z b cap) : (run (f.comp g) x).OK z (a+b+1) cap :=
  (hf.pass hg).pay (Nat.zero_le cap)

theorem pair {u v t : Ty} {f : Prog false u v} {g : Prog false u t}
    {x : u.T} {y : v.T} {z : t.T} {a b cap : ℕ} (hf : (run f x).OK y a cap)
    (hg : (run g x).OK z b cap) : (run (f.fork g) x).OK (y,z) (a+(b+1)) cap :=
  hf.pass (hg.pass (Bill.one_ok _ cap))

theorem lit_ok {u : Ty} (arg : u.T) {n cap : ℕ} (h : n ≤ cap) :
    (run (lit n) arg).OK n 1 cap := Bill.word_ok h

theorem tabulate {u v : Ty} (d : Prog false u w) (f : Prog false (p u w) v)
    (arg : u.T) (n c cap : ℕ) (out : ℕ → v.T) (charge : ℕ → ℕ)
    (hD : (run d arg).OK n c cap) (hN : n ≤ cap)
    (hF : ∀ i<n, (run f (arg,i)).OK (out i) (charge i) cap) :
    (run (.tab d f) arg).OK (Tape.tab n out)
      (c+(1+∑ i ∈ Finset.range n, (charge i+3)+(1+n))+1) cap :=
  (hD.pass (f := fun k => Bill.tab k v.blank fun i => run f (arg,i))
    (Bill.tab_ok charge n cap v.blank hN hF)).pay (Nat.zero_le cap)

/-- The cost and word peak of the integer power loop. -/
theorem power_ok (a n cap : ℕ) (ha : 0 < a)
    (hN : n ≤ cap) (hP : a^n ≤ cap) : (run power (a,n)).OK (a^n) (20*(n+1)) cap := by
  let f (i c : ℕ) := run multiply ((a,n),i,c)
  have hstep (i : ℕ) (hi : i<n) : (f i (a^i)).OK (a^(i+1)) 12 cap := by
    have hp : a^(i+1) ≤ cap :=
      (Nat.pow_le_pow_right ha (show i+1≤n by omega)).trans hP
    refine ⟨?_, ?_, ?_, ?_⟩ <;>
      simp [f,multiply,op,fst,snd,run,Code.run,Atom.run,NOp.run,Bill.one,Bill.word,Bill.pass,
        Bill.pay, pow_succ, mul_comm] at hp ⊢
    exact hp
  have hz : 1 ≤ cap := (Nat.pow_pos ha).trans_le hP
  have hinit : (run (lit 1 : Prog false (p w w) w) (a,n)).OK (a^0) 1 cap := by
    simpa [lit,run,Code.run,Atom.run] using (Bill.word_ok hz)
  have ht := Bill.native_steps_ok (v := fun i => a^i) (f := f) (fun _ => 12) n cap hN hstep
  let recur (m : ℕ) := (run (lit 1 : Prog false (p w w) w) (a,n)).pass
    (fun c => Bill.steps c f m)
  exact (((Bill.one_ok n cap).pass (f := recur) (hinit.pass ht)).pay (t := 1)
    (Nat.zero_le cap)).mono (by simp; omega) le_rfl

theorem bitDigit_ok (b n j cap : ℕ) (hJ : j<b) (hP : 2^b ≤ cap)
    (hN : n < 2^b) (hB : b+2 ≤ cap) :
    (run digit ((b,n),j)).OK (n / 2^j % 2) (20*(j+1)+35) cap := by
  have hb : 2 ≤ cap := by omega
  have hj : j ≤ cap := by omega
  have harg : (run (.fork (lit 2) (.atom .snd) : Prog false AtBit (p w w))
      ((b,n),j)).OK (2,j) 3 cap :=
    pair (f := lit 2) (g := .atom .snd) (lit_ok (u := AtBit) ((b,n),j) hb) (Bill.one_ok _ _)
  have hpow := seq harg (power_ok 2 j cap (by decide) hj
    ((Nat.pow_le_pow_right (by decide) hJ.le).trans hP))
  let takeNum : Prog false AtBit w := snd (.atom .fst)
  have hn : (run takeNum ((b,n),j)).OK n 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [takeNum,snd,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have q := (Nat.div_le_self n (2^j)).trans (hN.le.trans hP)
  have hq : (run (op .div takeNum bitPower) ((b,n),j)).OK (n/2^j)
      (20*(j+1)+11) cap := by
    have h := seq (pair hn hpow) (g := .atom (.int .div)) (Bill.word_ok q)
    exact h.mono (by omega) le_rfl
  have hmod := Nat.mod_lt (n/2^j) (by decide : 0<2)
  exact (seq (pair hq (lit_ok (u := AtBit) ((b,n),j) hb)) (g := .atom (.int .mod))
    (Bill.word_ok (show n/2^j%2 ≤ cap by omega))).mono (by omega) le_rfl

theorem asBits_ok {b cap : ℕ} (v : Letter b)
    (hP : 2^b ≤ cap) (hB : b+2 ≤ cap) :
    (run asBits (b,(Binary.bits b).loc v)).OK (difference v)
      (70*(b+1)^2) cap := by
  let n := (Binary.bits b).loc v
  have hN : n<2^b := (Binary.bits b).bd v
  have hi (j : ℕ) (hj : j<b) :
      (run digit ((b,n),j)).OK ((difference v).look j 0) (20*(b+1)+35) cap := by
    rw [Tape.look_of_lt _ _ hj]
    change (run digit ((b,n),j)).OK ((v ⟨j,hj⟩).val) _ _
    rw [← Binary.bits_div b v ⟨j,hj⟩]
    exact (bitDigit_ok b n j cap hj hP hN hB).mono (by omega) le_rfl
  have hl : (run (.atom .fst : Prog false DigitInput w) (b,n)).OK b 1 cap :=
    Bill.one_ok _ _
  have hh := tabulate (.atom .fst) digit (b,n) b 1 cap (fun j => (difference v).look j 0)
    (fun _ => 20*(b+1)+35) hl (by omega) hi
  have ht : Tape.tab b (fun j => (difference v).look j 0) = difference v := by
    apply Tape.ext_look (by rfl) 0
    intro i hj
    change i<b at hj
    rw [Tape.look_tab, if_pos hj]
  rw [ht] at hh
  exact hh.mono (by simp only [Finset.sum_const,Finset.card_range,Nat.nsmul_eq_mul]; ring_nf; omega) le_rfl

theorem letters_loc (v : {v : Letter b // v ≠ 0}) :
    (letters b).loc v + 1 = (Binary.bits b).loc v.val := by
  have h : (Binary.bits b).loc v.val ≠ 0 :=
    fun he => v.property ((Binary.bits b).inj (he.trans (loc_zero b).symm))
  change (Binary.bits b).loc v.val - 1 + 1 = _
  omega

theorem letterNumber_ok (s b i j cap : ℕ) (hb : 0<b) (hj : j<s)
    (hi : i<(2^b-1)^s) (hcap : s+b+2^b+(2^b-1)^s+6 ≤ cap) :
    (run letterNumber ((((s,b),2^b-1),i),j)).OK (1+i/(2^b-1)^j%(2^b-1))
      (20*(s+1)+40) cap := by
  let R := 2^b-1
  let y : LetterIndex.T := ((((s,b),R),i),j)
  have hR : 0 < R := by dsimp [R]; have h := Nat.one_lt_two_pow (n := b); omega
  have hJ : j ≤ cap := by omega
  have hp : R^j ≤ cap := (Nat.pow_le_pow_right hR hj.le).trans (by dsimp [R]; omega)
  have hra : (run (.fork (snd (fst (.atom .fst))) (.atom .snd) :
      Prog false LetterIndex (p w w)) y).OK (R,j) 7 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [y,fst,snd,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hpow := seq hra (power_ok R j cap hR hJ hp)
  have hin : (run (snd (.atom .fst) : Prog false LetterIndex w) y).OK i 3 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd,y,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hr : (run (snd (fst (.atom .fst)) : Prog false LetterIndex w) y).OK R 5 cap := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [snd,fst,y,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hI : i ≤ cap := by omega
  have hq := seq (pair hin hpow) (g := .atom (.int .div))
    (Bill.word_ok ((Nat.div_le_self i _).trans hI))
  have hrem := Nat.mod_lt (i/R^j) hR
  have hm := seq (pair hq hr) (g := .atom (.int .mod))
    (Bill.word_ok (show i/R^j%R ≤ cap by dsimp [R] at *; omega))
  exact (seq (pair (lit_ok (u := LetterIndex) y (show 1 ≤ cap by omega)) hm)
    (g := .atom (.int .add)) (Bill.word_ok (show 1+i/R^j%R ≤ cap by dsimp [R] at *; omega))).mono
    (by omega) le_rfl

theorem tupleDigit (z : Difference s b) (j : Fin s) :
    (Binary.bits b).loc (z j).val =
      1+(tuples s b).loc z/(2^b-1)^j.val%(2^b-1) := by
  have h := Layout.digits_entry (Layout.std s) (letters b) z j
  change (tuples s b).loc z / (2^b-1)^j.val%(2^b-1) = (letters b).loc (z j) at h
  rw [h, Nat.add_comm, letters_loc]

def cap (s b : ℕ) := s+b+2^b+(2^b-1)^s+6
theorem leCap (s b n : ℕ) (hn : n ≤ s+b+6) : n ≤ cap s b := by
  rw [show cap s b = (s+b+6)+(2^b+(2^b-1)^s) by unfold cap; ac_rfl]
  exact hn.trans (Nat.le_add_right _ _)
def letterWork (s b : ℕ) := 20*(s+1)+70*(b+1)^2+50
def tupleWork (s b : ℕ) := (s+1)*(letterWork s b+10)

theorem letter_ok {s b : ℕ} (hb : 0<b) (z : Difference s b) (j : Fin s) :
    (run letter ((((s,b),2^b-1),(tuples s b).loc z),j.val)).OK
      (difference (z j).val) (letterWork s b) (cap s b) := by
  let y : LetterIndex.T := ((((s,b),2^b-1),(tuples s b).loc z),j.val)
  have hn := letterNumber_ok s b ((tuples s b).loc z) j.val (cap s b) hb j.isLt
    (by rw [← tuples_len]; exact (tuples s b).bd z) le_rfl
  rw [← tupleDigit z j] at hn
  have hW : (run (snd (fst (fst (.atom .fst))) : Prog false LetterIndex w) y).OK b 7 (cap s b) := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [y,fst,snd,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hB : b+2 ≤ cap s b := leCap _ _ _ (by omega)
  have hP : 2^b ≤ cap s b := by unfold cap; omega
  exact (seq (pair hW hn) (asBits_ok (z j).val hP hB)).mono (by unfold letterWork; omega) le_rfl

theorem tuple_ok {s b : ℕ} (hb : 0<b) (z : Difference s b) :
    (run tuple (((s,b),2^b-1),(tuples s b).loc z)).OK
      (tupleDifference z) (tupleWork s b) (cap s b) := by
  let y : TupleIndex.T := (((s,b),2^b-1),(tuples s b).loc z)
  let N : Prog false TupleIndex w := fst (fst (.atom .fst))
  let out := tupleDifference z
  have hn : (run N y).OK s 5 (cap s b) := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;> simp [N,y,fst,run,Code.run,Atom.run,Bill.one,Bill.pass,Bill.pay]
  have hF (j : ℕ) (hj : j<s) : (run letter (y,j)).OK
      (out.look j (Tape.empty _)) (letterWork s b) (cap s b) := by
    rw [Tape.look_of_lt _ _ hj]
    exact letter_ok hb z ⟨j,hj⟩
  have hcap : s ≤ cap s b := leCap _ _ _ (by omega)
  have h := tabulate N letter y s 5 (cap s b) (fun j => out.look j (Tape.empty _))
    (fun _ => letterWork s b) hn hcap hF
  have ht : Tape.tab s (fun j => out.look j (Tape.empty _)) = out := by
    apply Tape.ext_look (by rfl) (Tape.empty _)
    intro j hj
    change j<s at hj
    rw [Tape.look_tab, if_pos hj]
  rw [ht] at h
  exact h.mono (by
    simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    unfold tupleWork
    ring_nf
    omega) le_rfl

theorem count_ok (s b : ℕ) (hb : 0<b) :
    (run count ((s,b),2^b-1)).OK ((2^b-1)^s) (20*(s+1)+10) (cap s b) := by
  have ha : 0 < 2^b-1 := by have h := Nat.one_lt_two_pow (n := b); omega
  have hN : s ≤ cap s b := leCap _ _ _ (by omega)
  have hP : (2^b-1)^s ≤ cap s b := by unfold cap; omega
  have h : (run (.fork (.atom .snd) (fst (.atom .fst)) : Prog false Shape (p w w))
      ((s,b),2^b-1)).OK (2^b-1,s) 5 (cap s b) := by
    refine ⟨rfl, ?_, ?_, ?_⟩ <;>
      simp [fst, run, Code.run, Atom.run, Bill.one, Bill.pass, Bill.pay]
  exact (seq h (power_ok (2^b-1) s (cap s b) ha hN hP)).mono (by omega) le_rfl

theorem prepare_ok (s b : ℕ) :
    (run prepare (s,b)).OK ((s,b),2^b-1) (20*(b+1)+16) (cap s b) := by
  have hB : b ≤ cap s b := leCap _ _ _ (by omega)
  have hP : 2^b ≤ cap s b := by unfold cap; omega
  have h2 : 2 ≤ cap s b := leCap _ _ _ (by omega)
  have h1 : 1 ≤ cap s b := by omega
  have hi : (run (.atom .snd : Prog false Size w) (s,b)).OK b 1 (cap s b) :=
    Bill.one_ok _ _
  have h := seq (pair (lit_ok (u := Size) (s,b) h2) hi) (power_ok 2 b (cap s b) (by decide) hB hP)
  have hr := seq (pair h (lit_ok (u := Size) (s,b) h1)) (g := .atom (.int .sub))
    (Bill.word_ok ((Nat.sub_le (2^b) 1).trans hP))
  have hID : (run (.atom .id : Prog false Size Size) (s,b)).OK (s,b) 1 (cap s b) :=
    Bill.one_ok _ _
  exact (pair hID hr).mono (by omega) le_rfl

theorem bank_ok (s b : ℕ) (hb : 0<b) :
    (run bank ((s,b),2^b-1)).OK (pendingTape (order s b))
      (((2^b-1)^s+1)*(tupleWork s b+8)+20*(s+1)+20) (cap s b) := by
  let out := pendingTape (order s b)
  let N := (2^b-1)^s
  let y : Shape.T := ((s,b),2^b-1)
  have hLen : out.len = N := (univ_card s b).trans (tuples_len s b)
  have hF (i : ℕ) (hi : i<N) : (run tuple (y,i)).OK
      (out.look i (Tape.empty _)) (tupleWork s b) (cap s b) := by
    have hi' : i < out.len := by omega
    rw [Tape.look_of_lt _ _ hi']
    let z := (order s b ⟨i,hi'⟩).val
    have hz : (tuples s b).loc z = i := by
      change (tuples s b).loc ((tuples s b).atFin ((finCongr (univ_card s b)) ⟨i,hi'⟩)) = i
      exact Layout.loc_atFin _ _
    have h := tuple_ok hb z
    rw [hz] at h
    exact h
  have hcap : N ≤ cap s b := by
    change N ≤ s+b+2^b+N+6
    exact (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  have h := tabulate count tuple y N (20*(s+1)+10) (cap s b)
    (fun i => out.look i (Tape.empty _)) (fun _ => tupleWork s b) (count_ok s b hb) hcap hF
  have ht : Tape.tab N (fun i => out.look i (Tape.empty _)) = out := by
    apply Tape.ext_look hLen.symm (Tape.empty _)
    intro i hi
    change i<N at hi
    rw [Tape.look_tab, if_pos hi]
  rw [ht] at h
  change (run bank y).OK out
    ((N+1)*(tupleWork s b+8)+20*(s+1)+20) (cap s b)
  exact h.mono (by
    simp only [Finset.sum_const, Finset.card_range, Nat.nsmul_eq_mul]
    ring_nf
    omega) le_rfl

/-- Starts the greedy planner from every nonzero difference tuple, once,
with an explicit work and word bound for the generated bank. -/
theorem enumerate_ok (s b : ℕ) (hb : 0<b) :
    (run enumerate (s,b)).OK (pendingTape (order s b))
      (((2^b-1)^s+1)*((s+1)*(20*(s+1)+70*(b+1)^2+60)+8)+
        20*(s+b+2)+37) (s+b+2^b+(2^b-1)^s+6) := by
  have h := seq (prepare_ok s b) (bank_ok s b hb)
  apply h.mono ?_ le_rfl
  have he : letterWork s b + 10 = 20*(s+1)+70*(b+1)^2+60 := by unfold letterWork; omega
  rw [tupleWork, he]
  omega

end
end AdaptiveDFT.LinearCoverInitialRAM


