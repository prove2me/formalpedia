-- Prove2me | Definitions.hex_be.hex_b1.Def_COAICombinatoricsMatroidCountingCommonBasesX2
-- name    : COAICombinatoricsMatroidCountingCommonBasesX2
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T03:08:39.198113+00:00
-- url     : https://prove2.me/theorems/beb110de-d7ce-5a53-a1b4-091d70811af7
-- title:
--   Contingency COAICombinatoricsMatroidCountingCommonBasesX2
-- statement:
--   Part of the contingency-table chain construction (energy comparisons and the 152*d^5 inverse-gap bound for the ideal auxiliary chain, d=10+(m+1)(n+1), U=2, L=100d^2), mvp593/math contingency-tables retargeted to Lean v4.33.1.
-- source:
--   mvp593/math contingency-tables/publish (Apache-2.0). Retargeted v4.34.1->v4.33.1 (Basic imports, ite/dite/prod renames, Bool.eq_true_of_ne_false removal, convert fixes; CommonBases custom tactics control/cc/ec expanded to repeat-first blocks and file split for 1MiB cap). CommonBases chunk X2 (tactic macros expanded).

import Mathlib
import Definitions.hex_74.hex_85.Def_COAICombinatoricsMatroidCountingCommonBasesW2

namespace OAI

namespace CommonBasesFPRAS


namespace MachineCode

def reverse {k : ℕ} (a d : Fin (k+8)) : Block k :=
  ⟨3,reverseProgram a d,rfl⟩
def clear {k : ℕ} (a : Fin (k+8)) : Block k :=
  ⟨1,clearProgram a,rfl⟩
def move {k : ℕ} (a b d : Fin (k+8)) : Block k :=
  ⟨6,moveProgram a b d,rfl⟩
def pack {k : ℕ} (a d : Fin (k+8)) : Block k :=
  ⟨5,framePackProgram a d,rfl⟩
def unpack {k : ℕ} (a d : Fin (k+8)) : Block k where
  size := 4
  code := fun pc => match pc.val with
    | 0 => .pop a 4 1 4
    | 1 => .pop a 4 2 3
    | 2 => .push d false 0
    | 3 => .push d true 0
    | _ => .halt
  exit_halt := rfl

lemma runs_reverse {k n : ℕ} (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Registers k) (xs ys : List Bool) (bits : ℕ → Bool) :
    Runs (reverse a d) O bits (pairRegisters R a d xs ys)
      (pairRegisters R a d [] (xs.reverse++ys)) (2*xs.length+1) 0 (2*xs.length+1) := by
  intro q w
  convert reverse_block a d had O R xs ys q w bits using 1 <;> simp [reverse,state,reverseConfig,lastLabel,Nat.add_assoc]
  rfl
lemma runs_clear {k n : ℕ} (a : Fin (k+8)) (O : IndependenceOracle n)
    (R : Registers k) (xs : List Bool) (bits : ℕ → Bool) :
    Runs (clear a) O bits (Function.update R a xs)
      (Function.update R a []) (xs.length+1) 0 (xs.length+1) := by
  intro q w
  convert clear_block a O R xs q w bits using 1 <;> simp [clear,state,clearConfig,lastLabel,Nat.add_assoc]
  rfl
lemma runs_move {k n : ℕ} (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Registers k) (xs ys : List Bool) (bits : ℕ → Bool) :
    Runs (move a b d) O bits (tripleRegisters R a b d xs [] ys)
      (tripleRegisters R a b d [] [] (xs++ys)) (4*xs.length+2) 0 (4*xs.length+2) := by
  intro q w
  convert move_block a b d hab had hbd O R xs ys q w bits using 1 <;> simp [move,state,moveConfig,lastLabel,Nat.add_assoc]
  rfl
lemma runs_pack {k n : ℕ} (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Registers k) (xs ts : List Bool) (bits : ℕ → Bool) :
    Runs (pack a d) O bits (pairRegisters R a d xs ts)
      (pairRegisters R a d [] (bitFrame xs.reverse++ts)) (3*xs.length+2) 0 (3*xs.length+2) := by
  intro q w
  convert frame_pack_block a d had O R xs ts q w bits using 1 <;> simp [pack,state,frameConfig,lastLabel,Nat.add_assoc]
  rfl
lemma runs_unpack {k n : ℕ} (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Registers k) (xs ts zs : List Bool) (bits : ℕ → Bool) :
    Runs (unpack a d) O bits (pairRegisters R a d (bitFrame xs++ts) zs)
      (pairRegisters R a d ts (xs.reverse++zs)) (3*xs.length+1) 0 (3*xs.length+1) := by
  intro q w
  let f : Fin 6 → Fin 5 := fun i => ⟨min i.val 4,by omega⟩
  have h := frame_unpack_block a d had O R xs ts zs q w bits
  have hn : (execution (frameUnpackProgram a d) O
      (frameConfig (pairRegisters R a d (bitFrame xs++ts) zs) 0 q w) bits (3*xs.length+1)).output=none := by
    rw [h]; rfl
  have rel := execution_relabel_before_halt (frameUnpackProgram a d) (unpack a d).code f 4 rfl
    (by intro i hi; fin_cases i <;> rfl) O _ bits (3*xs.length+1) hn
  rw [h] at rel
  convert rel using 1 <;> simp [state,relabelConfig,frameConfig,f,unpack,lastLabel,Nat.add_assoc]
  rfl
lemma runs_unpack_packed {k n : ℕ} (a d : Fin (k+8)) (had : a≠d) (O : IndependenceOracle n)
    (R : Registers k) (xs ts : List Bool) (bits : ℕ → Bool) :
    Runs (unpack a d) O bits (pairRegisters R a d (bitFrame xs.reverse++ts) [])
      (pairRegisters R a d ts xs) (3*xs.length+1) 0 (3*xs.length+1) := by
  simpa only [List.length_reverse,List.reverse_reverse,List.append_nil] using
    runs_unpack a d had O R xs.reverse ts [] bits

def repeatBlock {k : ℕ} (p : Block k) (a : Fin (k+8)) : Block k where
  size := p.size+1
  code := repeatProgram p.code a
  exit_halt := by simp [repeatProgram,lastLabel]

abbrev Word := List Bool

def regs (x y z saved : Word) : Registers 1 := fun i =>
  if i=0 then x else if i=1 then y else if i=2 then z else if i=8 then saved else []
@[simp] lemma regs_zero (x y z s : Word) : regs x y z s 0=x := by simp [regs]
@[simp] lemma regs_one (x y z s : Word) : regs x y z s 1=y := by simp [regs]
@[simp] lemma regs_two (x y z s : Word) : regs x y z s 2=z := by simp [regs]
@[simp] lemma regs_eight (x y z s : Word) : regs x y z s 8=s := by simp [regs]
@[simp] lemma update_regs_zero (x y z s u : Word) : Function.update (regs x y z s) 0 u=regs u y z s := by
  funext i; fin_cases i <;> simp [regs]
@[simp] lemma update_regs_one (x y z s u : Word) : Function.update (regs x y z s) 1 u=regs x u z s := by
  funext i; fin_cases i <;> simp [regs]
@[simp] lemma update_regs_two (x y z s u : Word) : Function.update (regs x y z s) 2 u=regs x y u s := by
  funext i; fin_cases i <;> simp [regs]
@[simp] lemma update_regs_eight (x y z s u : Word) : Function.update (regs x y z s) 8 u=regs x y z u := by
  funext i; fin_cases i <;> simp [regs]

def pair (x y : Word) : Word := bitFrame x.reverse++y
@[simp] lemma pair_length (x y : Word) : (pair x y).length=2*x.length+1+y.length := by
  simp [pair,bitFrame_length]

def Computes {n : ℕ} (p : Block 1) (O : IndependenceOracle n)
    (x y : Word) (t q w : ℕ) : Prop :=
  ∀ saved bits, Runs p O bits (regs x [] [] saved) (regs y [] [] saved) t q w

def Bounded {n : ℕ} (p : Block 1) (O : IndependenceOracle n) (x y : Word) (B : ℕ) : Prop :=
  ∃ t q w, t≤B ∧ q≤B ∧ w≤B ∧ Computes p O x y t q w

lemma computes_skip {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    Computes (skip 1) O x x 0 0 0 := fun s bits => runs_skip O bits (regs x [] [] s)
lemma computes_seq {n : ℕ} {p q : Block 1} {O : IndependenceOracle n} {x y z : Word}
    {t₁ q₁ w₁ t₂ q₂ w₂ : ℕ} (hp : Computes p O x y t₁ q₁ w₁) (hq : Computes q O y z t₂ q₂ w₂) :
    Computes (seq p q) O x z (t₁+t₂) (q₁+q₂) (w₁+w₂) := by
  intro s bits
  exact runs_seq O bits (hp s bits) (hq s (fun i => bits (t₁+i)))
lemma bounded_seq {n : ℕ} {p q : Block 1} {O : IndependenceOracle n} {x y z : Word}
    {B C : ℕ} (hp : Bounded p O x y B) (hq : Bounded q O y z C) :
    Bounded (seq p q) O x z (B+C) := by
  obtain ⟨t₁,q₁,w₁,ht₁,hq₁,hw₁,hp⟩ := hp
  obtain ⟨t₂,q₂,w₂,ht₂,hq₂,hw₂,hq⟩ := hq
  exact ⟨_,_,_,Nat.add_le_add ht₁ ht₂,Nat.add_le_add hq₁ hq₂,Nat.add_le_add hw₁ hw₂,computes_seq hp hq⟩
lemma bounded_mono {n : ℕ} {p : Block 1} {O : IndependenceOracle n} {x y : Word}
    {B C : ℕ} (h : Bounded p O x y B) (hBC : B≤C) : Bounded p O x y C := by
  obtain ⟨t,q,w,ht,hq,hw,hp⟩ := h
  exact ⟨t,q,w,ht.trans hBC,hq.trans hBC,hw.trans hBC,hp⟩

def copy {k : ℕ} (a b d : Fin (k+8)) : Block k := ⟨8,copyProgram a b d,rfl⟩
lemma runs_copy {k n : ℕ} (a b d : Fin (k+8)) (hab : a≠b) (had : a≠d) (hbd : b≠d)
    (O : IndependenceOracle n) (R : Registers k) (xs ys : Word) (bits : ℕ → Bool) :
    Runs (copy a b d) O bits (tripleRegisters R a b d xs [] ys)
      (tripleRegisters R a b d xs [] (xs++ys)) (5*xs.length+2) 0 (5*xs.length+2) := by
  intro q w
  convert copy_block a b d hab had hbd O R xs ys q w bits using 1 <;>
    simp [copy,state,copyConfig,lastLabel,Nat.add_assoc]
  rfl

def duplicate : Block 1 := seq (copy 0 2 1) (pack 1 0)
lemma computes_duplicate {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    Computes duplicate O x (pair x x) (8*x.length+4) 0 (8*x.length+4) := by
  intro s bits
  have hc := runs_copy (k:=1) 0 2 1 (by decide) (by decide) (by decide) O (regs x [] [] s) x [] bits
  simp only [tripleRegisters,pairRegisters,update_regs_zero,update_regs_two,update_regs_one,List.append_nil] at hc
  have hp := runs_pack (k:=1) 1 0 (by decide) O (regs x x [] s) x x (fun i => bits (5*x.length+2+i))
  simp only [pairRegisters,update_regs_one,update_regs_zero] at hp
  simpa only [duplicate,pair,show 5*x.length+2+(3*x.length+2)=8*x.length+4 by omega,Nat.zero_add] using
    runs_seq O bits hc hp

lemma split_pair {n : ℕ} (O : IndependenceOracle n) (x y z s : Word) (bits : ℕ → Bool) :
    Runs (unpack 0 1) O bits (regs (pair x y) z [] s) (regs y (x++z) [] s)
      (3*x.length+1) 0 (3*x.length+1) := by
  have h := runs_unpack (k:=1) 0 1 (by decide) O (regs [] [] [] s) x.reverse y z bits
  simpa only [pair,pairRegisters,update_regs_zero,update_regs_one,List.length_reverse,List.reverse_reverse] using h
lemma make_pair {n : ℕ} (O : IndependenceOracle n) (x y z s : Word) (bits : ℕ → Bool) :
    Runs (pack 1 0) O bits (regs y x z s) (regs (pair x y) [] z s)
      (3*x.length+2) 0 (3*x.length+2) := by
  simpa only [pair,pairRegisters,update_regs_zero,update_regs_one] using
    runs_pack (k:=1) 1 0 (by decide) O (regs [] [] z s) x y bits
lemma move_one_zero {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs (move 1 2 0) O bits (regs y x [] s) (regs (x++y) [] [] s)
      (4*x.length+2) 0 (4*x.length+2) := by
  simpa only [tripleRegisters,pairRegisters,update_regs_zero,update_regs_one,update_regs_two] using
    runs_move (k:=1) 1 2 0 (by decide) (by decide) (by decide) O (regs [] [] [] s) x y bits

def first : Block 1 := seq (unpack 0 1) (seq (clear 0) (move 1 2 0))
def second : Block 1 := seq (unpack 0 1) (clear 1)
lemma computes_first {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes first O (pair x y) x (7*x.length+y.length+4) 0 (7*x.length+y.length+4) := by
  intro s bits
  have hu := split_pair O x y [] s bits
  have hc := runs_clear (k:=1) 0 O (regs y x [] s) y (fun i => bits (3*x.length+1+i))
  simp only [update_regs_zero] at hc
  have hm := move_one_zero O x [] s (fun i => bits (3*x.length+1+(y.length+1+i)))
  simp only [List.append_nil] at hu hm
  have ht := runs_seq O bits hu (runs_seq O (fun i => bits (3*x.length+1+i)) hc hm)
  simpa only [first,show 3*x.length+1+(y.length+1+(4*x.length+2))=7*x.length+y.length+4 by omega,Nat.zero_add] using ht
lemma computes_second {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes second O (pair x y) y (4*x.length+2) 0 (4*x.length+2) := by
  intro s bits
  have hu := split_pair O x y [] s bits
  simp only [List.append_nil] at hu
  have hc := runs_clear (k:=1) 1 O (regs y x [] s) x (fun i => bits (3*x.length+1+i))
  simp only [update_regs_one] at hc
  simpa only [second,show 3*x.length+1+(x.length+1)=4*x.length+2 by omega,Nat.zero_add] using runs_seq O bits hu hc

lemma save_zero {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs (pack 0 8) O bits (regs x y [] s) (regs [] y [] (pair x s))
      (3*x.length+2) 0 (3*x.length+2) := by
  simpa only [pair,pairRegisters,update_regs_zero,update_regs_eight] using
    runs_pack (k:=1) 0 8 (by decide) O (regs [] y [] []) x s bits
lemma restore_one {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs (unpack 8 1) O bits (regs x [] [] (pair y s)) (regs x y [] s)
      (3*y.length+1) 0 (3*y.length+1) := by
  simpa only [pair,pairRegisters,update_regs_one,update_regs_eight] using
    runs_unpack_packed (k:=1) 8 1 (by decide) O (regs x [] [] []) y s bits
lemma pack_zero_one {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs (pack 0 1) O bits (regs x y [] s) (regs [] (pair x y) [] s)
      (3*x.length+2) 0 (3*x.length+2) := by
  simpa only [pair,pairRegisters,update_regs_zero,update_regs_one] using
    runs_pack (k:=1) 0 1 (by decide) O (regs [] [] [] s) x y bits

def swap : Block 1 := seq (unpack 0 1) (seq (pack 0 1) (move 1 2 0))
lemma computes_swap {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes swap O (pair x y) (pair y x) (7*x.length+11*y.length+9) 0 (7*x.length+11*y.length+9) := by
  intro s bits
  have hu := split_pair O x y [] s bits
  simp only [List.append_nil] at hu
  have hp := pack_zero_one O y x s (fun i => bits (3*x.length+1+i))
  have hm := move_one_zero O (pair y x) [] s (fun i => bits (3*x.length+1+(3*y.length+2+i)))
  simp only [List.append_nil] at hm
  have ht := runs_seq O bits hu (runs_seq O (fun i => bits (3*x.length+1+i)) hp hm)
  have he : 3*x.length+1+(3*y.length+2+(4*(pair y x).length+2))=7*x.length+11*y.length+9 := by
    rw [pair_length]; omega
  simpa only [swap,he,Nat.zero_add] using ht

def left (p : Block 1) : Block 1 :=
  seq (unpack 0 1) (seq (pack 0 8) (seq (move 1 2 0)
    (seq p (seq (unpack 8 1) (seq (pack 0 1) (move 1 2 0))))))
lemma computes_left {n : ℕ} {O : IndependenceOracle n} {p : Block 1} {x u : Word}
    {t q w : ℕ} (h : Computes p O x u t q w) (y : Word) :
    Computes (left p) O (pair x y) (pair u y)
      (7*x.length+10*y.length+11*u.length+14+t) q (7*x.length+10*y.length+11*u.length+14+w) := by
  intro s bits
  have hu := split_pair O x y [] s bits
  simp only [List.append_nil] at hu
  have hs := save_zero O y x s (fun i => bits (3*x.length+1+i))
  have hm := move_one_zero O x [] (pair y s) (fun i => bits (3*x.length+1+(3*y.length+2+i)))
  simp only [List.append_nil] at hm
  have hp := h (pair y s) (fun i => bits (3*x.length+1+(3*y.length+2+(4*x.length+2+i))))
  have hr := restore_one O u y s (fun i => bits (3*x.length+1+(3*y.length+2+(4*x.length+2+(t+i)))))
  have hf := pack_zero_one O u y s (fun i => bits (3*x.length+1+(3*y.length+2+(4*x.length+2+(t+(3*y.length+1+i))))))
  have he := move_one_zero O (pair u y) [] s
    (fun i => bits (3*x.length+1+(3*y.length+2+(4*x.length+2+(t+(3*y.length+1+(3*u.length+2+i)))))))
  simp only [List.append_nil] at he
  have ht := runs_seq O bits hu (runs_seq O _ hs (runs_seq O _ hm
    (runs_seq O _ hp (runs_seq O _ hr (runs_seq O _ hf he)))))
  have cost (v : ℕ) : 3*x.length+1+(3*y.length+2+(4*x.length+2+(v+(3*y.length+1+(3*u.length+2+(4*(pair u y).length+2))))))=
      7*x.length+10*y.length+11*u.length+14+v := by rw [pair_length]; omega
  simpa only [left,cost,Nat.zero_add,Nat.add_zero] using ht

def right (p : Block 1) : Block 1 := seq swap (seq (left p) swap)
lemma computes_right {n : ℕ} {O : IndependenceOracle n} {p : Block 1} {x u : Word}
    {t q w : ℕ} (h : Computes p O x u t q w) (y : Word) :
    Computes (right p) O (pair y x) (pair y u)
      (28*y.length+18*x.length+18*u.length+32+t) q (28*y.length+18*x.length+18*u.length+32+w) := by
  have ht := computes_seq (computes_swap O y x) (computes_seq (computes_left h y) (computes_swap O u y))
  convert ht using 1 <;> first | rfl | omega

def parallel (p q : Block 1) : Block 1 := seq (left p) (right q)
def fanout (p q : Block 1) : Block 1 := seq duplicate (parallel p q)

def stripZeros : Word → Word
  | [] => []
  | false::xs => stripZeros xs
  | true::xs => true::xs
def stripCost : Word → ℕ
  | [] => 1
  | false::xs => 1+stripCost xs
  | true::_ => 2
lemma strip_length (x : Word) : (stripZeros x).length≤x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih => cases b <;> simp only [stripZeros,List.length_cons] <;> omega
lemma strip_cost_le (x : Word) : stripCost x≤x.length+2 := by
  induction x with
  | nil => decide
  | cons b xs ih => cases b <;> simp only [stripCost,List.length_cons] <;> omega
lemma strip_append (x y : Word) : stripZeros (x++y)=if stripZeros x=[] then stripZeros y else stripZeros x++y := by
  induction x with
  | nil => simp [stripZeros]
  | cons b xs ih =>
    cases b <;> simp [stripZeros,ih]
    rfl

def normalWord (x : Word) : Word := (stripZeros x.reverse).reverse
lemma normal_length (x : Word) : (normalWord x).length≤x.length := by
  simpa only [normalWord,List.length_reverse] using strip_length x.reverse
lemma normalWord_cons (b : Bool) (xs : Word) :
    normalWord (b::xs)=if normalWord xs=[] then (if b then [true] else []) else b::normalWord xs := by
  simp only [normalWord,List.reverse_cons,strip_append]
  by_cases h : stripZeros xs.reverse=[]
  · simp [h]; cases b <;> rfl
  · simp [h,List.reverse_eq_nil_iff]

lemma binaryValue_bits (n : ℕ) : binaryValue n.bits=n := by
  induction n using Nat.binaryRec' with
  | zero => rfl
  | bit b n hn ih =>
    rw [Nat.bits_append_bit n b hn]
    cases b <;> simp [binaryValue,ih,Nat.bit]
    omega
lemma normalWord_eq_bits (xs : Word) : normalWord xs=(binaryValue xs).bits := by
  induction xs with
  | nil => rfl
  | cons b xs ih =>
    rw [normalWord_cons,ih]
    by_cases hz : binaryValue xs=0
    · cases b <;> simp [binaryValue,hz]
    · have hb : (binaryValue xs).bits≠[] := by
        intro h
        have he := binaryValue_bits (binaryValue xs)
        rw [h] at he
        exact hz he.symm
      cases b with
      | false => simp [binaryValue,hb,Nat.bit0_bits _ hz]
      | true =>
        simp only [ite_true,if_neg hb,binaryValue]
        rw [Nat.add_comm 1, Nat.bit1_bits]
lemma normalWord_value (xs : Word) : binaryValue (normalWord xs)=binaryValue xs := by
  rw [normalWord_eq_bits,binaryValue_bits]
@[simp] lemma normalWord_bits (n : ℕ) : normalWord n.bits=n.bits := by
  rw [normalWord_eq_bits,binaryValue_bits]

def stripCode {k : ℕ} (a : Fin (k+8)) : Block k where
  size := 2
  code := fun pc => match pc.val with
    | 0 => .pop a 2 0 1
    | 1 => .push a true 2
    | _ => .halt
  exit_halt := rfl
lemma runs_strip {k n : ℕ} (a : Fin (k+8)) (O : IndependenceOracle n) (R : Registers k)
    (x : Word) (bits : ℕ → Bool) :
    Runs (stripCode a) O bits (Function.update R a x) (Function.update R a (stripZeros x))
      (stripCost x) 0 (stripCost x) := by
  intro q w
  induction x generalizing w bits with
  | nil => simp [stripCode,stripCost,stripZeros,execution,machineStep,state,lastLabel]
  | cons b xs ih =>
    cases b with
    | false =>
      have hf : execution (stripCode a).code O (state (Function.update R a (false::xs)) 0 q w) bits 1=
          state (Function.update R a xs) 0 q (w+1) := by
        simp [stripCode,state,execution,machineStep]
        rfl
      rw [stripCost,execution_add,hf,ih]
      simp [stripZeros,Nat.add_assoc]
    | true => simp [stripCode,stripCost,stripZeros,execution,machineStep,state,lastLabel,Nat.add_assoc]

def normalCode : Block 1 := seq (reverse 0 1) (seq (stripCode 1) (reverse 1 0))
def normalCost (x : Word) : ℕ := 2*x.length+1+(stripCost x.reverse+(2*(stripZeros x.reverse).length+1))
lemma normalCost_le (x : Word) : normalCost x≤5*x.length+4 := by
  have h₁:=strip_cost_le x.reverse
  have h₂:=strip_length x.reverse
  simp only [List.length_reverse] at h₁ h₂
  unfold normalCost
  omega
lemma computes_normalCode {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    Computes normalCode O x (normalWord x) (normalCost x) 0 (normalCost x) := by
  intro s bits
  have h₁ := runs_reverse (k:=1) 0 1 (by decide) O (regs [] [] [] s) x [] bits
  simp only [pairRegisters,update_regs_zero,update_regs_one,List.append_nil] at h₁
  have h₂ := runs_strip (k:=1) 1 O (regs [] [] [] s) x.reverse (fun i => bits (2*x.length+1+i))
  simp only [update_regs_one] at h₂
  have h₃ := runs_reverse (k:=1) 1 0 (by decide) O (regs [] [] [] s) (stripZeros x.reverse) []
    (fun i => bits (2*x.length+1+(stripCost x.reverse+i)))
  simp only [pairRegisters,update_regs_zero,update_regs_one,List.append_nil] at h₃
  simpa only [normalCode,normalCost,normalWord,Nat.zero_add] using runs_seq O bits h₁ (runs_seq O _ h₂ h₃)
lemma bounded_normalCode {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    Bounded normalCode O x (binaryValue x).bits (5*x.length+4) := by
  refine ⟨normalCost x,0,normalCost x,normalCost_le x,Nat.zero_le _,normalCost_le x,?_⟩
  rw [←normalWord_eq_bits]
  exact computes_normalCode O x

def addBlock : Block 1 := ⟨16,addProgram 0 1 2,rfl⟩
def addTime (x y : Word) : ℕ := addCost false x y+2*(addDigits false x y).length+1
lemma runs_add {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs addBlock O bits (regs x y [] s) (regs (addDigits false x y) [] [] s)
      (addTime x y) 0 (addTime x y) := by
  dsimp only [Runs,addBlock]
  intro q w
  have h := (addition_block (k:=1) 0 1 2 (by decide) (by decide) (by decide) O (regs [] [] [] s) x y q w bits).2.2
  convert h using 1 <;> simp only [addTime,addConfig,state,tripleRegisters,pairRegisters,update_regs_zero,
    update_regs_one,update_regs_two,lastLabel,Nat.add_zero]
  rfl
lemma addTime_le (x y : Word) : addTime x y ≤ 5*(x.length+y.length)+6 := by
  have h := addDigits_length_cost false x y
  unfold addTime
  omega

def addCode : Block 1 := seq (unpack 0 1) (seq addBlock normalCode)
lemma computes_add {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes addCode O (pair x y) (binaryValue x+binaryValue y).bits
      (3*x.length+1+addTime y x+normalCost (addDigits false y x)) 0
      (3*x.length+1+addTime y x+normalCost (addDigits false y x)) := by
  have hv : binaryValue (addDigits false y x)=binaryValue x+binaryValue y := by
    simpa [Nat.add_comm] using addDigits_value false y x
  intro s bits
  have hs := split_pair O x y [] s bits
  simp only [List.append_nil] at hs
  have ha := runs_add O y x s (fun i => bits (3*x.length+1+i))
  have hn := computes_normalCode O (addDigits false y x) s (fun i => bits (3*x.length+1+(addTime y x+i)))
  rw [normalWord_eq_bits,hv] at hn
  have ht := runs_seq O bits hs (runs_seq O _ ha hn)
  simpa only [addCode,Nat.zero_add,Nat.add_assoc] using ht
lemma bounded_add {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Bounded addCode O (pair x y) (binaryValue x+binaryValue y).bits (20*(x.length+y.length+1)) := by
  have h₁ := addTime_le y x
  have h₂ := normalCost_le (addDigits false y x)
  have h₃ := (addDigits_length_cost false y x).1
  refine ⟨_,0,_,?_,Nat.zero_le _,?_,computes_add O x y⟩ <;> omega

def mulBlock : Block 1 := ⟨26,mulProgram,rfl⟩
lemma mulRegisters_regs (x y z s : Word) : mulRegisters (regs [] [] [] s) x y z []=regs x y z s := by
  funext i; fin_cases i <;> simp [mulRegisters,regs]
lemma runs_mul {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs mulBlock O bits (regs x y [] s)
      (regs (List.replicate y.length false++x) [] (mulDigits x y []) s)
      (mulCost x y []) 0 (mulCost x y []) := by
  dsimp only [Runs,mulBlock]
  intro q w
  have h := (multiplication_block (k:=1) O (regs [] [] [] s) x y q w bits).2.2
  convert h using 1 <;> simp only [mulConfig,state,mulRegisters_regs,lastLabel,Nat.add_zero]
  rfl
lemma clear_zero {n : ℕ} (O : IndependenceOracle n) (x y z s : Word) (bits : ℕ → Bool) :
    Runs (clear 0) O bits (regs x y z s) (regs [] y z s) (x.length+1) 0 (x.length+1) := by
  simpa only [update_regs_zero] using runs_clear (k:=1) 0 O (regs [] y z s) x bits
lemma move_two_zero {n : ℕ} (O : IndependenceOracle n) (x s : Word) (bits : ℕ → Bool) :
    Runs (move 2 1 0) O bits (regs [] [] x s) (regs x [] [] s) (4*x.length+2) 0 (4*x.length+2) := by
  simpa only [tripleRegisters,pairRegisters,update_regs_zero,update_regs_one,update_regs_two,List.append_nil] using
    runs_move (k:=1) 2 1 0 (by decide) (by decide) (by decide) O (regs [] [] [] s) x [] bits

def mulCode : Block 1 := seq (unpack 0 1) (seq mulBlock (seq (clear 0) (seq (move 2 1 0) normalCode)))
def mulTime (x y : Word) : ℕ :=
  3*x.length+1+mulCost y x []+(x.length+y.length+1)+(4*(mulDigits y x []).length+2)+normalCost (mulDigits y x [])
lemma computes_mul {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes mulCode O (pair x y) (binaryValue x*binaryValue y).bits (mulTime x y) 0 (mulTime x y) := by
  have hv : binaryValue (mulDigits y x [])=binaryValue x*binaryValue y := by
    simp [mulDigits_value,binaryValue,Nat.mul_comm]
  intro s bits
  have h₁ := split_pair O x y [] s bits
  simp only [List.append_nil] at h₁
  have h₂ := runs_mul O y x s (fun i => bits (3*x.length+1+i))
  have h₃ := clear_zero O (List.replicate x.length false++y) [] (mulDigits y x []) s
    (fun i => bits (3*x.length+1+(mulCost y x []+i)))
  simp only [List.length_append,List.length_replicate] at h₃
  have h₄ := move_two_zero O (mulDigits y x []) s
    (fun i => bits (3*x.length+1+(mulCost y x []+(x.length+y.length+1+i))))
  have h₅ := computes_normalCode O (mulDigits y x []) s
    (fun i => bits (3*x.length+1+(mulCost y x []+(x.length+y.length+1+(4*(mulDigits y x []).length+2+i)))))
  rw [normalWord_eq_bits,hv] at h₅
  have ht := runs_seq O bits h₁ (runs_seq O _ h₂ (runs_seq O _ h₃ (runs_seq O _ h₄ h₅)))
  simpa only [mulCode,mulTime,Nat.zero_add,Nat.add_assoc] using ht
lemma mulTime_le (x y : Word) : mulTime x y ≤ 60*(x.length+y.length+1)^2 := by
  have h₁ := mulCost_bound y x []
  have h₂ := mulDigits_length y x []
  have h₃ := normalCost_le (mulDigits y x [])
  simp only [List.length_nil,Nat.max_zero] at h₁ h₂
  unfold mulTime
  nlinarith [sq_nonneg (x.length:ℤ),sq_nonneg (y.length:ℤ)]
lemma bounded_mul {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Bounded mulCode O (pair x y) (binaryValue x*binaryValue y).bits (60*(x.length+y.length+1)^2) :=
  ⟨_,0,_,mulTime_le x y,Nat.zero_le _,mulTime_le x y,computes_mul O x y⟩

lemma computes_parallel {n : ℕ} {O : IndependenceOracle n} {p q : Block 1} {x y u v : Word}
    {t₁ q₁ w₁ t₂ q₂ w₂ : ℕ} (hp : Computes p O x u t₁ q₁ w₁) (hq : Computes q O y v t₂ q₂ w₂) :
    Computes (parallel p q) O (pair x y) (pair u v)
      (7*x.length+28*y.length+39*u.length+18*v.length+46+t₁+t₂) (q₁+q₂)
      (7*x.length+28*y.length+39*u.length+18*v.length+46+w₁+w₂) := by
  have ht := computes_seq (computes_left hp y) (computes_right hq u)
  convert ht using 1 <;> first | rfl | omega
lemma computes_fanout {n : ℕ} {O : IndependenceOracle n} {p q : Block 1} {x u v : Word}
    {t₁ q₁ w₁ t₂ q₂ w₂ : ℕ} (hp : Computes p O x u t₁ q₁ w₁) (hq : Computes q O x v t₂ q₂ w₂) :
    Computes (fanout p q) O x (pair u v)
      (43*x.length+39*u.length+18*v.length+50+t₁+t₂) (q₁+q₂)
      (43*x.length+39*u.length+18*v.length+50+w₁+w₂) := by
  have ht := computes_seq (computes_duplicate O x) (computes_parallel hp hq)
  convert ht using 1 <;> first | rfl | omega

def prependCode : Word → Block 1
  | [] => skip 1
  | b::xs => seq (prependCode xs) (push 0 b)
lemma computes_prepend {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes (prependCode x) O y (x++y) x.length 0 x.length := by
  induction x with
  | nil => exact computes_skip O y
  | cons b xs ih =>
    have hp : Computes (push 0 b) O (xs++y) (b::(xs++y)) 1 0 1 := by
      intro s bits
      simpa only [regs_zero,update_regs_zero] using runs_push O bits (regs (xs++y) [] [] s) 0 b
    have ht := computes_seq ih hp
    simpa only [prependCode,List.cons_append,List.length_cons,Nat.zero_add] using ht

def constCode (x : Word) : Block 1 := seq (clear 0) (prependCode x)
lemma computes_const {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes (constCode y) O x y (x.length+y.length+1) 0 (x.length+y.length+1) := by
  have hc : Computes (clear 0) O x [] (x.length+1) 0 (x.length+1) :=
    fun s bits => clear_zero O x [] [] s bits
  have ht := computes_seq hc (computes_prepend O y [])
  simpa only [constCode,List.append_nil,Nat.zero_add,show x.length+1+y.length=x.length+y.length+1 by omega] using ht

def selectCode (p q : Block 1) : Block 1 := seq (unpack 0 1) (fork (.pop 1 false false true) p q)
lemma computes_select {n : ℕ} {O : IndependenceOracle n} (p q : Block 1) (b : Bool) {x y : Word}
    {t a w : ℕ} (h : Computes (if b then q else p) O x y t a w) :
    Computes (selectCode p q) O (pair [b] x) y (5+t) a (5+w) := by
  intro s bits
  have hu := split_pair O [b] x [] s bits
  simp only [List.append_nil,List.length_singleton,show 3*1+1=4 by omega] at hu
  have hf : Runs (fork (.pop 1 false false true) p q) O (fun i => bits (4+i))
      (regs x [b] [] s) (regs y [] [] s) (1+t) a (1+w) := by
    cases b with
    | false =>
      have hp := h s (fun i => bits (4+(1+i)))
      have hh := fork_run_no (.pop 1 false false true) p q O (fun i => bits (4+i))
        (R:=regs x [false] [] s) (by simp [Test.result]) hp
      simpa only [Test.queries,Test.work,Nat.zero_add] using hh
    | true =>
      have hp := h s (fun i => bits (4+(1+i)))
      have hh := fork_run_yes (.pop 1 false false true) p q O (fun i => bits (4+i))
        (R:=regs x [true] [] s) (by simp [Test.result]) hp
      simpa only [Test.queries,Test.work,Nat.zero_add] using hh
  have ht := runs_seq O bits hu hf
  simpa only [selectCode,Nat.zero_add,show 4+(1+t)=5+t by omega,show 4+(1+w)=5+w by omega] using ht

def queryCode (which : Bool) : Block 1 := fork (.query which 0) (constCode [false]) (constCode [true])
lemma computes_query {n : ℕ} (O : IndependenceOracle n) (which : Bool) (x : Word) (hx : x.length=n) :
    Computes (queryCode which) O x [O which (fun i => x[i.val]?.getD false)] (n+3) 1 (3*n+3) := by
  intro s bits
  have hp (b : Bool) := computes_const O x [b] s (fun i => bits (1+i))
  have hres : (Test.query which 0).result O (bits 0) (regs x [] [] s)=
      some (O which (fun i => x[i.val]?.getD false),regs x [] [] s) := by simp [Test.result,hx]
  cases hb : O which (fun i => x[i.val]?.getD false) with
  | false =>
    rw [hb] at hres
    have ht := fork_run_no (.query which 0) (constCode [false]) (constCode [true]) O bits hres (hp false)
    simp only [Test.queries,Test.work,regs_zero,hx,List.length_singleton] at ht
    convert ht using 1 <;> first | rfl | omega
  | true =>
    rw [hb] at hres
    have ht := fork_run_yes (.query which 0) (constCode [false]) (constCode [true]) O bits hres (hp true)
    simp only [Test.queries,Test.work,regs_zero,hx,List.length_singleton] at ht
    convert ht using 1 <;> first | rfl | omega

def quadRegs (x y z u s : Word) : Registers 1 := Function.update (regs x y z s) 3 u
@[simp] lemma quadRegs_zero (x y z u s : Word) : quadRegs x y z u s 0=x := by simp [quadRegs]
@[simp] lemma quadRegs_one (x y z u s : Word) : quadRegs x y z u s 1=y := by simp [quadRegs]
@[simp] lemma quadRegs_two (x y z u s : Word) : quadRegs x y z u s 2=z := by simp [quadRegs]
@[simp] lemma quadRegs_three (x y z u s : Word) : quadRegs x y z u s 3=u := by simp [quadRegs]
@[simp] lemma quadRegs_nil (x y z s : Word) : quadRegs x y z [] s=regs x y z s := by
  funext i; fin_cases i <;> simp [quadRegs,regs]
@[simp] lemma update_quad_zero (x y z u s v : Word) : Function.update (quadRegs x y z u s) 0 v=quadRegs v y z u s := by
  funext i; fin_cases i <;> simp [quadRegs,regs]
@[simp] lemma update_quad_one (x y z u s v : Word) : Function.update (quadRegs x y z u s) 1 v=quadRegs x v z u s := by
  funext i; fin_cases i <;> simp [quadRegs,regs]
@[simp] lemma update_quad_two (x y z u s v : Word) : Function.update (quadRegs x y z u s) 2 v=quadRegs x y v u s := by
  funext i; fin_cases i <;> simp [quadRegs,regs]
@[simp] lemma update_quad_three (x y z u s v : Word) : Function.update (quadRegs x y z u s) 3 v=quadRegs x y z v s := by
  simp [quadRegs]
lemma divRegisters_quad (x y z u s : Word) : divRegisters (regs [] [] [] s) x y z u [] []=quadRegs x y z u s := by
  funext i; fin_cases i <;> simp [divRegisters,quadRegs,regs]

def divBlock : Block 1 := ⟨53,divisionProgram,rfl⟩
lemma runs_div {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs divBlock O bits (regs x y [] s)
      (quadRegs [] y (divisionWords x y [] []).1 (divisionWords x y [] []).2 s)
      (divisionCost x y []) 0 (divisionCost x y []) := by
  dsimp only [Runs,divBlock]
  intro q w
  have h := division_machine_run (k:=1) O (regs [] [] [] s) x y [] [] q w bits
  convert h using 1 <;> simp only [divisionConfig,state,divRegisters_quad,quadRegs_nil,lastLabel,Nat.add_zero]
  rfl

lemma div_prepare {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs (seq (reverse 0 2) (move 2 3 0)) O bits (regs x y [] s) (regs x.reverse y [] s)
      (6*x.length+3) 0 (6*x.length+3) := by
  have hr := runs_reverse (k:=1) 0 2 (by decide) O (regs [] y [] s) x [] bits
  simp only [pairRegisters,update_regs_zero,update_regs_two,List.append_nil] at hr
  have hm := runs_move (k:=1) 2 3 0 (by decide) (by decide) (by decide) O
    (quadRegs [] y [] [] s) x.reverse [] (fun i => bits (2*x.length+1+i))
  simp only [tripleRegisters,pairRegisters,update_quad_zero,update_quad_two,update_quad_three,
    List.append_nil,List.length_reverse] at hm
  simp only [quadRegs_nil] at hm
  have ht := runs_seq O bits hr hm
  convert ht using 1 <;> first | rfl | omega

lemma div_finish {n : ℕ} (O : IndependenceOracle n) (x r q s : Word) (bits : ℕ → Bool) :
    Runs (seq (clear 1) (seq (pack 2 3) (move 3 1 0))) O bits (quadRegs [] x r q s)
      (regs (pair r q) [] [] s) (x.length+11*r.length+4*q.length+9) 0
      (x.length+11*r.length+4*q.length+9) := by
  have h₁ := runs_clear (k:=1) 1 O (quadRegs [] [] r q s) x bits
  simp only [update_quad_one] at h₁
  have h₂ := runs_pack (k:=1) 2 3 (by decide) O (quadRegs [] [] [] [] s) r q
    (fun i => bits (x.length+1+i))
  simp only [pairRegisters,update_quad_two,update_quad_three] at h₂
  change Runs (pack 2 3) O _ (quadRegs [] [] r q s) (quadRegs [] [] [] (pair r q) s) _ _ _ at h₂
  have h₃ := runs_move (k:=1) 3 1 0 (by decide) (by decide) (by decide) O (quadRegs [] [] [] [] s)
    (pair r q) [] (fun i => bits (x.length+1+(3*r.length+2+i)))
  simp only [tripleRegisters,pairRegisters,update_quad_zero,update_quad_one,update_quad_three,
    List.append_nil] at h₃
  simp only [quadRegs_nil] at h₃
  have ht := runs_seq O bits h₁ (runs_seq O _ h₂ h₃)
  convert ht using 1 <;> first | rfl | simp only [pair_length]; omega

def rawDivCode : Block 1 := seq (unpack 0 1)
  (seq (seq (reverse 0 2) (move 2 3 0)) (seq divBlock
    (seq (clear 1) (seq (pack 2 3) (move 3 1 0)))))
def divResult (x y : Word) : Word × Word := divisionWords y.reverse x [] []
def rawDivTime (x y : Word) : ℕ :=
  4*x.length+6*y.length+11*(divResult x y).1.length+4*(divResult x y).2.length+13+divisionCost y.reverse x []
lemma computes_rawDiv {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes rawDivCode O (pair x y) (pair (divResult x y).1 (divResult x y).2)
      (rawDivTime x y) 0 (rawDivTime x y) := by
  intro s bits
  have h₁ := split_pair O x y [] s bits
  simp only [List.append_nil] at h₁
  have h₂ := div_prepare O y x s (fun i => bits (3*x.length+1+i))
  have h₃ := runs_div O y.reverse x s (fun i => bits (3*x.length+1+(6*y.length+3+i)))
  have h₄ := div_finish O x (divResult x y).1 (divResult x y).2 s
    (fun i => bits (3*x.length+1+(6*y.length+3+(divisionCost y.reverse x []+i))))
  have ht := runs_seq O bits h₁ (runs_seq O _ h₂ (runs_seq O _ h₃ h₄))
  convert ht using 1 <;> first | rfl | unfold rawDivTime; omega

lemma divisionWords_length (xs ys zs ws : Word) :
    (divisionWords xs ys zs ws).1.length ≤ max ys.length zs.length+xs.length ∧
    (divisionWords xs ys zs ws).2.length = xs.length+ws.length := by
  induction xs generalizing zs ws with
  | nil => simp only [divisionWords,List.length_nil,Nat.add_zero,Nat.zero_add]; exact ⟨Nat.le_max_right _ _,True.intro⟩
  | cons x xs ih =>
    have hh := ih (divisionRemainder ys (x::zs)) (divisionDigit ys (x::zs)::ws)
    have hr := divisionRemainder_length ys (x::zs)
    simp only [divisionWords,List.length_cons] at *
    constructor <;> omega
lemma divResult_length (x y : Word) : (divResult x y).1.length ≤ x.length+y.length ∧
    (divResult x y).2.length=y.length := by
  simpa only [divResult,List.length_reverse,List.length_nil,Nat.max_zero,Nat.add_zero] using divisionWords_length y.reverse x [] []
lemma rawDivTime_le (x y : Word) : rawDivTime x y ≤ 100*(x.length+y.length+1)^2 := by
  have hd := divisionCost_bound y.reverse x [] x.length le_rfl (by simp)
  have hl := divResult_length x y
  simp only [List.length_reverse] at hd
  unfold rawDivTime
  nlinarith

def divCode : Block 1 := seq rawDivCode (parallel normalCode normalCode)
def normalizedResult (x y : Word) : Word := pair (binaryValue (divResult x y).1).bits (binaryValue (divResult x y).2).bits
lemma bounded_div {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Bounded divCode O (pair x y) (normalizedResult x y) (300*(x.length+y.length+1)^2) := by
  have h₁ := computes_rawDiv O x y
  have h₂ := computes_parallel (computes_normalCode O (divResult x y).1) (computes_normalCode O (divResult x y).2)
  have ht := computes_seq h₁ h₂
  simp only [normalWord_eq_bits] at ht
  have hl := divResult_length x y
  have hr := rawDivTime_le x y
  have hn₁ := normal_length (divResult x y).1
  have hn₂ := normal_length (divResult x y).2
  have hc₁ := normalCost_le (divResult x y).1
  have hc₂ := normalCost_le (divResult x y).2
  rw [normalWord_eq_bits] at hn₁ hn₂
  refine ⟨_,0,_,?_,Nat.zero_le _,?_,ht⟩ <;> nlinarith
lemma normalizedResult_pos (x y : Word) (hx : 0 < binaryValue x) :
    normalizedResult x y=pair (binaryValue y%binaryValue x).bits (binaryValue y/binaryValue x).bits := by
  have hh := divisionWords_correct y.reverse x hx
  simpa only [normalizedResult,divResult,List.reverse_reverse] using congrArg₂ (fun a b : ℕ => pair a.bits b.bits) hh.1 hh.2

def cmpLabel (i : Fin 10) : Fin 11 := ⟨i.val,by omega⟩
def cmpBlock : Block 1 where
  size := 10
  code := fun pc => if h : pc.val < 8 then
      (compareProgram (1 : Fin 9) 0 ⟨pc.val,by omega⟩).relabel cmpLabel
    else if pc.val=8 then .push 0 false 10
    else if pc.val=9 then .push 0 true 10 else .halt
  exit_halt := rfl
lemma cmpBlock_body (i : Fin 10) (h : compareProgram (1 : Fin 9) 0 i ≠ .halt) :
    cmpBlock.code (cmpLabel i)=(compareProgram (1 : Fin 9) 0 i).relabel cmpLabel := by
  have hi : i.val<8 := by
    by_contra hn
    have hiv := i.isLt
    have : i.val=8 ∨ i.val=9 := by omega
    rcases this with hi|hi <;> simp [compareProgram,hi] at h
  simp [cmpBlock,cmpLabel,hi]
lemma runs_cmp {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs cmpBlock O bits (regs y x [] s) (regs [decide (binaryValue x<binaryValue y)] [] [] s)
      (2*max x.length y.length+3) 0 (2*max x.length y.length+3) := by
  intro q w
  have hh := comparison_block (1 : Fin 9) 0 (by decide) O (regs [] [] [] s) x y q w bits
  simp only [pairRegisters,update_regs_zero,update_regs_one] at hh
  have hp := execution_relabel_before_any_halt (compareProgram (1 : Fin 9) 0) cmpBlock.code
    cmpLabel cmpBlock_body O (state (regs y x [] s) 0 q w) bits (2*max x.length y.length+2)
    (by rw [show state (regs y x [] s) 0 q w=compareConfig (regs y x [] s) 0 q w by rfl,hh]; rfl)
  rw [show state (regs y x [] s) 0 q w=compareConfig (regs y x [] s) 0 q w by rfl,hh] at hp
  change execution cmpBlock.code O (state (regs y x [] s) 0 q w) bits (2*max x.length y.length+2)=_ at hp
  rw [show 2*max x.length y.length+3=(2*max x.length y.length+2)+1 by omega,execution_add,hp]
  by_cases h : binaryValue x<binaryValue y <;>
    simp [h,relabelConfig,cmpLabel,compareConfig,state,execution,machineStep,cmpBlock,lastLabel,Nat.add_assoc]

def cmpCode : Block 1 := seq (unpack 0 1) cmpBlock
lemma computes_cmp {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes cmpCode O (pair x y) [decide (binaryValue x<binaryValue y)]
      (3*x.length+2*max x.length y.length+4) 0 (3*x.length+2*max x.length y.length+4) := by
  intro s bits
  have hu := split_pair O x y [] s bits
  simp only [List.append_nil] at hu
  have hr := runs_cmp O x y s (fun i => bits (3*x.length+1+i))
  have hh := runs_seq O bits hu hr
  convert hh using 1 <;> first | rfl | omega
lemma bounded_cmp {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Bounded cmpCode O (pair x y) [decide (binaryValue x<binaryValue y)] (5*(x.length+y.length+1)) := by
  refine ⟨_,0,_,?_,Nat.zero_le _,?_,computes_cmp O x y⟩ <;> omega

def loopAccum {A : Type*} (f : A → A) (g : A → ℕ → ℕ) : ℕ → A → ℕ
  | 0,_ => 0
  | m+1,x => g x m+loopAccum f g m (f x)

theorem runs_repeat {k n : ℕ} {A : Type*} (p : Block k) (a : Fin (k+8))
    (O : IndependenceOracle n) (encode : A → Registers k) (f : A → A)
    (ticks queries work : A → ℕ → ℕ)
    (body : ∀ v xs bits, Runs p O bits (Function.update (encode v) a xs)
      (Function.update (encode (f v)) a xs) (ticks v xs.length) (queries v xs.length) (work v xs.length))
    (v : A) (xs : Word) (bits : ℕ → Bool) :
    Runs (repeatBlock p a) O bits (Function.update (encode v) a xs)
      (Function.update (encode (loopState f xs.length v)) a [])
      (xs.length+loopAccum f ticks xs.length v+1) (loopAccum f queries xs.length v)
      (xs.length+loopAccum f work xs.length v+1) := by
  dsimp only [Runs, repeatBlock]
  intro q c
  induction xs generalizing v q c bits with
  | nil =>
    have h := repeatProgram_empty p.code a O (encode v) q c bits
    simpa [Runs,repeatBlock,state,loopConfig,loopAccum,loopState] using h
  | cons x xs ih =>
    have hb := body v xs (fun i => bits (1+i)) q (c+1)
    have hnone : (execution p.code O (state (Function.update (encode v) a xs) 0 q (c+1))
        (fun i => bits (1+i)) (ticks v xs.length)).output=none := by rw [hb]; rfl
    have hl := execution_relabel_before_halt p.code (repeatProgram p.code a) (loopLabel p.size)
      (lastLabel p.size) p.exit_halt (repeatProgram_body p.code a) O _ (fun i => bits (1+i))
      (ticks v xs.length) hnone
    have hfirst : execution (repeatProgram p.code a) O
        (state (Function.update (encode v) a (x::xs)) 0 q c) bits (1+ticks v xs.length)=
        state (Function.update (encode (f v)) a xs) 0 (q+queries v xs.length) (c+1+work v xs.length) := by
      rw [execution_add]
      change execution _ O (execution (repeatProgram p.code a) O
        (loopConfig (Function.update (encode v) a (x::xs)) 0 q c) bits 1) _ _ = _
      rw [repeatProgram_pop]
      change execution _ O (relabelConfig _ (state (Function.update (encode v) a xs) 0 q (c+1))) _ _ = _
      rw [hl,hb]
      simp [relabelConfig,state,loopLabel_last]
    simp only [List.length_cons,loopAccum,loopState]
    rw [show xs.length+1+(ticks v xs.length+loopAccum f ticks xs.length (f v))+1=
      (1+ticks v xs.length)+(xs.length+loopAccum f ticks xs.length (f v)+1) by omega,
      execution_add,hfirst]
    have hi := ih (f v) (fun i => bits (1+ticks v xs.length+i))
      (q+queries v xs.length) (c+1+work v xs.length)
    change execution (repeatProgram p.code a) O _ _ _ = _ at hi
    rw [hi]
    congr 1 <;> omega

lemma loopAccum_le {A : Type*} (f : A → A) (g : A → ℕ → ℕ) (m B : ℕ)
    (h : ∀ x i, i < m → g x i ≤ B) (x : A) : loopAccum f g m x ≤ m * B := by
  induction m generalizing x with
  | zero => simp [loopAccum]
  | succ m ih =>
    have h₁ := h x m (by omega)
    have h₂ := ih (fun x i hi => h x i (by omega)) (f x)
    simpa only [loopAccum,Nat.succ_mul] using Nat.add_le_add h₁ h₂ |>.trans (by omega)

lemma save_one {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs (pack 1 8) O bits (regs x y [] s) (regs x [] [] (pair y s))
      (3*y.length+2) 0 (3*y.length+2) := by
  simpa only [pair,pairRegisters,update_regs_one,update_regs_eight] using
    runs_pack (k:=1) 1 8 (by decide) O (regs x [] [] []) y s bits

def iterationBody (p : Block 1) : Block 1 := seq (pack 1 8) (seq p (unpack 8 1))
lemma iteration_body {n : ℕ} {O : IndependenceOracle n} {p : Block 1} {x y : Word}
    {t q w : ℕ} (h : Computes p O x y t q w) (counter saved : Word) (bits : ℕ → Bool) :
    Runs (iterationBody p) O bits (regs x counter [] saved) (regs y counter [] saved)
      (6*counter.length+3+t) q (6*counter.length+3+w) := by
  have hs := save_one O x counter saved bits
  have hp := h (pair counter saved) (fun i => bits (3*counter.length+2+i))
  have hr := restore_one O y counter saved (fun i => bits (3*counter.length+2+(t+i)))
  have ht := runs_seq O bits hs (runs_seq O _ hp hr)
  convert ht using 1 <;> first | rfl | omega

def iterateCode (p : Block 1) : Block 1 := seq (unpack 0 1) (repeatBlock (iterationBody p) 1)
lemma computes_iterate {n : ℕ} {A : Type*} (O : IndependenceOracle n) (p : Block 1)
    (encode : A → Word) (f : A → A) (t q w : A → ℕ)
    (h : ∀ x, Computes p O (encode x) (encode (f x)) (t x) (q x) (w x)) (x : A) (counter : Word) :
    Computes (iterateCode p) O (pair counter (encode x)) (encode (loopState f counter.length x))
      (4*counter.length+loopAccum f (fun x i => 6*i+3+t x) counter.length x+2)
      (loopAccum f (fun x _ => q x) counter.length x)
      (4*counter.length+loopAccum f (fun x i => 6*i+3+w x) counter.length x+2) := by
  intro saved bits
  have hs := split_pair O counter (encode x) [] saved bits
  simp only [List.append_nil] at hs
  have hr := runs_repeat (iterationBody p) 1 O (fun x => regs (encode x) [] [] saved) f
    (fun x i => 6*i+3+t x) (fun x _ => q x) (fun x i => 6*i+3+w x)
    (by intro x xs bits; simpa only [update_regs_one] using iteration_body (h x) xs saved bits)
    x counter (fun i => bits (3*counter.length+1+i))
  simp only [update_regs_one] at hr
  have ht := runs_seq O bits hs hr
  convert ht using 1 <;> first | rfl | omega

lemma bounded_iterate {n : ℕ} {A : Type*} (O : IndependenceOracle n) (p : Block 1)
    (encode : A → Word) (f : A → A) (B : ℕ)
    (h : ∀x,Bounded p O (encode x) (encode (f x)) B) (x : A) (counter : Word) :
    Bounded (iterateCode p) O (pair counter (encode x)) (encode (loopState f counter.length x))
      (counter.length*(6*counter.length+B+7)+2) := by
  classical
  choose t q w ht hq hw hc using h
  have hc' := computes_iterate O p encode f t q w hc x counter
  have ht' := loopAccum_le f (fun x i => 6*i+3+t x) counter.length (6*counter.length+3+B)
    (by intro x i hi; have := ht x; omega) x
  have hw' := loopAccum_le f (fun x i => 6*i+3+w x) counter.length (6*counter.length+3+B)
    (by intro x i hi; have := hw x; omega) x
  have hq' := loopAccum_le f (fun x _ => q x) counter.length B (by intro x _ _; exact hq x) x
  refine ⟨_,_,_,?_,?_,?_,hc'⟩ <;> nlinarith

def words : List Word → Word
  | [] => []
  | x::xs => true :: pair x (words xs)
lemma words_length (xs : List Word) : (words xs).length = 2*(xs.map List.length).sum+2*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [words,List.length_cons,pair_length,List.map_cons,List.sum_cons,ih]; omega

def foldWords {A X : Type*} (f : X → A → A) : List X → A → A
  | [],s => s
  | x::xs,s => foldWords f xs (f x s)
def foldCharge {A X : Type*} (f : X → A → A) (g : X → List X → A → ℕ) : List X → A → ℕ
  | [],_ => 0
  | x::xs,s => g x xs s+foldCharge f g xs (f x s)

lemma runs_repeat_cons {k n : ℕ} {p : Block k} {a : Fin (k+8)} {O : IndependenceOracle n}
    {bits : ℕ → Bool} {R R' R'' : Registers k} {b : Bool} {xs : Word}
    {t q w u v z : ℕ}
    (hp : Runs p O (fun i => bits (1+i)) (Function.update R a xs) R' t q w)
    (hi : Runs (repeatBlock p a) O (fun i => bits (1+t+i)) R' R'' u v z) :
    Runs (repeatBlock p a) O bits (Function.update R a (b::xs)) R''
      (1+t+u) (q+v) (1+w+z) := by
  dsimp only [Runs, repeatBlock] at *
  intro q₀ w₀
  have hb := hp q₀ (w₀+1)
  have hnone : (execution p.code O (state (Function.update R a xs) 0 q₀ (w₀+1))
      (fun i => bits (1+i)) t).output=none := by rw [hb]; rfl
  have hl := execution_relabel_before_halt p.code (repeatProgram p.code a) (loopLabel p.size)
      (lastLabel p.size) p.exit_halt (repeatProgram_body p.code a) O _ (fun i => bits (1+i)) t hnone
  rw [execution_add,execution_add]
  change execution _ O (execution _ O (execution (repeatProgram p.code a) O
    (loopConfig (Function.update R a (b::xs)) 0 q₀ w₀) bits 1) _ _) _ _ = _
  rw [repeatProgram_pop]
  change execution _ O (execution _ O (relabelConfig _ (state (Function.update R a xs) 0 q₀ (w₀+1))) _ _) _ _ = _
  rw [hl,hb]
  simp only [relabelConfig,state,loopLabel_last]
  have hh := hi (q₀+q) (w₀+1+w)
  simpa [state,Nat.add_assoc] using hh

lemma unpack_one_two {n : ℕ} (O : IndependenceOracle n) (a x tail s : Word) (bits : ℕ → Bool) :
    Runs (unpack 1 2) O bits (regs a (pair x tail) [] s) (regs a tail x s)
      (3*x.length+1) 0 (3*x.length+1) := by
  simpa only [pair,pairRegisters,update_regs_one,update_regs_two] using
    runs_unpack_packed (k:=1) 1 2 (by decide) O (regs a [] [] s) x tail bits
lemma pack_two_zero {n : ℕ} (O : IndependenceOracle n) (a x s : Word) (bits : ℕ → Bool) :
    Runs (pack 2 0) O bits (regs a [] x s) (regs (pair x a) [] [] s)
      (3*x.length+2) 0 (3*x.length+2) := by
  simpa only [pair,pairRegisters,update_regs_zero,update_regs_two] using
    runs_pack (k:=1) 2 0 (by decide) O (regs [] [] [] s) x a bits
lemma save_one_with_two {n : ℕ} (O : IndependenceOracle n) (a y x s : Word) (bits : ℕ → Bool) :
    Runs (pack 1 8) O bits (regs a y x s) (regs a [] x (pair y s))
      (3*y.length+2) 0 (3*y.length+2) := by
  simpa only [pair,pairRegisters,update_regs_one,update_regs_eight] using
    runs_pack (k:=1) 1 8 (by decide) O (regs a [] x []) y s bits

def listBody (p : Block 1) : Block 1 :=
  seq (unpack 1 2) (seq (pack 1 8) (seq (pack 2 0) (seq p (unpack 8 1))))
lemma list_body {n : ℕ} {O : IndependenceOracle n} {p : Block 1} {x a b : Word}
    {t q w : ℕ} (h : Computes p O (pair x a) b t q w) (tail saved : Word) (bits : ℕ → Bool) :
    Runs (listBody p) O bits (regs a (pair x tail) [] saved) (regs b tail [] saved)
      (6*x.length+6*tail.length+6+t) q (6*x.length+6*tail.length+6+w) := by
  have h₁ := unpack_one_two O a x tail saved bits
  have h₂ := save_one_with_two O a tail x saved (fun i => bits (3*x.length+1+i))
  have h₃ := pack_two_zero O a x (pair tail saved) (fun i => bits (3*x.length+1+(3*tail.length+2+i)))
  have h₄ := h (pair tail saved) (fun i => bits (3*x.length+1+(3*tail.length+2+(3*x.length+2+i))))
  have h₅ := restore_one O b tail saved (fun i => bits (3*x.length+1+(3*tail.length+2+(3*x.length+2+(t+i)))))
  have ht := runs_seq O bits h₁ (runs_seq O _ h₂ (runs_seq O _ h₃ (runs_seq O _ h₄ h₅)))
  convert ht using 1 <;> first | rfl | omega

lemma list_loop {n : ℕ} {A X : Type*} (O : IndependenceOracle n) (p : Block 1)
    (encode : A → Word) (encX : X → Word) (f : X → A → A) (t q w : X → A → ℕ)
    (h : ∀ x a, Computes p O (pair (encX x) (encode a)) (encode (f x a)) (t x a) (q x a) (w x a))
    (xs : List X) (a : A) (saved : Word) (bits : ℕ → Bool) :
    Runs (repeatBlock (listBody p) 1) O bits (regs (encode a) (words (xs.map encX)) [] saved)
      (regs (encode (foldWords f xs a)) [] [] saved)
      (1+foldCharge f (fun x tail a => 7+6*(encX x).length+6*(words (tail.map encX)).length+t x a) xs a)
      (foldCharge f (fun x _ a => q x a) xs a)
      (1+foldCharge f (fun x tail a => 7+6*(encX x).length+6*(words (tail.map encX)).length+w x a) xs a) := by
  induction xs generalizing a bits with
  | nil =>
    dsimp only [Runs, repeatBlock]
    intro q₀ w₀
    simpa only [repeatBlock,state,loopConfig,words,List.map_nil,foldWords,foldCharge,Nat.add_zero,
      update_regs_one] using repeatProgram_empty (listBody p).code 1 O (regs (encode a) [] [] saved) q₀ w₀ bits
  | cons x xs ih =>
    have hb := list_body (h x a) (words (xs.map encX)) saved (fun i => bits (1+i))
    have hr := runs_repeat_cons (R:=regs (encode a) [] [] saved) (b:=true)
      (by simpa only [update_regs_one] using hb)
      (ih (f x a) (fun i => bits (1+(6*(encX x).length+6*(words (xs.map encX)).length+6+t x a)+i)))
    simp only [update_regs_one] at hr
    convert hr using 1 <;> first | rfl | simp only [foldCharge]; omega

def foldCode (p : Block 1) : Block 1 := seq (unpack 0 1) (repeatBlock (listBody p) 1)
lemma computes_fold {n : ℕ} {A X : Type*} (O : IndependenceOracle n) (p : Block 1)
    (encode : A → Word) (encX : X → Word) (f : X → A → A) (t q w : X → A → ℕ)
    (h : ∀ x a, Computes p O (pair (encX x) (encode a)) (encode (f x a)) (t x a) (q x a) (w x a))
    (xs : List X) (a : A) :
    Computes (foldCode p) O (pair (words (xs.map encX)) (encode a)) (encode (foldWords f xs a))
      (3*(words (xs.map encX)).length+2+foldCharge f (fun x tail a => 7+6*(encX x).length+6*(words (tail.map encX)).length+t x a) xs a)
      (foldCharge f (fun x _ a => q x a) xs a)
      (3*(words (xs.map encX)).length+2+foldCharge f (fun x tail a => 7+6*(encX x).length+6*(words (tail.map encX)).length+w x a) xs a) := by
  intro saved bits
  have hs := split_pair O (words (xs.map encX)) (encode a) [] saved bits
  simp only [List.append_nil] at hs
  have hl := list_loop O p encode encX f t q w h xs a saved (fun i => bits (3*(words (xs.map encX)).length+1+i))
  have ht := runs_seq O bits hs hl
  convert ht using 1 <;> first | rfl | omega

def reverseCode : Block 1 := seq (reverse 0 1) (move 1 2 0)
lemma computes_reverse {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    Computes reverseCode O x x.reverse (6*x.length+3) 0 (6*x.length+3) := by
  intro s bits
  have hr := runs_reverse (k:=1) 0 1 (by decide) O (regs [] [] [] s) x [] bits
  simp only [pairRegisters,update_regs_zero,update_regs_one,List.append_nil] at hr
  have hm := move_one_zero O x.reverse [] s (fun i => bits (2*x.length+1+i))
  have ht := runs_seq O bits hr hm
  simpa only [reverseCode,List.append_nil,List.length_reverse,Nat.zero_add,
    show 2*x.length+1+(4*x.length+2)=6*x.length+3 by omega] using ht

def boolListBlock : Block 1 where
  size := 7
  code := fun pc => match pc.val with
    | 0 => .pop 1 7 1 2
    | 1 => .push 0 true 3
    | 2 => .push 0 true 4
    | 3 => .push 0 false 5
    | 4 => .push 0 true 5
    | 5 => .push 0 false 6
    | 6 => .push 0 true 0
    | _ => .halt
  exit_halt := rfl
lemma boolList_push (b : Bool) (s : Word) : true::false::b::true::s=true::pair [b] s := rfl
lemma runs_boolList {n : ℕ} (O : IndependenceOracle n) (x y s : Word) (bits : ℕ → Bool) :
    Runs boolListBlock O bits (regs (words (y.map (fun b => [b]))) x [] s)
      (regs (words ((x.reverse++y).map (fun b => [b]))) [] [] s) (5*x.length+1) 0 (5*x.length+1) := by
  intro q w
  induction x generalizing y w bits with
  | nil => simp [execution,machineStep,boolListBlock,state,lastLabel]
  | cons b xs ih =>
    have hh : execution boolListBlock.code O
        (state (regs (words (y.map (fun b => [b]))) (b::xs) [] s) 0 q w) bits 5=
        state (regs (words ((b::y).map (fun b => [b]))) xs [] s) 0 q (w+5) := by
      cases b <;> simp [execution,machineStep,boolListBlock,state,words,pair,bitFrame,Nat.add_assoc] <;> rfl
    rw [List.length_cons,show 5*(xs.length+1)+1=5+(5*xs.length+1) by omega,execution_add,hh,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    congr 1; omega

def boolListCode : Block 1 := seq (reverse 0 1) boolListBlock
lemma computes_boolList {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    Computes boolListCode O x (words (x.map (fun b => [b]))) (7*x.length+2) 0 (7*x.length+2) := by
  intro s bits
  have hr := runs_reverse (k:=1) 0 1 (by decide) O (regs [] [] [] s) x [] bits
  simp only [pairRegisters,update_regs_zero,update_regs_one,List.append_nil] at hr
  have hb := runs_boolList O x.reverse [] s (fun i => bits (2*x.length+1+i))
  simp only [List.map_nil,words,List.reverse_reverse,List.append_nil,List.length_reverse] at hb
  have ht := runs_seq O bits hr hb
  convert ht using 1 <;> first | rfl | omega

def consWordCode : Block 1 := seq (unpack 0 1)
  (fork (.pop 1 false false true) (push 0 false) (push 0 true))
lemma computes_consWord {n : ℕ} (O : IndependenceOracle n) (b : Bool) (x : Word) :
    Computes consWordCode O (pair [b] x) (b::x) 6 0 6 := by
  have h (b : Bool) : Computes (push 0 b) O x (b::x) 1 0 1 := by
    intro s bits
    simpa only [regs_zero,update_regs_zero] using runs_push O bits (regs x [] [] s) 0 b
  have ht := computes_select (push 0 false) (push 0 true) b (x:=x) (y:=b::x) (by cases b <;> exact h _)
  exact ht

def consListCode : Block 1 := push 0 true
lemma computes_consList {n : ℕ} (O : IndependenceOracle n) (x : Word) (xs : List Word) :
    Computes consListCode O (pair x (words xs)) (words (x::xs)) 1 0 1 := by
  intro s bits
  simpa only [regs_zero,update_regs_zero,consListCode,words] using runs_push O bits (regs (pair x (words xs)) [] [] s) 0 true

def appendCode : Block 1 := seq (unpack 0 1) (move 1 2 0)
lemma computes_append {n : ℕ} (O : IndependenceOracle n) (x y : Word) :
    Computes appendCode O (pair x y) (x++y) (7*x.length+3) 0 (7*x.length+3) := by
  intro s bits
  have hs := split_pair O x y [] s bits
  simp only [List.append_nil] at hs
  have hm := move_one_zero O x y s (fun i => bits (3*x.length+1+i))
  simpa only [appendCode,Nat.zero_add,show 3*x.length+1+(4*x.length+2)=7*x.length+3 by omega] using
    runs_seq O bits hs hm

def subBlock : Block 1 := ⟨16,subProgram 1 0 2,rfl⟩
def subTime (x y : Word) : ℕ := subCost false x y+2*(subDigits false x y).length+1
lemma runs_sub {n : ℕ} (O : IndependenceOracle n) (x y s : Word)
    (hxy : binaryValue y≤binaryValue x) (bits : ℕ → Bool) :
    Runs subBlock O bits (regs y x [] s) (regs [] (subDigits false x y) [] s)
      (subTime x y) 0 (subTime x y) := by
  dsimp only [Runs,subBlock]
  intro q w
  have h := (subtraction_block (k:=1) 1 0 2 (by decide) (by decide) (by decide) O
    (regs [] [] [] s) x y hxy q w bits).2.2
  convert h using 1 <;> simp only [subTime,subConfig,state,tripleRegisters,pairRegisters,update_regs_zero,
    update_regs_one,update_regs_two,lastLabel,Nat.add_zero]
  rfl

def subCode : Block 1 := seq (unpack 0 1) (seq subBlock (seq (move 1 2 0) normalCode))
lemma computes_sub {n : ℕ} (O : IndependenceOracle n) (x y : Word)
    (hxy : binaryValue y≤binaryValue x) :
    Computes subCode O (pair x y) (binaryValue x-binaryValue y).bits
      (3*x.length+1+subTime x y+4*(subDigits false x y).length+2+normalCost (subDigits false x y)) 0
      (3*x.length+1+subTime x y+4*(subDigits false x y).length+2+normalCost (subDigits false x y)) := by
  have hv := (subtraction_block (k:=1) 1 0 2 (by decide) (by decide) (by decide) O
    (regs [] [] [] []) x y hxy 0 0 (fun _ => false)).1
  intro s bits
  have hs := split_pair O x y [] s bits
  simp only [List.append_nil] at hs
  have hd := runs_sub O x y s hxy (fun i => bits (3*x.length+1+i))
  have hm := move_one_zero O (subDigits false x y) [] s (fun i => bits (3*x.length+1+(subTime x y+i)))
  simp only [List.append_nil] at hm
  have hn := computes_normalCode O (subDigits false x y) s
    (fun i => bits (3*x.length+1+(subTime x y+(4*(subDigits false x y).length+2+i))))
  rw [normalWord_eq_bits,hv] at hn
  have hh := runs_seq O bits hs (runs_seq O _ hd (runs_seq O _ hm hn))
  convert hh using 1 <;> first | rfl | omega
lemma bounded_sub {n : ℕ} (O : IndependenceOracle n) (x y : Word)
    (hxy : binaryValue y≤binaryValue x) :
    Bounded subCode O (pair x y) (binaryValue x-binaryValue y).bits (30*(x.length+y.length+1)) := by
  have h₁ := subDigits_length_cost false x y
  have h₂ := normalCost_le (subDigits false x y)
  refine ⟨_,0,_,?_,Nat.zero_le _,?_,computes_sub O x y hxy⟩ <;> dsimp only [subTime] <;> omega

def rankPrep : Block 1 where
  size := 5
  code := fun pc => match pc.val with
    | 0 => .pop 0 5 1 3
    | 1 => .push 2 false 2
    | 2 => .push 1 false 0
    | 3 => .push 2 true 4
    | 4 => .push 1 false 0
    | _ => .halt
  exit_halt := rfl
lemma runs_rankPrep {n : ℕ} (O : IndependenceOracle n) (x y z s : Word) (bits : ℕ → Bool) :
    Runs rankPrep O bits (regs x y z s)
      (regs [] (List.replicate x.length false++y) (x.reverse++z) s) (3*x.length+1) 0 (3*x.length+1) := by
  dsimp only [Runs]
  intro q w
  induction x generalizing y z w bits with
  | nil => simp [execution,machineStep,rankPrep,state,lastLabel]
  | cons b xs ih =>
    have h : execution rankPrep.code O (state (regs (b::xs) y z s) 0 q w) bits 3=
        state (regs xs (false::y) (b::z) s) 0 q (w+3) := by
      cases b <;> simp [execution,machineStep,rankPrep,state,Nat.add_assoc] <;> rfl
    rw [List.length_cons,show 3*(xs.length+1)+1=3+(3*xs.length+1) by omega,execution_add,h,ih]
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append,Nat.add_zero]
    congr 1
    · simp [List.replicate_add,List.append_assoc]
    · omega

lemma update_regs_three_empty (x y z s : Word) : Function.update (regs x y z s) 3 []=regs x y z s := by
  funext i; fin_cases i <;> simp [regs]
lemma greedyRegisters_regs (x y z s : Word) : greedyRegisters (regs [] [] [] s) x y z []=regs x y z s := by
  funext i; fin_cases i <;> simp [greedyRegisters,regs]

def readyRank (which : Bool) : Block 1 := ⟨32,rankProgram which,rfl⟩
def rankCode (which : Bool) : Block 1 := seq rankPrep (seq (move 2 3 0) (seq (readyRank which) normalCode))
def rankWord {n : ℕ} (O : IndependenceOracle n) (which : Bool) (x : Word) : ℕ :=
  binaryValue (rankBits which O x.reverse)
lemma popcountBits_length (xs ys : Word) : (popcountBits xs ys).length≤xs.length+ys.length := by
  induction xs generalizing ys with
  | nil => simp [popcountBits]
  | cons b xs ih =>
    cases b with
    | false => simpa only [popcountBits,Bool.false_eq_true,ite_false,List.length_cons] using
        (ih ys).trans (by omega)
    | true =>
      have h := ih (incrementBits ys)
      have hi := incrementBits_length ys
      simp only [popcountBits,ite_true,List.length_cons]
      omega
lemma rankBits_length {n : ℕ} (O : IndependenceOracle n) (which : Bool) (x : Word) :
    (rankBits which O x).length≤x.length := by
  simpa only [rankBits,wordGreedy_length,List.length_nil,Nat.add_zero] using
    popcountBits_length (wordGreedy (wordOracle which O) x []) []
lemma computes_rank {n : ℕ} (O : IndependenceOracle n) (which : Bool) (x : Word) (hx : x.length=n) :
    Computes (rankCode which) O x (rankWord O which x).bits
      (7*n+3+rankTime which O x.reverse+normalCost (rankBits which O x.reverse))
      (greedyCalls x.reverse)
      (7*n+3+rankWork which O x.reverse+normalCost (rankBits which O x.reverse)) := by
  intro s bits
  have hp := runs_rankPrep O x [] [] s bits
  simp only [hx,List.append_nil] at hp
  have hm := runs_move (k:=1) 2 3 0 (by decide) (by decide) (by decide) O
    (regs [] (List.replicate n false) [] s) x.reverse [] (fun i => bits (3*n+1+i))
  simp only [tripleRegisters,pairRegisters,update_regs_zero,update_regs_two,update_regs_three_empty,
    List.append_nil,List.length_reverse,hx] at hm
  have hr : Runs (readyRank which) O (fun i => bits (3*n+1+(4*n+2+i)))
      (regs x.reverse (List.replicate n false) [] s) (regs (rankBits which O x.reverse) [] [] s)
      (rankTime which O x.reverse) (greedyCalls x.reverse) (rankWork which O x.reverse) := by
    intro q w
    convert rank_run which O (regs [] [] [] s) x.reverse (by simpa only [List.length_reverse] using hx) q w (fun i => bits (3*n+1+(4*n+2+i))) using 1 <;>
      (try simp only [readyRank,state,rankConfig,greedyRegisters_regs,lastLabel]) <;> rfl
  have hn := computes_normalCode O (rankBits which O x.reverse) s
    (fun i => bits (3*n+1+(4*n+2+(rankTime which O x.reverse+i))))
  rw [normalWord_eq_bits] at hn
  have hh := runs_seq O bits hp (runs_seq O _ hm (runs_seq O _ hr hn))
  convert hh using 1 <;> first | rfl | omega
lemma bounded_rank {n : ℕ} (O : IndependenceOracle n) (which : Bool) (x : Word) (hx : x.length=n) :
    Bounded (rankCode which) O x (rankWord O which x).bits (100*(n+1)^2) := by
  have hr : x.reverse.length=n := by simpa only [List.length_reverse] using hx
  have ht := rankTime_bound which O x.reverse hr
  have hw := rankWork_bound which O x.reverse hr
  have hl := rankBits_length O which x.reverse
  have hn := normalCost_le (rankBits which O x.reverse)
  have hq := greedyCalls_bound x.reverse
  simp only [List.length_reverse,hx] at hl hq
  refine ⟨_,_,_,?_,?_,?_,computes_rank O which x hx⟩ <;> nlinarith

lemma rankWord_correct {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (which : Bool) (x : Word) (hx : x.length=n) :
    rankWord O which x=((if which then M₂ else M₁).eRk (wordSet n x)).toNat := by
  simp only [rankWord,rankBits,popcount_value,binaryValue,Nat.zero_add]
  have hr := wordGreedy_rank (if which then M₂ else M₁) (by cases which <;> assumption)
    (wordOracle which O) (fun l _ => hO which (fun i => l[i.val]?.getD false)) x.reverse
    (by simpa only [List.length_reverse] using hx)
  simpa only [List.reverse_reverse] using hr
open scoped Classical in
lemma rankWord_eq_rankOracle {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (which : Bool) (x : Word) (hx : x.length=n) :
    rankWord O which x=rankOracle O which (wordSet n x).toFinset := by
  classical
  rw [rankWord_correct M₁ M₂ O hO hE₁ hE₂ which x hx,
    rankOracle_correct M₁ M₂ O hO hE₁ hE₂ which,Set.coe_toFinset]

inductive DataType where
  | unit | bool | nat | word
  | prod : DataType → DataType → DataType
  | list : DataType → DataType

@[reducible] def Value : DataType → Type
  | .unit => Unit
  | .bool => Bool
  | .nat => ℕ
  | .word => Word
  | .prod a b => Value a × Value b
  | .list a => List (Value a)

def encode : {a : DataType} → Value a → Word
  | .unit,_ => []
  | .bool,b => [b]
  | .nat,m => m.bits
  | .word,w => w
  | .prod _ _,(x,y) => pair (encode x) (encode y)
  | .list _,xs => words (xs.map encode)

def width {a : DataType} (x : Value a) : ℕ := (encode x).length

inductive Expression : DataType → DataType → Type where
  | ident {a} : Expression a a
  | constant {a b} : Value b → Expression a b
  | compose {a b c} : Expression a b → Expression b c → Expression a c
  | both {a b c} : Expression a b → Expression a c → Expression a (.prod b c)
  | fst {a b} : Expression (.prod a b) a
  | snd {a b} : Expression (.prod a b) b
  | branch {a b} : Expression a b → Expression a b → Expression (.prod .bool a) b
  | fold {a b} : Expression (.prod a b) b → Expression (.prod (.list a) b) b
  | cons {a} : Expression (.prod a (.list a)) (.list a)
  | consBit : Expression (.prod .bool .word) .word
  | append : Expression (.prod .word .word) .word
  | reverse : Expression .word .word
  | toList : Expression .word (.list .bool)
  | toBits : Expression .nat .word
  | toNat : Expression .word .nat
  | add : Expression (.prod .nat .nat) .nat
  | sub : Expression (.prod .nat .nat) .nat
  | rank : Bool → Expression .word .nat
  | mul : Expression (.prod .nat .nat) .nat
  | less : Expression (.prod .nat .nat) .bool
  | divRem : Expression (.prod .nat .nat) (.prod .nat .nat)
  | query : Bool → Expression .word .bool

def compile : {a b : DataType} → Expression a b → Block 1
  | _,_,.ident => skip 1
  | _,_,.constant x => constCode (encode x)
  | _,_,.compose p q => seq (compile p) (compile q)
  | _,_,.both p q => fanout (compile p) (compile q)
  | _,_,.fst => first
  | _,_,.snd => second
  | _,_,.branch p q => selectCode (compile p) (compile q)
  | _,_,.fold p => foldCode (compile p)
  | _,_,.cons => consListCode
  | _,_,.consBit => consWordCode
  | _,_,.append => appendCode
  | _,_,.reverse => reverseCode
  | _,_,.toList => boolListCode
  | _,_,.toBits => skip 1
  | _,_,.toNat => normalCode
  | _,_,.add => addCode
  | _,_,.sub => subCode
  | _,_,.rank b => rankCode b
  | _,_,.mul => mulCode
  | _,_,.less => cmpCode
  | _,_,.divRem => divCode
  | _,_,.query b => queryCode b

def evalFold {a b : DataType} (step : Value (.prod a b) → Option (Value b × ℕ)) :
    List (Value a) → Value b → Option (Value b × ℕ)
  | [],z => some (z,0)
  | x::xs,z => do
    let (z',c) ← step (x,z)
    let (y,d) ← evalFold step xs z'
    pure (y,7+6*width x+6*width (a:=.list a) xs+c+d)

def evaluate {n : ℕ} (O : IndependenceOracle n) : {a b : DataType} → Expression a b →
    Value a → Option (Value b × ℕ)
  | _,_,.ident,x => some (x,0)
  | _,_,.constant y,x => some (y,width x+width y+1)
  | _,_,.compose p q,x => do
    let (y,c) ← evaluate O p x
    let (z,d) ← evaluate O q y
    pure (z,c+d)
  | _,_,.both p q,x => do
    let (y,c) ← evaluate O p x
    let (z,d) ← evaluate O q x
    pure ((y,z),43*width x+39*width y+18*width z+50+c+d)
  | _,_,.fst,(x,y) => some (x,7*width x+width y+4)
  | _,_,.snd,(x,y) => some (y,4*width x+2)
  | _,_,.branch p q,(b,x) => do
    let (y,c) ← (if b then evaluate O q x else evaluate O p x)
    pure (y,5+c)
  | _,_,.fold p,(xs,z) => do
    let (y,c) ← evalFold (evaluate O p) xs z
    pure (y,3*width xs+2+c)
  | _,_,.cons,(x,xs) => some (x::xs,1)
  | _,_,.consBit,(b,xs) => some (b::xs,6)
  | _,_,.append,(x,y) => some (x++y,7*x.length+3)
  | _,_,.reverse,x => some (x.reverse,6*x.length+3)
  | _,_,.toList,x => some (x,7*x.length+2)
  | _,_,.toBits,x => some (x.bits,0)
  | _,_,.toNat,x => some (binaryValue x,5*x.length+4)
  | _,_,.add,(x,y) => some (x+y,20*(x.bits.length+y.bits.length+1))
  | _,_,.sub,(x,y) => if y≤x then some (x-y,30*(x.bits.length+y.bits.length+1)) else none
  | _,_,.rank b,x => if x.length=n then some (rankWord O b x,100*(n+1)^2) else none
  | _,_,.mul,(x,y) => some (x*y,60*(x.bits.length+y.bits.length+1)^2)
  | _,_,.less,(x,y) => some (decide (x<y),5*(x.bits.length+y.bits.length+1))
  | _,_,.divRem,(x,y) => if x=0 then none else
      some ((y%x,y/x),300*(x.bits.length+y.bits.length+1)^2)
  | _,_,.query b,x => if x.length=n then
      some (O b (fun i => x[i.val]?.getD false),3*n+3) else none

lemma bounded_fanout {n : ℕ} {O : IndependenceOracle n} {p q : Block 1} {x y z : Word} {B C : ℕ}
    (h : Bounded p O x y B) (g : Bounded q O x z C) :
    Bounded (fanout p q) O x (pair y z) (43*x.length+39*y.length+18*z.length+50+B+C) := by
  obtain ⟨t,a,w,ht,ha,hw,hp⟩ := h
  obtain ⟨u,b,v,hu,hb,hv,hq⟩ := g
  refine ⟨_,_,_,?_,?_,?_,computes_fanout hp hq⟩ <;> omega
lemma bounded_select {n : ℕ} {O : IndependenceOracle n} (p q : Block 1) (b : Bool) {x y : Word} {B : ℕ}
    (h : Bounded (if b then q else p) O x y B) :
    Bounded (selectCode p q) O (pair [b] x) y (5+B) := by
  obtain ⟨t,a,w,ht,ha,hw,hp⟩ := h
  refine ⟨_,_,_,?_,?_,?_,computes_select p q b hp⟩ <;> omega

lemma computes_bounded {n : ℕ} {O : IndependenceOracle n} {p : Block 1} {x y : Word} {c : ℕ}
    (h : Computes p O x y c 0 c) : Bounded p O x y c :=
  ⟨c,0,c,le_rfl,Nat.zero_le _,le_rfl,h⟩

lemma evalFold_loop {n : ℕ} {O : IndependenceOracle n} {a b : DataType}
    (p : Block 1) (f : Value (.prod a b) → Option (Value b × ℕ))
    (hf : ∀ x y c, f x=some (y,c) → Bounded p O (encode x) (encode y) c)
    (xs : List (Value a)) (z y : Value b) (c : ℕ) (h : evalFold f xs z=some (y,c)) :
    ∃ t q w, t≤1+c ∧ q≤c ∧ w≤1+c ∧ ∀ s bits,
      Runs (repeatBlock (listBody p) 1) O bits (regs (encode z) (encode (a:=.list a) xs) [] s)
        (regs (encode y) [] [] s) t q w := by
  induction xs generalizing z y c with
  | nil =>
    simp only [evalFold,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    refine ⟨1,0,1,by omega,by omega,by omega,?_⟩
    intro s bits
    dsimp only [Runs, repeatBlock]
    intro q w
    simpa only [repeatBlock,state,loopConfig,encode,List.map_nil,words,Nat.add_zero,update_regs_one] using
      repeatProgram_empty (listBody p).code 1 O (regs (encode z) [] [] s) q w bits
  | cons x xs ih =>
    cases h₁ : f (x,z) with
    | none => simp [evalFold,h₁] at h
    | some r =>
      rcases r with ⟨z',c₁⟩
      cases h₂ : evalFold f xs z' with
      | none => simp [evalFold,h₁,h₂] at h
      | some r =>
        rcases r with ⟨y',c₂⟩
        simp [evalFold,h₁,h₂] at h
        rcases h with ⟨rfl,rfl⟩
        obtain ⟨t₁,q₁,w₁,ht₁,hq₁,hw₁,hp⟩ := hf _ _ _ h₁
        obtain ⟨t₂,q₂,w₂,ht₂,hq₂,hw₂,hr⟩ := ih z' y' c₂ h₂
        refine ⟨7+6*width x+6*width (a:=.list a) xs+t₁+t₂,q₁+q₂,
          7+6*width x+6*width (a:=.list a) xs+w₁+w₂,by omega,by omega,by omega,?_⟩
        intro s bits
        have hb := list_body hp (encode (a:=.list a) xs) s (fun i => bits (1+i))
        have hh := runs_repeat_cons (R:=regs (encode z) [] [] s) (b:=true)
          (by simpa only [update_regs_one] using hb)
          (hr s (fun i => bits (1+(6*(encode x).length+6*(encode (a:=.list a) xs).length+6+t₁)+i)))
        simp only [update_regs_one] at hh
        convert hh using 1 <;> first | rfl | (dsimp only [width]; omega)

lemma evalFold_bounded {n : ℕ} {O : IndependenceOracle n} {a b : DataType}
    (p : Block 1) (f : Value (.prod a b) → Option (Value b × ℕ))
    (hf : ∀ x y c, f x=some (y,c) → Bounded p O (encode x) (encode y) c)
    (xs : List (Value a)) (z y : Value b) (c : ℕ) (h : evalFold f xs z=some (y,c)) :
    Bounded (foldCode p) O (encode (a:=.prod (.list a) b) (xs,z)) (encode y) (3*width (a:=.list a) xs+2+c) := by
  obtain ⟨t,q,w,ht,hq,hw,hl⟩ := evalFold_loop p f hf xs z y c h
  refine ⟨3*width (a:=.list a) xs+1+t,q,3*width (a:=.list a) xs+1+w,by omega,by omega,by omega,?_⟩
  intro s bits
  have hs := split_pair O (encode (a:=.list a) xs) (encode z) [] s bits
  simp only [List.append_nil] at hs
  simpa only [Nat.zero_add, foldCode, encode, width] using runs_seq O bits hs (hl s (fun i => bits (3*width (a:=.list a) xs+1+i)))

theorem compile_correct {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (e : Expression a b) : ∀ x y c, evaluate O e x=some (y,c) →
      Bounded (compile e) O (encode x) (encode y) c := by
  induction e with
  | ident =>
    intro x y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_skip O _)
  | constant v =>
    intro x y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_const O _ _)
  | compose p q ihp ihq =>
    intro x y c h
    cases hp : evaluate O p x with
    | none => simp [evaluate,hp] at h
    | some r =>
      rcases r with ⟨z,d⟩
      cases hq : evaluate O q z with
      | none => simp [evaluate,hp,hq] at h
      | some r =>
        rcases r with ⟨v,f⟩
        simp [evaluate,hp,hq] at h
        rcases h with ⟨rfl,rfl⟩
        exact bounded_seq (ihp _ _ _ hp) (ihq _ _ _ hq)
  | both p q ihp ihq =>
    intro x y c h
    cases hp : evaluate O p x with
    | none => simp [evaluate,hp] at h
    | some r =>
      rcases r with ⟨z,d⟩
      cases hq : evaluate O q x with
      | none => simp [evaluate,hp,hq] at h
      | some r =>
        rcases r with ⟨v,f⟩
        simp [evaluate,hp,hq] at h
        rcases h with ⟨rfl,rfl⟩
        exact bounded_fanout (ihp _ _ _ hp) (ihq _ _ _ hq)
  | fst =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_first O _ _)
  | snd =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_second O _ _)
  | branch p q ihp ihq =>
    intro ⟨b,x⟩ y c h
    have he : (if b then evaluate O q x else evaluate O p x)=evaluate O (if b then q else p) x := by cases b <;> rfl
    cases hp : evaluate O (if b then q else p) x with
    | none => simp [evaluate,he,hp] at h
    | some r =>
      rcases r with ⟨z,d⟩
      simp [evaluate,he,hp] at h
      rcases h with ⟨rfl,rfl⟩
      apply bounded_select
      cases b with
      | false => exact ihp _ _ _ hp
      | true => exact ihq _ _ _ hp
  | fold p ih =>
    intro ⟨xs,z⟩ y c h
    cases hp : evalFold (evaluate O p) xs z with
    | none => simp [evaluate,hp] at h
    | some r =>
      rcases r with ⟨v,d⟩
      simp [evaluate,hp] at h
      rcases h with ⟨rfl,rfl⟩
      exact evalFold_bounded (compile p) (evaluate O p) ih xs z v d hp
  | cons =>
    intro ⟨x,xs⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_consList O _ _)
  | consBit =>
    intro ⟨b,x⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_consWord O _ _)
  | append =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_append O _ _)
  | reverse =>
    intro x y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_reverse O _)
  | toList =>
    intro x y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_boolList O _)
  | toBits =>
    intro x y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    exact computes_bounded (computes_skip O _)
  | toNat =>
    intro x y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    have hh := computes_bounded (computes_normalCode O x)
    rw [normalWord_eq_bits] at hh
    exact bounded_mono hh (normalCost_le x)
  | add =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa only [compile, encode, binaryValue_bits] using bounded_add O x.bits z.bits
  | sub =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate] at h
    by_cases hx : z≤x
    · simp only [if_pos hx,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      simpa only [compile,encode,binaryValue_bits] using bounded_sub O x.bits z.bits
        (by simpa only [binaryValue_bits] using hx)
    · simp [hx] at h
  | rank b =>
    intro x y c h
    simp only [evaluate] at h
    by_cases hx : x.length=n
    · simp only [if_pos hx,Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact bounded_rank O b x hx
    · simp [hx] at h
  | mul =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa only [compile, encode, binaryValue_bits] using bounded_mul O x.bits z.bits
  | less =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩
    simpa only [compile, encode, binaryValue_bits] using bounded_cmp O x.bits z.bits
  | divRem =>
    intro ⟨x,z⟩ y c h
    simp only [evaluate] at h
    by_cases hx : x=0
    · simp [hx] at h
    · simp only [if_neg hx] at h
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      have hh := bounded_div O x.bits z.bits
      rw [normalizedResult_pos _ _ (by simpa only [binaryValue_bits] using Nat.pos_of_ne_zero hx)] at hh
      simpa only [compile, encode, binaryValue_bits] using hh
  | query b =>
    intro x y c h
    simp only [evaluate] at h
    by_cases hx : x.length=n
    · simp only [if_pos hx] at h
      simp only [Option.some.injEq,Prod.mk.injEq] at h
      rcases h with ⟨rfl,rfl⟩
      exact ⟨n+3,1,3*n+3,by omega,by omega,le_rfl,computes_query O b x hx⟩
    · simp [hx] at h

def foldValue {A B : Type*} (step : A × B → Option B) : List A → B → Option B
  | [],z => some z
  | x::xs,z => (step (x,z)).bind (foldValue step xs)

def run {n : ℕ} (O : IndependenceOracle n) : {a b : DataType} → Expression a b → Value a → Option (Value b)
  | _,_,.ident,x => some x
  | _,_,.constant y,_ => some y
  | _,_,.compose p q,x => (run O p x).bind (run O q)
  | _,_,.both p q,x => do let y ← run O p x; let z ← run O q x; pure (y,z)
  | _,_,.fst,(x,_) => some x
  | _,_,.snd,(_,y) => some y
  | _,_,.branch p q,(b,x) => if b then run O q x else run O p x
  | _,_,.fold p,(xs,z) => foldValue (run O p) xs z
  | _,_,.cons,(x,xs) => some (x::xs)
  | _,_,.consBit,(b,xs) => some (b::xs)
  | _,_,.append,(x,y) => some (x++y)
  | _,_,.reverse,x => some x.reverse
  | _,_,.toList,x => some x
  | _,_,.toBits,x => some x.bits
  | _,_,.toNat,x => some (binaryValue x)
  | _,_,.add,(x,y) => some (x+y)
  | _,_,.sub,(x,y) => if y≤x then some (x-y) else none
  | _,_,.mul,(x,y) => some (x*y)
  | _,_,.less,(x,y) => some (decide (x<y))
  | _,_,.divRem,(x,y) => if x=0 then none else some (y%x,y/x)
  | _,_,.query b,x => if x.length=n then some (O b (fun i => x[i.val]?.getD false)) else none
  | _,_,.rank b,x => if x.length=n then some (rankWord O b x) else none

lemma evalFold_forget {a b : DataType} (f : Value (.prod a b) → Option (Value b × ℕ))
    (g : Value (.prod a b) → Option (Value b)) (hfg : ∀ x,(f x).map Prod.fst=g x)
    (xs : List (Value a)) (z : Value b) : (evalFold f xs z).map Prod.fst=foldValue g xs z := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [evalFold,foldValue,←hfg]
    cases hf : f (x,z) with
    | none => rfl
    | some r =>
      rcases r with ⟨z',c⟩
      simp only [Option.map_some,Option.bind_some]
      rw [←ih]
      cases hh : evalFold f xs z' <;> simp [hh]
lemma evaluate_forget {n : ℕ} (O : IndependenceOracle n) {a b : DataType} (e : Expression a b)
    (x : Value a) : (evaluate O e x).map Prod.fst=run O e x := by
  induction e with
  | compose p q ihp ihq =>
    simp only [evaluate,run,←ihp]
    cases hp : evaluate O p x with
    | none => rfl
    | some r =>
      rcases r with ⟨y,c⟩
      simp only [Option.map_some,Option.bind_some]
      rw [←ihq]
      cases hh : evaluate O q y <;> simp [hh]
  | both p q ihp ihq =>
    simp only [evaluate,run,←ihp,←ihq]
    cases evaluate O p x <;> cases evaluate O q x <;> rfl
  | branch p q ihp ihq =>
    rcases x with ⟨b,x⟩
    cases b <;> simp only [evaluate,run,Bool.false_eq_true,ite_false,ite_true,←ihp,←ihq] <;>
      first | (cases evaluate O p x <;> rfl) | (cases evaluate O q x <;> rfl)
  | fold p ih =>
    rcases x with ⟨xs,z⟩
    simp only [evaluate,run,←evalFold_forget (evaluate O p) (run O p) ih xs z]
    cases evalFold (evaluate O p) xs z <;> rfl
  | divRem => rcases x with ⟨x,y⟩; simp only [evaluate,run]; split_ifs <;> rfl
  | sub => rcases x with ⟨x,y⟩; simp only [evaluate,run]; split_ifs <;> rfl
  | query b => simp only [evaluate,run]; split_ifs <;> rfl
  | rank b => simp only [evaluate,run]; split_ifs <;> rfl
  | _ => rfl

lemma compile_run {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (e : Expression a b) (x : Value a) (y : Value b) (h : run O e x=some y) :
    ∃ B, Bounded (compile e) O (encode x) (encode y) B := by
  rw [←evaluate_forget] at h
  cases he : evaluate O e x with
  | none => simp [he] at h
  | some r =>
    rcases r with ⟨y',c⟩
    simp only [he,Option.map_some,Option.some.injEq] at h
    subst y'
    exact ⟨c,compile_correct O e x y c he⟩

namespace Expression
infixr:80 " >>> " => compose

def onLeft {a b c} (p : Expression a b) : Expression (.prod a c) (.prod b c) :=
  both (fst >>> p) snd
def onRight {a b c} (p : Expression a b) : Expression (.prod c a) (.prod c b) :=
  both fst (snd >>> p)
def swap {a b} : Expression (.prod a b) (.prod b a) := both snd fst
def letIn {a b c} (p : Expression a b) (q : Expression (.prod a b) c) : Expression a c :=
  both ident p >>> q
def applyIf {a b} (test : Expression a .bool) (no yes : Expression a b) : Expression a b :=
  both test ident >>> branch no yes

def boolNot : Expression .bool .bool := both ident ident >>> branch (constant true) (constant false)
def boolAnd : Expression (.prod .bool .bool) .bool := branch (constant false) ident
def natEqZero : Expression .nat .bool := both ident (constant 1) >>> less
def natSub : Expression (.prod .nat .nat) .nat := applyIf less sub (constant 0)
def natDivRem : Expression (.prod .nat .nat) (.prod .nat .nat) :=
  applyIf (fst >>> natEqZero) divRem (both snd (constant 0))
def natDiv : Expression (.prod .nat .nat) .nat := natDivRem >>> snd
def natMod : Expression (.prod .nat .nat) .nat := natDivRem >>> fst

def listReverse {a} : Expression (.list a) (.list a) := both ident (constant []) >>> fold cons

def mapStep {a b c} (p : Expression (.prod a c) b) : Expression (.prod a (.prod (.list b) c)) (.prod (.list b) c) :=
  both
    (both (both fst (snd >>> snd) >>> p) (snd >>> fst) >>> cons)
    (snd >>> snd)
def mapWith {a b c} (p : Expression (.prod a c) b) : Expression (.prod (.list a) c) (.list b) :=
  both fst (both (constant []) snd) >>> fold (mapStep p) >>> fst >>> listReverse

def listLength {a} : Expression (.list a) .nat :=
  both ident (constant 0) >>> fold (both snd (constant 1) >>> add)
def wordLength : Expression .word .nat := toList >>> listLength

def wordRepeatStep : Expression (.prod .bool .word) .word :=
  letIn (snd >>> both ident ident >>> append)
    (both fst snd >>> both (fst >>> fst) snd >>> branch ident (both (constant false) ident >>> consBit))

def unary : Expression .nat .word :=
  both (toBits >>> reverse >>> toList) (constant []) >>> fold wordRepeatStep

end Expression

lemma foldValue_eq_foldl {a b : DataType} (f : Value (.prod a b) → Option (Value b))
    (g : Value b → Value a → Value b) (hf : ∀ x z, f (x,z)=some (g z x))
    (xs : List (Value a)) (z : Value b) : foldValue f xs z=some (xs.foldl g z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih => simp [foldValue,hf,ih]

namespace Expression
variable {n : ℕ} (O : IndependenceOracle n)
@[simp] lemma run_boolNot (b : Bool) : run O boolNot b=some (!b) := by
  cases b <;> rfl
@[simp] lemma run_boolAnd (b c : Bool) : run O boolAnd (b,c)=some (b && c) := by
  cases b <;> rfl
@[simp] lemma run_natEqZero (m : ℕ) : run O natEqZero m=some (decide (m=0)) := by
  simp [natEqZero,run]
@[simp] lemma run_natSub (x y : ℕ) : run O natSub (x,y)=some (x-y) := by
  simp only [natSub,applyIf,run]
  by_cases h : x<y
  · simp [h,Nat.sub_eq_zero_of_le (Nat.le_of_lt h)]
  · simp [h,Nat.le_of_not_gt h]
@[simp] lemma run_natDivRem (x y : ℕ) : run O natDivRem (x,y)=some (y%x,y/x) := by
  simp only [natDivRem,applyIf,run,run_natEqZero]
  by_cases h : x=0 <;> simp [h]
@[simp] lemma run_natDiv (x y : ℕ) : run O natDiv (x,y)=some (y/x) := by
  change ((run O natDivRem (x,y)).bind fun p => some p.2)=some (y/x)
  rw [run_natDivRem]; rfl
@[simp] lemma run_natMod (x y : ℕ) : run O natMod (x,y)=some (y%x) := by
  change ((run O natDivRem (x,y)).bind fun p => some p.1)=some (y%x)
  rw [run_natDivRem]; rfl
lemma run_listReverse {a : DataType} (xs : List (Value a)) :
    run O listReverse xs=some xs.reverse := by
  simp only [listReverse,run]
  have h := foldValue_eq_foldl (fun p : Value (.prod a (.list a)) => some (p.1::p.2))
    (fun zs x => x::zs) (fun _ _ => rfl) xs []
  simpa using h
lemma run_mapStep {a b c : DataType} (p : Expression (.prod a c) b)
    (f : Value a → Value c → Value b) (hp : ∀ x z, run O p (x,z)=some (f x z))
    (x : Value a) (xs : List (Value b)) (z : Value c) :
    run O (mapStep p) (x,(xs,z))=some (f x z::xs,z) := by
  simp [mapStep,run,hp]
lemma run_mapWith {a b c : DataType} (p : Expression (.prod a c) b)
    (f : Value a → Value c → Value b) (hp : ∀ x z, run O p (x,z)=some (f x z))
    (xs : List (Value a)) (z : Value c) :
    run O (mapWith p) (xs,z)=some (xs.map (fun x => f x z)) := by
  have hf : ∀ (ys : List (Value a)) (acc : List (Value b)),
      foldValue (run O (mapStep p)) ys (acc,z)=some ((ys.map (fun x => f x z)).reverse++acc,z) := by
    intro ys
    induction ys with
    | nil => intro acc; rfl
    | cons x ys ih => intro acc; simp [foldValue,run_mapStep O p f hp,ih,List.append_assoc]
  simp [mapWith,run,hf,run_listReverse]
lemma run_listLength {a : DataType} (xs : List (Value a)) :
    run O listLength xs=some xs.length := by
  have hf : ∀ (ys : List (Value a)) (z : ℕ),
      foldValue (fun p : Value (.prod a .nat) => some (p.2+1)) ys z=some (z+ys.length) := by
    intro ys
    induction ys with
    | nil => intro z; simp [foldValue]
    | cons x ys ih => intro z; simpa [foldValue,ih] using congrArg some (by omega : z+1+ys.length=z+(ys.length+1))
  simp [listLength,run,hf]
lemma run_wordLength (xs : Word) : run O wordLength xs=some xs.length := by
  simp [wordLength,run,run_listLength]
lemma run_wordRepeatStep (b : Bool) (w : Word) :
    run O wordRepeatStep (b,w)=some (if b then false::(w++w) else w++w) := by
  cases b <;> rfl
lemma unary_value (xs : List Bool) (w : Word) :
    ∃ out, foldValue (run O wordRepeatStep) xs.reverse w=some out ∧
      out.length=2^xs.length*w.length+binaryValue xs := by
  induction xs generalizing w with
  | nil => exact ⟨w,rfl,by simp [binaryValue]⟩
  | cons b xs ih =>
    obtain ⟨u,hu,hl⟩ := ih w
    have happ : ∀ (ys zs : List Bool) v,
        foldValue (run O wordRepeatStep) (ys++zs) v=
          (foldValue (run O wordRepeatStep) ys v).bind (foldValue (run O wordRepeatStep) zs) := by
      intro ys
      induction ys with
      | nil => intros; rfl
      | cons y ys ih => intros; simp [foldValue,ih,Option.bind_assoc]
    refine ⟨(if b then false::(u++u) else u++u),?_,?_⟩
    · rw [List.reverse_cons,happ,hu]
      simp only [Option.bind_some,foldValue]
      rw [run_wordRepeatStep]; rfl
    · cases b <;> simp [List.length_append,hl,binaryValue,Nat.pow_succ] <;> ring
lemma run_unary (m : ℕ) : ∃ w,run O unary m=some w ∧ w.length=m := by
  obtain ⟨w,hw,hlen⟩ := unary_value O m.bits []
  refine ⟨w,?_,?_⟩
  · simpa [unary,run] using hw
  · simpa [binaryValue_bits] using hlen
end Expression

@[simp] lemma width_pair {a b : DataType} (x : Value a) (y : Value b) :
    width (a:=.prod a b) (x,y)=2*width x+1+width y := by simp [width,encode]
@[simp] lemma width_nil {a : DataType} : width (a:=.list a) []=0 := rfl
@[simp] lemma width_cons {a : DataType} (x : Value a) (xs : List (Value a)) :
    width (a:=.list a) (x::xs)=2*width x+2+width (a:=.list a) xs := by
  simp [width,encode,words]; omega
lemma list_length_le_width {a : DataType} (xs : List (Value a)) :
    xs.length≤width (a:=.list a) xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.length_cons,width_cons]; omega

def FoldSafe {A B : Type*} (ok : A×B → Prop) (f : A×B → Option B) : List A → B → Prop
  | [],_ => True
  | x::xs,z => ok (x,z) ∧ ∀ y,f (x,z)=some y → FoldSafe ok f xs y

def Safe {n : ℕ} (O : IndependenceOracle n) (S : ℕ) : {a b : DataType} →
    Expression a b → Value a → Prop
  | _,_,e,x => width x≤S ∧ (∀ y,run O e x=some y → width y≤S) ∧
    match e,x with
    | .compose p q,x => Safe O S p x ∧ ∀ y,run O p x=some y → Safe O S q y
    | .both p q,x => Safe O S p x ∧ Safe O S q x
    | .branch p q,(b,x) => if b then Safe O S q x else Safe O S p x
    | .fold p,(xs,z) => FoldSafe (Safe O S p) (run O p) xs z
    | _,_ => True

lemma safe_input {n S : ℕ} {O : IndependenceOracle n} {a b : DataType}
    {p : Expression a b} {x : Value a} (h : Safe O S p x) : width x≤S := by
  cases p <;> exact h.1
lemma safe_output {n S : ℕ} {O : IndependenceOracle n} {a b : DataType}
    {p : Expression a b} {x : Value a} (h : Safe O S p x) {y : Value b}
    (hr : run O p x=some y) : width y≤S := by
  cases p <;> exact h.2.1 y hr

def chargeBound : {a b : DataType} → Expression a b → ℕ → ℕ
  | _,_,.compose p q,T => 10000*(T+1)^2+chargeBound p T+chargeBound q T
  | _,_,.both p q,T => 10000*(T+1)^2+chargeBound p T+chargeBound q T
  | _,_,.branch p q,T => 10000*(T+1)^2+chargeBound p T+chargeBound q T
  | _,_,.fold p,T => 10000*(T+1)^2+(T+1)*(10000*(T+1)^2+chargeBound p T)
  | _,_,_,T => 10000*(T+1)^2

lemma evalFold_charge {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression (.prod a b) b) (S E : ℕ)
    (hp : ∀ x y c,Safe O S p x → evaluate O p x=some (y,c) → c≤E)
    (xs : List (Value a)) (z y : Value b) (c : ℕ)
    (hs : FoldSafe (Safe O S p) (run O p) xs z) (hw : width (a:=.list a) xs≤S)
    (he : evalFold (evaluate O p) xs z=some (y,c)) :
    c≤xs.length*(7+12*S+E) := by
  induction xs generalizing z y c with
  | nil => simp [evalFold] at he; rcases he with ⟨rfl,rfl⟩; simp
  | cons x xs ih =>
    rw [evalFold] at he
    cases hh : evaluate O p (x,z) with
    | none => simp [hh] at he
    | some u =>
      rcases u with ⟨z',d⟩
      have hrun : run O p (x,z)=some z' := by rw [←evaluate_forget,hh]; rfl
      have hd := hp (x,z) z' d hs.1 hh
      have hw' : width (a:=.list a) xs≤S := by rw [width_cons] at hw; omega
      have hx : width x≤S := by rw [width_cons] at hw; omega
      cases ht : evalFold (evaluate O p) xs z' with
      | none => simp [hh,ht] at he
      | some u =>
        rcases u with ⟨y',e⟩
        simp [hh,ht] at he
        rcases he with ⟨rfl,rfl⟩
        have hh := ih z' y' e (hs.2 z' hrun) hw' ht
        simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
        omega

lemma charge_primitive (T : ℕ) : 300*(2*T+1)^2+100*T+100≤10000*(T+1)^2 := by nlinarith

lemma evaluate_charge {n : ℕ} (O : IndependenceOracle n) {a b : DataType} (p : Expression a b)
    (S : ℕ) (x : Value a) (y : Value b) (c : ℕ) (hs : Safe O S p x)
    (he : evaluate O p x=some (y,c)) : c≤chargeBound p (S+n) := by
  induction p generalizing S c with
  | compose p q ihp ihq =>
    rcases hs with ⟨hx,hy,hp,hq⟩
    simp only [evaluate] at he
    cases hpv : evaluate O p x with
    | none => simp [hpv] at he
    | some u =>
      rcases u with ⟨z,d⟩
      have hr : run O p x=some z := by rw [←evaluate_forget,hpv]; rfl
      have hd := ihp S x z d hp hpv
      cases hqv : evaluate O q z with
      | none => simp [hpv,hqv] at he
      | some u =>
        rcases u with ⟨y',e⟩
        simp [hpv,hqv] at he
        rcases he with ⟨rfl,rfl⟩
        have hh := ihq S z y' e (hq z hr) hqv
        simp only [chargeBound]; omega
  | both p q ihp ihq =>
    rcases hs with ⟨hx,hy,hp,hq⟩
    simp only [evaluate] at he
    cases hpv : evaluate O p x with
    | none => simp [hpv] at he
    | some u =>
      rcases u with ⟨z,d⟩
      have hr : run O p x=some z := by rw [←evaluate_forget,hpv]; rfl
      have hz := safe_output hp hr
      have hd := ihp S x z d hp hpv
      cases hqv : evaluate O q x with
      | none => simp [hpv,hqv] at he
      | some u =>
        rcases u with ⟨z',e⟩
        have hr' : run O q x=some z' := by rw [←evaluate_forget,hqv]; rfl
        have hz' := safe_output hq hr'
        simp [hpv,hqv] at he
        rcases he with ⟨rfl,rfl⟩
        have hh := ihq S x z' e hq hqv
        have hb := charge_primitive (S+n)
        simp only [chargeBound]; nlinarith
  | branch p q ihp ihq =>
    rcases x with ⟨b,x⟩
    rcases hs with ⟨hx,hy,hh⟩
    cases b <;> simp only [Bool.false_eq_true,ite_false,ite_true] at hh <;>
      simp only [evaluate,Bool.false_eq_true,ite_false,ite_true] at he
    · cases hv : evaluate O p x with
      | none => simp [hv] at he
      | some u =>
        rcases u with ⟨y',d⟩
        simp [hv] at he
        rcases he with ⟨rfl,rfl⟩
        have hd := ihp S x y' d hh hv
        have hb := charge_primitive (S+n)
        simp only [chargeBound]; omega
    · cases hv : evaluate O q x with
      | none => simp [hv] at he
      | some u =>
        rcases u with ⟨y',d⟩
        simp [hv] at he
        rcases he with ⟨rfl,rfl⟩
        have hd := ihq S x y' d hh hv
        have hb := charge_primitive (S+n)
        simp only [chargeBound]; omega
  | fold p ih =>
    rcases x with ⟨xs,z⟩
    rcases hs with ⟨hx,hy,hh⟩
    have hw : width (a:=.list _) xs≤S := by rw [width_pair] at hx; omega
    have hlen := list_length_le_width xs
    simp only [evaluate] at he
    cases hv : evalFold (evaluate O p) xs z with
    | none => simp [hv] at he
    | some u =>
      rcases u with ⟨y',d⟩
      simp [hv] at he
      rcases he with ⟨rfl,rfl⟩
      have hd := evalFold_charge O p S (chargeBound p (S+n)) (fun x y c => ih S x y c) xs z y' d hh hw hv
      have hb := charge_primitive (S+n)
      have hmul : xs.length*(7+12*S+chargeBound p (S+n))≤(S+n+1)*(10000*(S+n+1)^2+chargeBound p (S+n)) :=
        Nat.mul_le_mul (by omega) (by omega)
      simp only [chargeBound]; omega
  | ident => simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at he; rcases he with ⟨rfl,rfl⟩; exact Nat.zero_le _
  | constant z =>
    have hx := safe_input hs
    have hz := safe_output hs (y:=z) rfl
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    have hb := charge_primitive (S+n)
    simp only [chargeBound]; omega
  | fst =>
    rcases x with ⟨u,v⟩
    have hx := safe_input hs
    rw [width_pair] at hx
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    have hb := charge_primitive (S+n)
    simp only [chargeBound]; omega
  | snd =>
    rcases x with ⟨u,v⟩
    have hx := safe_input hs
    rw [width_pair] at hx
    simp only [evaluate,Option.some.injEq,Prod.mk.injEq] at he
    rcases he with ⟨rfl,rfl⟩
    have hb := charge_primitive (S+n)
    simp only [chargeBound]; omega
  | cons | consBit | append | add | sub | mul | less | divRem =>
    rcases x with ⟨x,y⟩
    have hx := safe_input hs
    have hb := charge_primitive (S+n)
    try simp only [width_pair] at hx
    simp only [evaluate] at he
    try split_ifs at he
    all_goals
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      try contradiction
      rcases he with ⟨rfl,rfl⟩
      simp only [chargeBound,width,encode,pair_length] at hx ⊢
      nlinarith
  | reverse | toList | toBits | toNat | rank | query =>
    have hx := safe_input hs
    have hb := charge_primitive (S+n)
    simp only [evaluate] at he
    try split_ifs at he
    all_goals
      simp only [Option.some.injEq,Prod.mk.injEq] at he
      try contradiction
      rcases he with ⟨rfl,rfl⟩
      simp only [chargeBound,width,encode] at hx ⊢
      nlinarith

def chargeDegree : {a b : DataType} → Expression a b → ℕ
  | _,_,.compose p q => chargeDegree p+chargeDegree q+3
  | _,_,.both p q => chargeDegree p+chargeDegree q+3
  | _,_,.branch p q => chargeDegree p+chargeDegree q+3
  | _,_,.fold p => chargeDegree p+3
  | _,_,_ => 2

def chargeCoefficient : {a b : DataType} → Expression a b → ℕ
  | _,_,.compose p q => 10000+chargeCoefficient p+chargeCoefficient q
  | _,_,.both p q => 10000+chargeCoefficient p+chargeCoefficient q
  | _,_,.branch p q => 10000+chargeCoefficient p+chargeCoefficient q
  | _,_,.fold p => 20000+chargeCoefficient p
  | _,_,_ => 10000

lemma monomial_add_bound (T C D e f x y : ℕ) (hx : x≤C*(T+1)^e) (hy : y≤D*(T+1)^f) :
    10000*(T+1)^2+x+y≤(10000+C+D)*(T+1)^(e+f+3) := by
  have hbase : 1≤T+1 := by omega
  have hp : (T+1)^2≤(T+1)^(e+f+3) := Nat.pow_le_pow_right hbase (by omega)
  have he : (T+1)^e≤(T+1)^(e+f+3) := Nat.pow_le_pow_right hbase (by omega)
  have hf : (T+1)^f≤(T+1)^(e+f+3) := Nat.pow_le_pow_right hbase (by omega)
  have hx' := hx.trans (Nat.mul_le_mul_left C he)
  have hy' := hy.trans (Nat.mul_le_mul_left D hf)
  calc
    _ ≤ 10000*(T+1)^(e+f+3)+C*(T+1)^(e+f+3)+D*(T+1)^(e+f+3) := by omega
    _ = _ := by ring
lemma monomial_fold_bound (T C e x : ℕ) (hx : x≤C*(T+1)^e) :
    10000*(T+1)^2+(T+1)*(10000*(T+1)^2+x)≤(20000+C)*(T+1)^(e+3) := by
  have hbase : 1≤T+1 := by omega
  have hp : (T+1)^2≤(T+1)^(e+3) := Nat.pow_le_pow_right hbase (by omega)
  have hq : (T+1)^3≤(T+1)^(e+3) := Nat.pow_le_pow_right hbase (by omega)
  have he : (T+1)^(e+1)≤(T+1)^(e+3) := Nat.pow_le_pow_right hbase (by omega)
  calc
    _ ≤ 10000*(T+1)^2+(T+1)*(10000*(T+1)^2+C*(T+1)^e) := by gcongr
    _ = 10000*(T+1)^2+10000*(T+1)^3+C*(T+1)^(e+1) := by ring
    _ ≤ 10000*(T+1)^(e+3)+10000*(T+1)^(e+3)+C*(T+1)^(e+3) := by gcongr
    _ = _ := by ring

lemma chargeBound_polynomial {a b : DataType} (p : Expression a b) (T : ℕ) :
    chargeBound p T≤chargeCoefficient p*(T+1)^chargeDegree p := by
  induction p with
  | compose p q ihp ihq | both p q ihp ihq | branch p q ihp ihq =>
      exact monomial_add_bound T _ _ _ _ _ _ ihp ihq
  | fold p ih => exact monomial_fold_bound T _ _ _ ih
  | ident | constant | fst | snd | cons | consBit | append | reverse | toList | toBits | toNat |
    add | sub | mul | less | divRem | query | rank => exact Nat.le_refl _

lemma evaluate_polynomial {n : ℕ} (O : IndependenceOracle n) {a b : DataType} (p : Expression a b)
    (S : ℕ) (x : Value a) (y : Value b) (c : ℕ) (hs : Safe O S p x)
    (he : evaluate O p x=some (y,c)) :
    c≤chargeCoefficient p*(S+n+1)^chargeDegree p :=
  (evaluate_charge O p S x y c hs he).trans (chargeBound_polynomial p (S+n))

lemma foldSafe_mono {A B : Type*} (p q : A×B → Prop) (f : A×B → Option B)
    (hpq : ∀ x,p x → q x) (xs : List A) (z : B) (h : FoldSafe p f xs z) :
    FoldSafe q f xs z := by
  induction xs generalizing z with
  | nil => trivial
  | cons x xs ih => exact ⟨hpq _ h.1,fun y hy => ih y (h.2 y hy)⟩
lemma safe_mono {n S T : ℕ} {O : IndependenceOracle n} {a b : DataType}
    (p : Expression a b) (x : Value a) (h : Safe O S p x) (hST : S≤T) : Safe O T p x := by
  induction p with
  | compose p q ihp ihq =>
    exact ⟨h.1.trans hST,fun y hy => (h.2.1 y hy).trans hST,
      ihp _ h.2.2.1,fun y hy => ihq _ (h.2.2.2 y hy)⟩
  | both p q ihp ihq =>
    exact ⟨h.1.trans hST,fun y hy => (h.2.1 y hy).trans hST,ihp _ h.2.2.1,ihq _ h.2.2.2⟩
  | branch p q ihp ihq =>
    refine ⟨h.1.trans hST,fun y hy => (h.2.1 y hy).trans hST,?_⟩
    rcases x with ⟨v,x⟩
    cases v <;> simp only [Bool.false_eq_true,ite_false,ite_true] at *
    · exact ihp _ h.2.2
    · exact ihq _ h.2.2
  | fold p ih =>
    exact ⟨h.1.trans hST,fun y hy => (h.2.1 y hy).trans hST,
      foldSafe_mono _ _ _ (fun x hx => ih x hx) _ _ h.2.2⟩
  | _ => exact ⟨h.1.trans hST,fun y hy => (h.2.1 y hy).trans hST,trivial⟩

lemma safe_compose {n S : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression a b) (q : Expression b c) (x : Value a)
    (hp : Safe O S p x) (hq : ∀ y,run O p x=some y → Safe O S q y) :
    Safe O S (.compose p q) x := by
  refine ⟨safe_input hp,?_,hp,hq⟩
  intro z hz
  simp only [run] at hz
  cases he : run O p x with
  | none => simp [he] at hz
  | some y =>
    simp only [he,Option.bind_some] at hz
    exact safe_output (hq y he) hz
lemma safe_both {n S : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression a b) (q : Expression a c) (x : Value a)
    (hp : Safe O S p x) (hq : Safe O S q x) :
    Safe O (3*S+1) (.both p q) x := by
  have hS : S≤3*S+1 := by omega
  refine ⟨(safe_input hp).trans hS,?_,safe_mono p x hp hS,safe_mono q x hq hS⟩
  intro z hz
  simp only [run] at hz
  cases he : run O p x with
  | none => simp [he] at hz
  | some y =>
    simp only [he] at hz
    cases hf : run O q x with
    | none => simp [hf] at hz
    | some w =>
      simp only [hf,] at hz
      have hh : (y,w)=z := Option.some.inj hz
      cases hh
      have hy := safe_output hp he
      have hw := safe_output hq hf
      rw [width_pair]
      omega
lemma foldSafe_invariant {A B : Type*} (ok : A×B → Prop) (f : A×B → Option B)
    (P : B → Prop) (xs : List A) (z : B) (hz : P z)
    (hstep : ∀ x∈xs,∀ y,P y → ok (x,y) ∧ ∀ y',f (x,y)=some y' → P y') :
    FoldSafe ok f xs z := by
  induction xs generalizing z with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨hgood,hnext⟩ := hstep x (by simp) z hz
    exact ⟨hgood,fun y hy => ih y (hnext y hy) (fun v hv => hstep v (by simp [hv]))⟩
lemma foldValue_invariant {A B : Type*} (f : A×B → Option B) (P : B → Prop)
    (xs : List A) (z : B) (hz : P z)
    (hstep : ∀ x∈xs,∀ y,P y → ∀ y',f (x,y)=some y' → P y')
    (y : B) (hy : foldValue f xs z=some y) : P y := by
  induction xs generalizing z with
  | nil => cases hy; exact hz
  | cons x xs ih =>
    simp only [foldValue] at hy
    cases he : f (x,z) with
    | none => simp [he] at hy
    | some w =>
      simp only [he,Option.bind_some] at hy
      exact ih w (hstep x (by simp) z hz w he) (fun v hv => hstep v (by simp [hv])) hy
lemma safe_fold_invariant {n S : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression (.prod a b) b) (xs : List (Value a)) (z : Value b) (P : Value b → Prop)
    (hz : P z) (hw : width (a:=.prod (.list a) b) (xs,z)≤S)
    (hwidth : ∀ y,P y → width y≤S)
    (hstep : ∀ x∈xs,∀ y,P y → Safe O S p (x,y) ∧ ∀ y',run O p (x,y)=some y' → P y') :
    Safe O S (.fold p) (xs,z) := by
  refine ⟨hw,?_,foldSafe_invariant _ _ P xs z hz hstep⟩
  intro y hy
  exact hwidth y (foldValue_invariant _ P xs z hz (fun x hx v hv => (hstep x hx v hv).2) y hy)

inductive SizePolynomial where
  | constant : ℕ → SizePolynomial
  | input : SizePolynomial
  | add : SizePolynomial → SizePolynomial → SizePolynomial
  | mul : SizePolynomial → SizePolynomial → SizePolynomial
namespace SizePolynomial
def eval : SizePolynomial → ℕ → ℕ
  | .constant c,_ => c
  | .input,x => x
  | .add p q,x => p.eval x+q.eval x
  | .mul p q,x => p.eval x*q.eval x
def degree : SizePolynomial → ℕ
  | .constant _ => 0
  | .input => 1
  | .add p q | .mul p q => p.degree+q.degree
def coefficient : SizePolynomial → ℕ
  | .constant c => c
  | .input => 1
  | .add p q => p.coefficient+q.coefficient
  | .mul p q => p.coefficient*q.coefficient
lemma monotone (p : SizePolynomial) : Monotone p.eval := by
  intro x y h
  induction p with
  | constant c => rfl
  | input => exact h
  | add p q ihp ihq => exact Nat.add_le_add ihp ihq
  | mul p q ihp ihq => exact Nat.mul_le_mul ihp ihq
lemma bound (p : SizePolynomial) (x : ℕ) : p.eval x≤p.coefficient*(x+1)^p.degree := by
  induction p with
  | constant c => simp [eval,coefficient,degree]
  | input => simp [eval,coefficient,degree]
  | add p q ihp ihq =>
    have hp := Nat.pow_le_pow_right (by omega : 1≤x+1) (Nat.le_add_right p.degree q.degree)
    have hq := Nat.pow_le_pow_right (by omega : 1≤x+1) (Nat.le_add_left q.degree p.degree)
    dsimp only [eval,coefficient,degree]
    calc
      _ ≤ p.coefficient*(x+1)^(p.degree+q.degree)+q.coefficient*(x+1)^(p.degree+q.degree) :=
        Nat.add_le_add (ihp.trans (Nat.mul_le_mul_left _ hp)) (ihq.trans (Nat.mul_le_mul_left _ hq))
      _ = _ := by ring
  | mul p q ihp ihq =>
    dsimp only [eval,coefficient,degree]
    calc
      _ ≤ (p.coefficient*(x+1)^p.degree)*(q.coefficient*(x+1)^q.degree) := Nat.mul_le_mul ihp ihq
      _ = _ := by rw [pow_add]; ring
def subst : SizePolynomial → SizePolynomial → SizePolynomial
  | .constant c,_ => .constant c
  | .input,q => q
  | .add p r,q => .add (p.subst q) (r.subst q)
  | .mul p r,q => .mul (p.subst q) (r.subst q)
lemma eval_subst (p q : SizePolynomial) (x : ℕ) : (p.subst q).eval x=p.eval (q.eval x) := by
  induction p <;> simp_all [subst,eval]
end SizePolynomial

def Controlled {a b : DataType} (p : Expression a b) : Prop :=
  ∃ f : SizePolynomial,∀ {n : ℕ} (O : IndependenceOracle n) (x : Value a),Safe O (f.eval (width x)) p x
lemma controlled_input {a b : DataType} {p : Expression a b} (hp : Controlled p) :
    ∃ C d : ℕ,∀ {n : ℕ} (O : IndependenceOracle n) (S : ℕ) (x : Value a),
      width x≤S → Safe O (C*(S+1)^d) p x := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f.coefficient,f.degree,fun O S x hx => safe_mono p x (hf O x)
    ((f.monotone hx).trans (f.bound S))⟩
lemma controlled_compose {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (hp : Controlled p) (hq : Controlled q) : Controlled (.compose p q) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add f (g.subst f),fun O x => ?_⟩
  apply safe_compose O p q x
  · exact safe_mono p x (hf O x) (by simp only [SizePolynomial.eval]; omega)
  · intro y hy
    have h := safe_output (hf O x) hy
    apply safe_mono q y (hg O y)
    rw [SizePolynomial.eval,SizePolynomial.eval_subst]
    exact (g.monotone h).trans (Nat.le_add_left _ _)
lemma controlled_both {a b c : DataType} (p : Expression a b) (q : Expression a c)
    (hp : Controlled p) (hq : Controlled q) : Controlled (.both p q) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add (.mul (.constant 3) (.add f g)) (.constant 1),fun O x => ?_⟩
  apply safe_both O p q x
  · exact safe_mono p x (hf O x) (Nat.le_add_right _ _)
  · exact safe_mono q x (hg O x) (Nat.le_add_left _ _)
lemma controlled_branch {a b : DataType} (p q : Expression a b)
    (hp : Controlled p) (hq : Controlled q) : Controlled (.branch p q) := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add .input (.add f g),fun O x => ?_⟩
  rcases x with ⟨v,x⟩
  have hw : width x≤width (a:=.prod .bool a) (v,x) := by rw [width_pair]; omega
  have hp' : Safe O (width (a:=.prod .bool a) (v,x)+
      (f.eval (width (a:=.prod .bool a) (v,x))+g.eval (width (a:=.prod .bool a) (v,x)))) p x :=
    safe_mono p x (hf O x) ((f.monotone hw).trans (by omega))
  have hq' : Safe O (width (a:=.prod .bool a) (v,x)+
      (f.eval (width (a:=.prod .bool a) (v,x))+g.eval (width (a:=.prod .bool a) (v,x)))) q x :=
    safe_mono q x (hg O x) ((g.monotone hw).trans (by omega))
  refine ⟨by simp only [SizePolynomial.eval]; omega,?_,?_⟩
  · intro y hy
    cases v
    · exact safe_output hp' hy
    · exact safe_output hq' hy
  · cases v
    · exact hp'
    · exact hq'

@[simp] lemma width_nat (x : ℕ) : width (a:=.nat) x=x.bits.length := rfl
@[simp] lemma width_word (x : Word) : width (a:=.word) x=x.length := rfl
@[simp] lemma width_bool (x : Bool) : width (a:=.bool) x=1 := rfl
@[simp] lemma width_unit (x : Unit) : width (a:=.unit) x=0 := rfl
lemma bits_length_mono {a b : ℕ} (h : a≤b) : a.bits.length≤b.bits.length := by
  simpa only [Nat.size_eq_bits_len] using Nat.size_le_size h
lemma bits_length_le_value (a : ℕ) : a.bits.length≤a := by
  rw [Nat.size_eq_bits_len]
  exact Nat.size_le.mpr a.lt_two_pow_self
lemma bits_length_add (a b : ℕ) : (a+b).bits.length≤a.bits.length+b.bits.length+1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  have hpa : 1≤2^a.size := Nat.one_le_pow _ _ (by decide)
  have hpb : 1≤2^b.size := Nat.one_le_pow _ _ (by decide)
  rw [pow_succ,pow_add]
  nlinarith
lemma bits_length_mul (a b : ℕ) : (a*b).bits.length≤a.bits.length+b.bits.length := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  rw [pow_add]
  calc
    a*b≤(2^a.size)*b := Nat.mul_le_mul_right _ (Nat.lt_size_self a).le
    _ < (2^a.size)*(2^b.size) := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self b) (by positivity)
lemma bits_length_binaryValue (x : Word) : (binaryValue x).bits.length≤x.length := by
  rw [←normalWord_eq_bits]
  exact normal_length x
lemma width_list_bool (x : Word) : width (a:=.list .bool) x=4*x.length := by
  induction x with
  | nil => rfl
  | cons b xs ih =>
    rw [width_cons (a:=.bool),width_bool,ih,List.length_cons]
    omega
lemma width_list_append {a : DataType} (x y : List (Value a)) :
    width (a:=.list a) (x++y)=width (a:=.list a) x+width (a:=.list a) y := by
  induction x with
  | nil => simp
  | cons z x ih => simp only [List.cons_append,width_cons,ih]; omega
lemma width_list_reverse {a : DataType} (x : List (Value a)) :
    width (a:=.list a) x.reverse=width (a:=.list a) x := by
  induction x with
  | nil => rfl
  | cons z x ih => simp only [List.reverse_cons,width_list_append,width_cons,width_nil,ih]; omega
lemma width_list_member {a : DataType} (x : Value a) (xs : List (Value a)) (h : x∈xs) :
    width x≤width (a:=.list a) xs := by
  induction xs with
  | nil => cases h
  | cons z zs ih =>
    simp only [List.mem_cons] at h
    cases h with
    | inl h => subst x; rw [width_cons]; omega
    | inr h => have hi := ih h; rw [width_cons]; omega

def Atomic : {a b : DataType} → Expression a b → Prop
  | _,_,.compose _ _ | _,_,.both _ _ | _,_,.branch _ _ | _,_,.fold _ => False
  | _,_,_ => True

def constantWidth : {a b : DataType} → Expression a b → ℕ
  | _,_,.constant x => width x
  | _,_,_ => 0
lemma safe_atomic {n S : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression a b) (x : Value a) (ha : Atomic p) (hx : width x≤S)
    (hy : ∀ y,run O p x=some y → width y≤S) : Safe O S p x := by
  cases p <;> first | contradiction | exact ⟨hx,hy,trivial⟩
lemma atomic_width {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression a b) (x : Value a) (ha : Atomic p) (y : Value b) (hy : run O p x=some y) :
    width y≤8*(width x+constantWidth p+1) := by
  cases p with
  | compose | both | branch | fold => contradiction
  | ident => cases hy; simp only [constantWidth]; omega
  | constant z => cases hy; simp only [constantWidth]; omega
  | fst =>
    rcases x with ⟨u,v⟩
    cases hy
    simp only [width_pair,constantWidth]; omega
  | snd =>
    rcases x with ⟨u,v⟩
    cases hy
    simp only [width_pair,constantWidth]; omega
  | @cons a =>
    rcases x with ⟨u,v⟩
    cases hy
    rw [width_pair (a := a) (b := .list a)]
    simp only [width_cons,constantWidth]; omega
  | consBit =>
    rcases x with ⟨u,v⟩
    cases hy
    rw [width_pair (a := .bool) (b := .word)]
    simp only [width_word,List.length_cons,width_bool,constantWidth]; omega
  | append =>
    rcases x with ⟨u,v⟩
    cases hy
    rw [width_pair (a := .word) (b := .word)]
    simp only [width_word,List.length_append,constantWidth]; omega
  | reverse =>
    cases hy
    simp only [width_word,List.length_reverse,constantWidth]; omega
  | toList =>
    cases hy
    rw [width_list_bool]
    simp only [width_word,constantWidth]; omega
  | toBits =>
    cases hy
    simp only [width_word,width_nat,constantWidth]; omega
  | toNat =>
    cases hy
    have h := bits_length_binaryValue x
    simp only [width_word,width_nat,constantWidth]; omega
  | add =>
    rcases x with ⟨u,v⟩
    cases hy
    have h := bits_length_add u v
    rw [width_pair (a := .nat) (b := .nat)]
    simp only [width_nat,constantWidth]; omega
  | mul =>
    rcases x with ⟨u,v⟩
    cases hy
    have h := bits_length_mul u v
    rw [width_pair (a := .nat) (b := .nat)]
    simp only [width_nat,constantWidth]; omega
  | sub =>
    rcases x with ⟨u,v⟩
    simp only [run] at hy
    split_ifs at hy with hv
    · cases hy
      have h := bits_length_mono (Nat.sub_le u v)
      rw [width_pair (a := .nat) (b := .nat)]
      simp only [width_nat,constantWidth]; omega
  | less =>
    simp only [width_bool,constantWidth]; omega
  | divRem =>
    rcases x with ⟨u,v⟩
    simp only [run] at hy
    split_ifs at hy with hv
    · cases hy
      have h₁ := bits_length_mono (Nat.mod_le v u)
      have h₂ := bits_length_mono (Nat.div_le_self v u)
      simp only [width_pair (a := .nat) (b := .nat),width_nat,constantWidth]; omega
  | query b => simp only [width_bool,constantWidth]; omega
  | rank b =>
    simp only [run] at hy
    split_ifs at hy with hx
    · cases hy
      have h₁ := bits_length_binaryValue (rankBits b O x.reverse)
      have h₂ := rankBits_length O b x.reverse
      simp only [List.length_reverse] at h₂
      simp only [width_nat,width_word,constantWidth,rankWord]; omega
lemma controlled_atomic {a b : DataType} (p : Expression a b) (ha : Atomic p) : Controlled p := by
  refine ⟨.mul (.constant 8) (.add (.add .input (.constant (constantWidth p))) (.constant 1)),fun O x => ?_⟩
  apply safe_atomic O p x ha
  · dsimp [SizePolynomial.eval]; omega
  · exact fun y hy => atomic_width O p x ha y hy

lemma foldSafe_prefix {A B : Type*} (ok : A×B → Prop) (f : A×B → Option B)
    (xs : List A) (z : B)
    (h : ∀ pre x post,xs=pre++x::post → ∀ y,foldValue f pre z=some y → ok (x,y)) :
    FoldSafe ok f xs z := by
  induction xs generalizing z with
  | nil => trivial
  | cons x xs ih =>
    refine ⟨h [] x xs rfl z rfl,?_⟩
    intro y hy
    apply ih y
    intro pre a post he w hw
    apply h (x::pre) a post (by simpa using congrArg (List.cons x) he) w
    simp only [foldValue,hy,Option.bind_some]
    exact hw

lemma controlled_fold {a b : DataType} (p : Expression (.prod a b) b)
    (hp : Controlled p) (g : SizePolynomial)
    (hg : ∀ {n : ℕ} (O : IndependenceOracle n) (xs : List (Value a)) (z : Value b)
      (pre post : List (Value a)),xs=pre++post → ∀ y,foldValue (run O p) pre z=some y →
      width y≤g.eval (width (a:=.prod (.list a) b) (xs,z))) :
    Controlled (.fold p) := by
  obtain ⟨f,hf⟩ := hp
  let vP : SizePolynomial := .add (.add (.mul (.constant 2) .input) (.constant 1)) g
  let h : SizePolynomial := .add (.add .input g) (f.subst vP)
  refine ⟨h,fun O x => ?_⟩
  rcases x with ⟨xs,z⟩
  have hS : width (a:=.prod (.list a) b) (xs,z)≤h.eval (width (a:=.prod (.list a) b) (xs,z)) := by
    dsimp [h,SizePolynomial.eval]; omega
  have hgS : g.eval (width (a:=.prod (.list a) b) (xs,z))≤h.eval (width (a:=.prod (.list a) b) (xs,z)) := by
    dsimp [h,SizePolynomial.eval]; omega
  refine ⟨hS,?_,?_⟩
  · intro y hy
    exact (hg O xs z xs [] (by simp) y hy).trans hgS
  · apply foldSafe_prefix
    intro pre v post he y hy
    have hay : width y≤g.eval (width (a:=.prod (.list a) b) (xs,z)) := hg O xs z pre (v::post) he y hy
    have ha : width (a:=a) v≤width (a:=.prod (.list a) b) (xs,z) := by
      have hm : v∈xs := by rw [he]; simp
      have ha := width_list_member v xs hm
      rw [width_pair]; omega
    have hinput : width (a:=.prod a b) (v,y)≤vP.eval (width (a:=.prod (.list a) b) (xs,z)) := by
      rw [width_pair]
      dsimp [vP,SizePolynomial.eval]
      omega
    apply safe_mono p (v,y) (hf O (v,y))
    exact (f.monotone hinput).trans (by
      dsimp only [h,SizePolynomial.eval]
      rw [SizePolynomial.eval_subst]
      omega)

lemma mod_double_lt (a b : ℕ) (hb : 0<b) (hba : b≤a) : 2*(a%b)<a := by
  have hr := Nat.mod_lt a hb
  have hd := Nat.div_pos hba hb
  have hm := Nat.mul_le_mul_left b hd
  have he := Nat.mod_add_div a b
  omega
lemma mod_size_lt (a b : ℕ) (hb : 0<b) (hba : b≤a) : (a%b).size<a.size := by
  have ha : 0<a := lt_of_lt_of_le hb hba
  by_cases hz : a%b=0
  · simpa [hz] using Nat.size_pos.mpr ha
  · have h := Nat.size_le_size (Nat.le_of_lt (mod_double_lt a b hb hba))
    have hs : (2*(a%b)).size=(a%b).size+1 := by
      have he : 2*(a%b)=Nat.bit false (a%b) := by simp [Nat.bit_val]
      rw [he,Nat.size_bit (by simpa [Nat.bit_val] using hz)]
    rw [hs] at h
    omega

def gcdStep (p : ℕ × ℕ) : ℕ × ℕ := if p.2=0 then p else (p.2,p.1%p.2)
def gcdSteps : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0,p => p
  | k+1,p => gcdSteps k (gcdStep p)
lemma gcdSteps_zero (k a : ℕ) : gcdSteps k (a,0)=(a,0) := by
  induction k with
  | zero => rfl
  | succ k ih => simpa [gcdSteps,gcdStep] using ih
lemma gcdSteps_done (k a b : ℕ) (hba : b≤a) (hk : a.size+b.size≤k) :
    gcdSteps k (a,b)=(Nat.gcd a b,0) := by
  induction k generalizing a b with
  | zero =>
    have ha : a=0 := Nat.size_eq_zero.mp (by omega)
    have hb : b=0 := Nat.size_eq_zero.mp (by omega)
    simp [ha,hb,gcdSteps]
  | succ k ih =>
    by_cases hb : b=0
    · subst b; simp [gcdSteps_zero]
    · have hb' := Nat.pos_of_ne_zero hb
      have hl := mod_size_lt a b hb' hba
      have hs := Nat.size_le_size hba
      have hh := ih b (a%b) (Nat.le_of_lt (Nat.mod_lt a hb')) (by omega)
      simp only [gcdSteps,gcdStep,hb,ite_false]
      rw [hh,Nat.gcd_comm b (a%b),←Nat.gcd_rec,Nat.gcd_comm b a]

namespace Expression
abbrev NN := DataType.prod .nat .nat

def sortPair : Expression NN NN := applyIf less ident swap
def gcdStepCode : Expression NN NN :=
  applyIf (snd >>> natEqZero) (both snd (swap >>> natMod)) ident

def gcdCode : Expression NN .nat :=
  sortPair >>> both
    (both (fst >>> toBits) (snd >>> toBits) >>> append >>> toList)
    ident >>> fold (snd >>> gcdStepCode) >>> fst
lemma run_sortPair {n : ℕ} (O : IndependenceOracle n) (a b : ℕ) :
    run O sortPair (a,b)=some (if a<b then (b,a) else (a,b)) := by
  simp only [sortPair,applyIf,swap,run]
  by_cases h : a<b <;> simp [h]
lemma run_gcdStepCode {n : ℕ} (O : IndependenceOracle n) (a b : ℕ) :
    run O gcdStepCode (a,b)=some (gcdStep (a,b)) := by
  by_cases hb : b=0 <;>
    simp [gcdStepCode,applyIf,run,swap,natEqZero,natMod,natDivRem,gcdStep,hb]
lemma fold_gcdStepCode {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) (p : ℕ × ℕ) :
    foldValue (run O (snd (a:=.bool) >>> gcdStepCode)) xs p=some (gcdSteps xs.length p) := by
  induction xs generalizing p with
  | nil => rfl
  | cons b xs ih =>
    rcases p with ⟨a,c⟩
    change ((run O gcdStepCode (a,c)).bind fun p =>
      foldValue (run O (snd (a:=.bool) >>> gcdStepCode)) xs p)=_
    rw [run_gcdStepCode,Option.bind_some,ih]
    rfl
lemma run_gcdCode {n : ℕ} (O : IndependenceOracle n) (a b : ℕ) :
    run O gcdCode (a,b)=some (Nat.gcd a b) := by
  unfold gcdCode
  have hs := run_sortPair O a b
  simp only [run]
  rw [hs]
  simp only [Option.bind_some]
  by_cases hab : a<b
  · simp only [hab,ite_true]
    change ((foldValue (run O (snd (a:=.bool) >>> gcdStepCode)) (b.bits++a.bits) (b,a)).bind
      fun p => some p.1)=some (Nat.gcd a b)
    rw [fold_gcdStepCode]
    simp only [List.length_append,Nat.size_eq_bits_len]
    rw [gcdSteps_done _ _ _ (Nat.le_of_lt hab) (by rfl)]
    simp [Nat.gcd_comm]
  · simp only [hab,ite_false]
    change ((foldValue (run O (snd (a:=.bool) >>> gcdStepCode)) (a.bits++b.bits) (a,b)).bind
      fun p => some p.1)=some (Nat.gcd a b)
    rw [fold_gcdStepCode]
    simp only [List.length_append,Nat.size_eq_bits_len]
    rw [gcdSteps_done _ _ _ (Nat.le_of_not_gt hab) (by rfl)]
    rfl
end Expression

open Expression
lemma controlled_onLeft {a b c : DataType} (p : Expression a b) (hp : Controlled p) :
    Controlled (onLeft (c:=c) p) := by unfold onLeft; repeat first
                                                        | assumption
                                                        | exact controlled_atomic _ trivial
                                                        | apply controlled_compose
                                                        | apply controlled_both
                                                        | apply controlled_branch
lemma controlled_onRight {a b c : DataType} (p : Expression a b) (hp : Controlled p) :
    Controlled (onRight (c:=c) p) := by unfold onRight; repeat first
                                                          | assumption
                                                          | exact controlled_atomic _ trivial
                                                          | apply controlled_compose
                                                          | apply controlled_both
                                                          | apply controlled_branch
lemma controlled_swap {a b : DataType} : Controlled (Expression.swap (a:=a) (b:=b)) := by unfold Expression.swap; repeat first
                                                                                                                    | assumption
                                                                                                                    | exact controlled_atomic _ trivial
                                                                                                                    | apply controlled_compose
                                                                                                                    | apply controlled_both
                                                                                                                    | apply controlled_branch
lemma controlled_letIn {a b c : DataType} (p : Expression a b) (q : Expression (.prod a b) c)
    (hp : Controlled p) (hq : Controlled q) : Controlled (letIn p q) := by unfold letIn; repeat first
                                                                                           | assumption
                                                                                           | exact controlled_atomic _ trivial
                                                                                           | apply controlled_compose
                                                                                           | apply controlled_both
                                                                                           | apply controlled_branch
lemma controlled_applyIf {a b : DataType} (p : Expression a .bool) (q r : Expression a b)
    (hp : Controlled p) (hq : Controlled q) (hr : Controlled r) : Controlled (applyIf p q r) := by
  unfold applyIf; repeat first
                    | assumption
                    | exact controlled_atomic _ trivial
                    | apply controlled_compose
                    | apply controlled_both
                    | apply controlled_branch
lemma controlled_boolNot : Controlled boolNot := by unfold boolNot; repeat first
                                                                      | assumption
                                                                      | exact controlled_atomic _ trivial
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
lemma controlled_boolAnd : Controlled boolAnd := by unfold boolAnd; repeat first
                                                                      | assumption
                                                                      | exact controlled_atomic _ trivial
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
lemma controlled_natEqZero : Controlled natEqZero := by unfold natEqZero; repeat first
                                                                            | assumption
                                                                            | exact controlled_atomic _ trivial
                                                                            | apply controlled_compose
                                                                            | apply controlled_both
                                                                            | apply controlled_branch
lemma controlled_natSub : Controlled natSub := by unfold natSub; repeat first
                                                                   | assumption
                                                                   | exact controlled_atomic _ trivial
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
lemma controlled_natDivRem : Controlled natDivRem := by unfold natDivRem; repeat first
                                                                            | assumption
                                                                            | exact controlled_atomic _ trivial
                                                                            | apply controlled_compose
                                                                            | apply controlled_both
                                                                            | apply controlled_branch
lemma controlled_natDiv : Controlled natDiv := by unfold natDiv; repeat first
                                                                   | assumption
                                                                   | exact controlled_atomic _ trivial
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
lemma controlled_natMod : Controlled natMod := by unfold natMod; repeat first
                                                                   | assumption
                                                                   | exact controlled_atomic _ trivial
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
lemma controlled_listReverse {a : DataType} : Controlled (listReverse (a:=a)) := by
  unfold listReverse
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · apply controlled_fold _ (controlled_atomic (cons (a:=a)) trivial) (.mul (.constant 2) .input)
    intro n O xs z pre post he y hy
    have hh := foldValue_eq_foldl (run O (cons (a:=a))) (fun z x => x::z) (fun _ _ => rfl) pre z
    rw [hh] at hy
    cases hy
    rw [List.foldl_flip_cons_eq_append',width_list_append,width_list_reverse]
    have hp : width (a:=.list a) pre≤width (a:=.list a) xs := by rw [he,width_list_append]; omega
    rw [width_pair (a:=.list a) (b:=.list a)]
    dsimp [SizePolynomial.eval]
    omega
lemma foldl_succ {A : Type*} (l : List A) (z : ℕ) : l.foldl (fun z _ => z+1) z=z+l.length := by
  induction l generalizing z with
  | nil => simp
  | cons x xs ih => simp only [List.foldl_cons,ih,List.length_cons]; omega
lemma controlled_listLength {a : DataType} : Controlled (listLength (a:=a)) := by
  unfold listLength
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · apply controlled_fold _ (by repeat first
                                  | assumption
                                  | exact controlled_atomic _ trivial
                                  | apply controlled_compose
                                  | apply controlled_both
                                  | apply controlled_branch) (.mul (.constant 2) .input)
    intro n O xs z pre post he y hy
    have hh := foldValue_eq_foldl (run O (both (snd (a:=a)) (constant 1) >>> Expression.add)) (fun z (_ : Value a) => z+1) (fun _ _ => rfl) pre z
    rw [hh] at hy
    cases hy
    have hv := foldl_succ pre z
    rw [hv,width_nat]
    have hbits := bits_length_add z pre.length
    have hlen := bits_length_le_value pre.length
    have hx := list_length_le_width xs
    have hp : pre.length≤xs.length := by rw [he,List.length_append]; omega
    rw [width_pair (a:=.list a) (b:=.nat),width_nat]
    dsimp [SizePolynomial.eval]
    omega
lemma controlled_wordLength : Controlled wordLength := by
  exact controlled_compose _ _ (controlled_atomic _ trivial) controlled_listLength
lemma gcdSteps_max (k a b : ℕ) : (gcdSteps k (a,b)).1≤ max a b ∧ (gcdSteps k (a,b)).2≤ max a b := by
  induction k generalizing a b with
  | zero => exact ⟨Nat.le_max_left _ _,Nat.le_max_right _ _⟩
  | succ k ih =>
    by_cases hb : b=0
    · simpa [hb,gcdStep,gcdSteps] using ih a 0
    · have hi := ih b (a%b)
      have hle : max b (a%b)≤ max a b := max_le (Nat.le_max_right _ _) ((Nat.mod_le _ _).trans (Nat.le_max_left _ _))
      simpa [gcdSteps,gcdStep,hb] using And.intro (hi.1.trans hle) (hi.2.trans hle)
lemma controlled_gcdStep : Controlled gcdStepCode := by unfold gcdStepCode; repeat first
                                                                              | assumption
                                                                              | exact controlled_atomic _ trivial
                                                                              | apply controlled_compose
                                                                              | apply controlled_both
                                                                              | apply controlled_branch
lemma controlled_gcd : Controlled gcdCode := by
  unfold gcdCode
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · apply controlled_compose
    · repeat first
        | assumption
        | exact controlled_atomic _ trivial
        | apply controlled_compose
        | apply controlled_both
        | apply controlled_branch
    · apply controlled_compose
      · apply controlled_fold _ (by repeat first
                                      | assumption
                                      | exact controlled_atomic _ trivial
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch) (.mul (.constant 4) .input)
        intro n O xs z pre post he y hy
        rcases z with ⟨a,b⟩
        rw [fold_gcdStepCode] at hy
        cases hy
        have hh := gcdSteps_max pre.length a b
        have h₁ := bits_length_mono hh.1
        have h₂ := bits_length_mono hh.2
        have hm : (max a b).bits.length≤a.bits.length+b.bits.length := by
          rcases le_total a b with h|h
          · rw [max_eq_right h]; omega
          · rw [max_eq_left h]; omega
        rw [width_pair (a:=.nat) (b:=.nat),width_pair (a:=.list .bool) (b:=.prod .nat .nat),
          width_pair (a:=.nat) (b:=.nat)]
        simp only [width_nat,SizePolynomial.eval]
        omega
      · repeat first
          | assumption
          | exact controlled_atomic _ trivial
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch

open Expression

def PolySafe {a b : DataType} (p : Expression a b) (R : ℕ → Value a → Prop) : Prop :=
  ∃ f : SizePolynomial,∀ {n : ℕ} (O : IndependenceOracle n) (S : ℕ) (x : Value a),
    R S x → Safe O (f.eval S) p x
lemma polySafe_of_controlled {a b : DataType} (p : Expression a b) (hp : Controlled p)
    (R : ℕ → Value a → Prop) (g : SizePolynomial) (hg : ∀ S x,R S x → width x≤g.eval S) :
    PolySafe p R := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨f.subst g,fun O S x hx => ?_⟩
  apply safe_mono p x (hf O x)
  rw [SizePolynomial.eval_subst]
  exact f.monotone (hg S x hx)
lemma polySafe_mono {a b : DataType} (p : Expression a b) {R Q : ℕ → Value a → Prop}
    (hp : PolySafe p Q) (h : ∀ S x,R S x → Q S x) : PolySafe p R := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f,fun O S x hx => hf O S x (h S x hx)⟩
lemma polySafe_compose {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : ℕ → Value a → Prop) (Q : ℕ → Value b → Prop)
    (hp : PolySafe p R) (hq : PolySafe q Q)
    (h : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R S x → ∀ y,run O p x=some y → Q S y) :
    PolySafe (p >>> q) R := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add f g,fun O S x hx => ?_⟩
  apply safe_compose O p q x
  · exact safe_mono p x (hf O S x hx) (Nat.le_add_right _ _)
  · intro y hy
    exact safe_mono q y (hg O S y (h O S x hx y hy)) (Nat.le_add_left _ _)
lemma polySafe_both {a b c : DataType} (p : Expression a b) (q : Expression a c)
    (R : ℕ → Value a → Prop) (hp : PolySafe p R) (hq : PolySafe q R) :
    PolySafe (.both p q) R := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add (.mul (.constant 3) (.add f g)) (.constant 1),fun O S x hx => ?_⟩
  apply safe_both O p q x
  · exact safe_mono p x (hf O S x hx) (Nat.le_add_right _ _)
  · exact safe_mono q x (hg O S x hx) (Nat.le_add_left _ _)
lemma polySafe_fold {a b : DataType} (p : Expression (.prod a b) b)
    (R : ℕ → Value (.prod (.list a) b) → Prop) (Q : ℕ → Value (.prod a b) → Prop)
    (hp : PolySafe p Q) (g : SizePolynomial)
    (hinput : ∀ S x,R S x → width x≤g.eval S)
    (hacc : ∀ {n : ℕ} (O : IndependenceOracle n) S xs z,R S (xs,z) →
      ∀ pre post,xs=pre++post → ∀ y,foldValue (run O p) pre z=some y → width y≤g.eval S)
    (hstep : ∀ {n : ℕ} (O : IndependenceOracle n) S xs z,R S (xs,z) →
      ∀ pre x post,xs=pre++x::post → ∀ y,foldValue (run O p) pre z=some y → Q S (x,y)) :
    PolySafe (.fold p) R := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨.add f g,fun O S x hx => ?_⟩
  obtain ⟨xs,z⟩ := x
  refine ⟨(hinput S (xs,z) hx).trans (Nat.le_add_left _ _),?_,?_⟩
  · intro y hy
    exact (hacc O S xs z hx xs [] (by simp) y hy).trans (Nat.le_add_left _ _)
  · apply foldSafe_prefix
    intro pre x post he y hy
    exact safe_mono p (x,y) (hf O S (x,y) (hstep O S xs z hx pre x post he y hy))
      (Nat.le_add_right _ _)
lemma polySafe_controlled {a b : DataType} (p : Expression a b)
    (hp : PolySafe p (fun S x => width x≤S)) : Controlled p := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f,fun O x => hf O (width x) x le_rfl⟩

lemma run_mapStep_partial {n : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression (.prod a c) b) (x : Value a) (zs : List (Value b)) (ctx : Value c) :
    run O (mapStep p) (x,(zs,ctx))=(run O p (x,ctx)).map (fun v => (v::zs,ctx)) := by
  simp only [mapStep,run,bind_pure_comp,Option.bind_some]
  cases he : run O p (x,ctx) <;> simp [he]
lemma fold_mapStep_bound {n : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression (.prod a c) b) (xs : List (Value a)) (zs : List (Value b)) (ctx : Value c)
    (U : ℕ) (hu : ∀ x∈xs,∀ v,run O p (x,ctx)=some v → width v≤U)
    (y : Value (.prod (.list b) c)) (hy : foldValue (run O (mapStep p)) xs (zs,ctx)=some y) :
    width (a:=.list b) y.1≤width (a:=.list b) zs+xs.length*(2*U+2) ∧ y.2=ctx := by
  induction xs generalizing zs with
  | nil => cases hy; simp
  | cons x xs ih =>
    rw [foldValue,run_mapStep_partial] at hy
    cases he : run O p (x,ctx) with
    | none => simp [he] at hy
    | some v =>
      simp only [he,Option.map_some,Option.bind_some] at hy
      have hv := hu x (by simp) v he
      have hh := ih (v::zs) (fun x hx => hu x (by simp [hx])) hy
      rw [width_cons] at hh
      refine ⟨?_,hh.2⟩
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
lemma controlled_mapStep {a b c : DataType} (p : Expression (.prod a c) b) (hp : Controlled p) :
    Controlled (mapStep p) := by unfold mapStep; repeat first
                                                   | assumption
                                                   | exact controlled_atomic _ trivial
                                                   | apply controlled_compose
                                                   | apply controlled_both
                                                   | apply controlled_branch
lemma controlled_mapFold {a b c : DataType} (p : Expression (.prod a c) b) (hp : Controlled p) :
    Controlled (.fold (mapStep p)) := by
  obtain ⟨f,hf⟩ := hp
  let s : SizePolynomial := .add (.mul (.constant 3) .input) (.constant 1)
  let g : SizePolynomial := .mul (.add (.mul (.constant 4) .input) (.constant 3))
    (.add (.mul (.constant 2) (f.subst s)) (.constant 3))
  apply controlled_fold _ (controlled_mapStep p ⟨f,hf⟩) g
  intro n O xs z pre post he y hy
  rcases z with ⟨zs,ctx⟩
  let W := width (a:=.prod (.list a) (.prod (.list b) c)) (xs,(zs,ctx))
  have hx : width (a:=.list a) xs≤W := by dsimp [W]; rw [width_pair (a:=.list a) (b:=.prod (.list b) c)]; omega
  have hzs : width (a:=.list b) zs≤W := by dsimp [W]; rw [width_pair (a:=.list a) (b:=.prod (.list b) c),width_pair (a:=.list b) (b:=c)]; omega
  have hc : width ctx≤W := by dsimp [W]; rw [width_pair (a:=.list a) (b:=.prod (.list b) c),width_pair (a:=.list b) (b:=c)]; omega
  have hl : pre.length≤W := by
    have hh := list_length_le_width xs
    have he' := congrArg List.length he
    simp only [List.length_append] at he'
    omega
  let U := f.eval (3*W+1)
  have hh := fold_mapStep_bound O p pre zs ctx U (by
    intro x hxp v hv
    have hxx : x∈xs := by rw [he]; exact List.mem_append_left post hxp
    have hxb := (width_list_member x xs hxx).trans hx
    apply (safe_output (hf O (x,ctx)) hv).trans
    apply f.monotone
    rw [width_pair (a:=a) (b:=c)]
    omega) y hy
  have hm := Nat.mul_le_mul_right (2*U+2) hl
  have hy' : width (a:=.list b) y.1≤W+W*(2*U+2) := by omega
  change width y≤g.eval W
  have hw : width y=2*width (a:=.list b) y.1+1+width ctx := by
    obtain ⟨ys,vctx⟩ := y
    change width (a:=.prod (.list b) c) (ys,vctx)=2*width (a:=.list b) ys+1+width ctx
    rw [width_pair,show vctx=ctx from hh.2]
  rw [hw]
  simp only [g,SizePolynomial.eval,SizePolynomial.eval_subst]
  change _≤(4*W+3)*(2*U+3)
  nlinarith
lemma controlled_mapWith {a b c : DataType} (p : Expression (.prod a c) b) (hp : Controlled p) :
    Controlled (mapWith p) := by
  unfold mapWith
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · apply controlled_compose
    · exact controlled_mapFold p hp
    · apply controlled_compose
      · repeat first
          | assumption
          | exact controlled_atomic _ trivial
          | apply controlled_compose
          | apply controlled_both
          | apply controlled_branch
      · exact controlled_listReverse

def rationalPair (q : ℚ) : ℕ × ℕ := (q.num.natAbs,q.den)
def normalizePair (a b : ℕ) : ℕ × ℕ :=
  if b=0 then (0,1) else (a/Nat.gcd a b,b/Nat.gcd a b)
lemma rationalPair_div (a b : ℕ) : rationalPair ((a:ℚ)/(b:ℚ))=normalizePair a b := by
  have he : (a:ℚ)/(b:ℚ)=mkRat (a:ℤ) b := by
    simp only [Rat.mkRat_eq_divInt,Rat.divInt_eq_div,Int.cast_natCast]
  rw [he]
  by_cases hb : b=0 <;>
    simp [rationalPair,normalizePair,Rat.num_mkRat,Rat.den_mkRat,hb,Nat.gcd_comm,Int.natAbs_ediv_of_nonneg]
lemma rationalPair_value {q : ℚ} (hq : 0≤q) :
    ((rationalPair q).1:ℚ)/((rationalPair q).2:ℚ)=q := by
  dsimp [rationalPair]
  have hnum : 0≤q.num := Rat.num_nonneg.mpr hq
  have he : (q.num.natAbs:ℚ)=(q.num:ℚ) := by
    have hnat : (q.num.natAbs:ℤ)=q.num := Int.natAbs_of_nonneg hnum
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z:ℚ)) hnat
  rw [he]
  exact Rat.num_div_den q
lemma rationalPair_den (q : ℚ) : 0<(rationalPair q).2 := q.den_pos

namespace Expression
lemma run_applyIf {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression a .bool) (q r : Expression a b) (x : Value a) :
    run O (applyIf p q r) x=(run O p x).bind (fun t => if t then run O r x else run O q x) := by
  simp [applyIf,run,Option.bind_assoc]
lemma run_letIn {n : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression a b) (q : Expression (.prod a b) c) (x : Value a) :
    run O (letIn p q) x=(run O p x).bind (fun y => run O q (x,y)) := by
  simp [letIn,run,Option.bind_assoc]

def normalizeRat : Expression NN NN := applyIf (snd >>> natEqZero)
  (letIn gcdCode (both
    (both snd (fst >>> fst) >>> natDiv)
    (both snd (fst >>> snd) >>> natDiv)))
  (constant (0,1))

def ratCross : Expression (.prod NN NN) NN := both
  (both (fst >>> fst) (snd >>> snd) >>> mul)
  (both (snd >>> fst) (fst >>> snd) >>> mul)
def ratAdd : Expression (.prod NN NN) NN :=
  both (ratCross >>> add) (both (fst >>> snd) (snd >>> snd) >>> mul) >>> normalizeRat
def ratMul : Expression (.prod NN NN) NN :=
  both (both (fst >>> fst) (snd >>> fst) >>> mul)
       (both (fst >>> snd) (snd >>> snd) >>> mul) >>> normalizeRat
def ratDiv : Expression (.prod NN NN) NN := ratCross >>> normalizeRat
def ratLess : Expression (.prod NN NN) .bool := ratCross >>> less

def ratMinOne : Expression NN NN := applyIf (swap >>> less) ident (constant (1,1))

lemma run_normalizeRat {n : ℕ} (O : IndependenceOracle n) (a b : ℕ) :
    run O normalizeRat (a,b)=some (normalizePair a b) := by
  rw [normalizeRat,run_applyIf]
  change ((run O natEqZero b).bind fun t => if t then some (0,1) else _)=_
  rw [run_natEqZero]
  by_cases hb : b=0
  · simp [hb,normalizePair]
  · simp only [hb,decide_false,Option.bind_some,Bool.false_eq_true,ite_false]
    rw [run_letIn,run_gcdCode]
    change (do
      let x ← run O natDiv (Nat.gcd a b,a)
      let y ← run O natDiv (Nat.gcd a b,b)
      pure (x,y))=some (normalizePair a b)
    rw [run_natDiv O _ _,run_natDiv O _ _]
    simp [normalizePair,hb]
lemma run_normalizeRat_pair {n : ℕ} (O : IndependenceOracle n) (a b : ℕ) :
    run O normalizeRat (a,b)=some (rationalPair ((a:ℚ)/(b:ℚ))) := by
  rw [rationalPair_div]
  exact run_normalizeRat O a b
lemma run_ratCross {n : ℕ} (O : IndependenceOracle n) (a b c d : ℕ) :
    run O ratCross ((a,b),(c,d))=some (a*d,c*b) := rfl
lemma run_ratAdd_raw {n : ℕ} (O : IndependenceOracle n) (a b c d : ℕ) :
    run O ratAdd ((a,b),(c,d))=some (normalizePair (a*d+c*b) (b*d)) := by
  change run O normalizeRat (a*d+c*b,b*d)=_
  exact run_normalizeRat O _ _
lemma run_ratMul_raw {n : ℕ} (O : IndependenceOracle n) (a b c d : ℕ) :
    run O ratMul ((a,b),(c,d))=some (normalizePair (a*c) (b*d)) := by
  change run O normalizeRat (a*c,b*d)=_
  exact run_normalizeRat O _ _
lemma run_ratDiv_raw {n : ℕ} (O : IndependenceOracle n) (a b c d : ℕ) :
    run O ratDiv ((a,b),(c,d))=some (normalizePair (a*d) (c*b)) := by
  change run O normalizeRat (a*d,c*b)=_
  exact run_normalizeRat O _ _
lemma run_ratAdd {n : ℕ} (O : IndependenceOracle n) (q r : ℚ) (hq : 0≤q) (hr : 0≤r) :
    run O ratAdd (rationalPair q,rationalPair r)=some (rationalPair (q+r)) := by
  rw [run_ratAdd_raw,←rationalPair_div]
  congr 2
  conv_rhs => rw [←rationalPair_value hq,←rationalPair_value hr]
  push_cast
  have hb : (rationalPair q).2 ≠ 0 := (rationalPair_den q).ne'
  have hd : (rationalPair r).2 ≠ 0 := (rationalPair_den r).ne'
  field_simp
lemma run_ratMul {n : ℕ} (O : IndependenceOracle n) (q r : ℚ) (hq : 0≤q) (hr : 0≤r) :
    run O ratMul (rationalPair q,rationalPair r)=some (rationalPair (q*r)) := by
  rw [run_ratMul_raw,←rationalPair_div]
  congr 2
  conv_rhs => rw [←rationalPair_value hq,←rationalPair_value hr]
  push_cast
  ring
lemma run_ratDiv {n : ℕ} (O : IndependenceOracle n) (q r : ℚ) (hq : 0≤q) (hr : 0≤r) :
    run O ratDiv (rationalPair q,rationalPair r)=some (rationalPair (q/r)) := by
  rw [run_ratDiv_raw,←rationalPair_div]
  congr 2
  conv_rhs => rw [←rationalPair_value hq,←rationalPair_value hr]
  push_cast
  simp only [div_eq_mul_inv,mul_inv_rev,inv_inv]
  ring
lemma run_ratLess {n : ℕ} (O : IndependenceOracle n) (q r : ℚ) (hq : 0≤q) (hr : 0≤r) :
    run O ratLess (rationalPair q,rationalPair r)=some (decide (q<r)) := by
  change some (decide ((rationalPair q).1*(rationalPair r).2 <
    (rationalPair r).1*(rationalPair q).2))=some (decide (q<r))
  congr 2
  conv_rhs => rw [←rationalPair_value hq,←rationalPair_value hr]
  have hb : (0:ℚ)<(rationalPair q).2 := by exact_mod_cast rationalPair_den q
  have hd : (0:ℚ)<(rationalPair r).2 := by exact_mod_cast rationalPair_den r
  rw [div_lt_div_iff₀ hb hd]
  norm_cast
lemma run_ratMinOne {n : ℕ} (O : IndependenceOracle n) (q : ℚ) (hq : 0≤q) :
    run O ratMinOne (rationalPair q)=some (rationalPair (min 1 q)) := by
  have hv := rationalPair_value hq
  have hd : (0:ℚ)<(rationalPair q).2 := by exact_mod_cast rationalPair_den q
  have hcmp : (rationalPair q).2<(rationalPair q).1 ↔ (1:ℚ)<q := by
    conv_rhs => rw [←hv,lt_div_iff₀ hd,one_mul]
    norm_cast
  by_cases h : 1<q
  · have he := hcmp.mpr h
    simp only [ratMinOne,run_applyIf]
    change (if decide ((rationalPair q).2 < (rationalPair q).1) then some (1,1) else some (rationalPair q))=_
    rw [if_pos (by simpa using he),min_eq_left (le_of_lt h)]
    rfl
  · have he : ¬(rationalPair q).2<(rationalPair q).1 := mt hcmp.mp h
    simp only [ratMinOne,run_applyIf]
    change (if decide ((rationalPair q).2 < (rationalPair q).1) then some (1,1) else some (rationalPair q))=_
    rw [if_neg (by simpa using he),min_eq_right (le_of_not_gt h)]

def iterateWord {a : DataType} (p : Expression a a) : Expression (.prod .word a) a :=
  onLeft toList >>> fold (snd >>> p)
def iterateNat {a : DataType} (p : Expression a a) : Expression (.prod .nat a) a :=
  onLeft unary >>> iterateWord p

def fromList : Expression (.list .bool) .word :=
  both (listReverse) (constant []) >>> fold consBit

lemma foldValue_iterate {n : ℕ} (O : IndependenceOracle n) {a : DataType} (p : Expression a a)
    (f : Value a → Value a) (hp : ∀ x,run O p x=some (f x)) (xs : List Bool) (z : Value a) :
    foldValue (run O (snd (a:=.bool) >>> p)) xs z=some ((f^[xs.length]) z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih =>
    change ((run O p z).bind fun y => foldValue (run O (snd (a:=.bool) >>> p)) xs y)=_
    rw [hp,Option.bind_some,ih]
    rfl
lemma run_iterateWord {n : ℕ} (O : IndependenceOracle n) {a : DataType} (p : Expression a a)
    (f : Value a → Value a) (hp : ∀ x,run O p x=some (f x)) (w : Word) (z : Value a) :
    run O (iterateWord p) (w,z)=some ((f^[w.length]) z) := by
  change foldValue (run O (snd (a:=.bool) >>> p)) w z=_
  exact foldValue_iterate O p f hp w z
lemma run_iterateNat {n : ℕ} (O : IndependenceOracle n) {a : DataType} (p : Expression a a)
    (f : Value a → Value a) (hp : ∀ x,run O p x=some (f x)) (k : ℕ) (z : Value a) :
    run O (iterateNat p) (k,z)=some ((f^[k]) z) := by
  obtain ⟨w,hw,hlen⟩ := run_unary O k
  simp only [iterateNat,onLeft,run,Option.bind_some]
  rw [hw]
  change run O (iterateWord p) (w,z)=_
  rw [run_iterateWord O p f hp,hlen]
lemma run_fromList {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) :
    run O fromList xs=some xs := by
  simp only [fromList,run]
  rw [run_listReverse]
  change foldValue (run O consBit) xs.reverse []=some xs
  have hh := foldValue_eq_foldl (run O consBit) (fun z x => x::z) (fun _ _ => rfl) xs.reverse []
  simpa using hh

def rangeStepCode : Expression (.prod .nat (.list .nat)) (.prod .nat (.list .nat)) :=
  both (both fst (constant 1) >>> add) (both fst snd >>> cons)
def rangeCode : Expression .nat (.list .nat) :=
  both ident (constant (0,[])) >>> iterateNat rangeStepCode >>> snd >>> listReverse

def rangeStep (p : ℕ × List ℕ) : ℕ × List ℕ := (p.1+1,p.1::p.2)
lemma rangeStep_iterate (k : ℕ) : (rangeStep^[k]) (0,[])=(k,(List.range k).reverse) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply',ih]; simp [rangeStep,List.range_succ]
lemma run_rangeCode {n : ℕ} (O : IndependenceOracle n) (k : ℕ) :
    run O rangeCode k=some (List.range k) := by
  have hh := run_iterateNat O rangeStepCode rangeStep (fun _ => rfl) k (0,[])
  change ((run O (iterateNat rangeStepCode) (k,(0,[]))).bind fun p => run O listReverse p.2)=_
  rw [hh,rangeStep_iterate,Option.bind_some,run_listReverse,List.reverse_reverse]

abbrev SplitState (a : DataType) := DataType.prod .nat (.prod (.list a) (.list a))
def splitStep {a : DataType} : Expression (.prod a (SplitState a)) (SplitState a) :=
  applyIf (snd >>> fst >>> natEqZero)
    (both (both (snd >>> fst) (constant 1) >>> natSub)
      (both (both fst (snd >>> snd >>> fst) >>> cons) (snd >>> snd >>> snd)))
    (both (snd >>> fst)
      (both (snd >>> snd >>> fst) (both fst (snd >>> snd >>> snd) >>> cons)))
def splitAtCode {a : DataType} : Expression (.prod (.list a) .nat) (.prod (.list a) (.list a)) :=
  both fst (both snd (constant ([],[]))) >>> fold splitStep >>> snd >>>
    both (fst >>> listReverse) (snd >>> listReverse)
def takeCode {a : DataType} : Expression (.prod (.list a) .nat) (.list a) := splitAtCode >>> fst
def dropCode {a : DataType} : Expression (.prod (.list a) .nat) (.list a) := splitAtCode >>> snd

def splitStepValue {a : DataType} (p : Value a × (ℕ × (List (Value a) × List (Value a)))) :=
  if p.2.1=0 then (0,(p.2.2.1,p.1::p.2.2.2)) else (p.2.1-1,(p.1::p.2.2.1,p.2.2.2))
lemma run_splitStep {n : ℕ} (O : IndependenceOracle n) {a : DataType} (x : Value a)
    (k : ℕ) (u v : List (Value a)) : run O splitStep (x,(k,(u,v)))=some (splitStepValue (x,(k,(u,v)))) := by
  rw [splitStep,run_applyIf]
  change ((run O natEqZero k).bind fun t => if t then _ else _)=_
  rw [run_natEqZero]
  by_cases hk : k=0
  · subst k; rfl
  · simp only [hk,decide_false,Option.bind_some,Bool.false_eq_true,ite_false]
    change ((run O natSub (k,1)).bind fun j => some (j,(x::u,v)))=_
    rw [run_natSub]
    simp [splitStepValue,hk]
lemma fold_splitStep {n : ℕ} (O : IndependenceOracle n) {a : DataType} (xs : List (Value a))
    (k : ℕ) (u v : List (Value a)) :
    foldValue (run O splitStep) xs (k,(u,v))=
      some (k-xs.length,((xs.take k).reverse++u,(xs.drop k).reverse++v)) := by
  induction xs generalizing k u v with
  | nil => simp [foldValue]
  | cons x xs ih =>
    rw [foldValue,run_splitStep]
    cases k with
    | zero => simpa [splitStepValue,List.append_assoc] using ih 0 u (x::v)
    | succ k => simpa [splitStepValue,List.append_assoc] using ih k (x::u) v
lemma run_splitAtCode {n : ℕ} (O : IndependenceOracle n) {a : DataType} (xs : List (Value a)) (k : ℕ) :
    run O splitAtCode (xs,k)=some (xs.take k,xs.drop k) := by
  change ((foldValue (run O splitStep) xs (k,([],[]))).bind fun p => do
    let x ← run O listReverse p.2.1
    let y ← run O listReverse p.2.2
    pure (x,y))=_
  rw [fold_splitStep]
  simp only [List.append_nil,Option.bind_some]
  rw [run_listReverse,run_listReverse]
  simp
lemma run_takeCode {n : ℕ} (O : IndependenceOracle n) {a : DataType} (xs : List (Value a)) (k : ℕ) :
    run O takeCode (xs,k)=some (xs.take k) := by
  change ((run O splitAtCode (xs,k)).bind fun p => some p.1)=_
  rw [run_splitAtCode]; rfl
lemma run_dropCode {n : ℕ} (O : IndependenceOracle n) {a : DataType} (xs : List (Value a)) (k : ℕ) :
    run O dropCode (xs,k)=some (xs.drop k) := by
  change ((run O splitAtCode (xs,k)).bind fun p => some p.2)=_
  rw [run_splitAtCode]; rfl

lemma run_compose {n : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression a b) (q : Expression b c) (x : Value a) :
    run O (p >>> q) x=(run O p x).bind (run O q) := rfl
lemma run_both {n : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression a b) (q : Expression a c) (x : Value a) :
    run O (both p q) x=(run O p x).bind (fun y => (run O q x).map (fun z => (y,z))) := by
  simp only [run]
  congr 1
  funext y
  cases run O q x <;> rfl

def headD {a} : Expression (.prod (.list a) a) a := onLeft listReverse >>> fold fst
def getDCode {a} : Expression (.prod (.prod (.list a) .nat) a) a :=
  both (fst >>> dropCode) snd >>> headD

def boolOr : Expression (.prod .bool .bool) .bool := branch ident (constant true)
def natEqual : Expression NN .bool := both less (swap >>> less) >>> boolOr >>> boolNot

def listAll : Expression (.list .bool) .bool := both ident (constant true) >>> fold boolAnd

def filterStep {a b} (p : Expression (.prod a b) .bool) :
    Expression (.prod a (.prod (.list a) b)) (.prod (.list a) b) :=
  both (applyIf (both fst (snd >>> snd) >>> p) (snd >>> fst)
    (both fst (snd >>> fst) >>> cons)) (snd >>> snd)
def filterWith {a b} (p : Expression (.prod a b) .bool) :
    Expression (.prod (.list a) b) (.list a) :=
  both fst (both (constant []) snd) >>> fold (filterStep p) >>> fst >>> listReverse

def foldLast {A : Type*} : List A → A → A
  | [],d => d
  | x::xs,_ => foldLast xs x
lemma foldLast_append {A : Type*} (xs ys : List A) (d : A) :
    foldLast (xs++ys) d=foldLast ys (foldLast xs d) := by
  induction xs generalizing d with
  | nil => rfl
  | cons x xs ih => exact ih x
lemma foldLast_reverse {A : Type*} (xs : List A) (d : A) :
    foldLast xs.reverse d=xs.headD d := by
  cases xs with
  | nil => rfl
  | cons x xs => simp [List.reverse_cons,foldLast_append,foldLast]
lemma run_headD {n : ℕ} (O : IndependenceOracle n) {a} (xs : List (Value a)) (d : Value a) :
    run O headD (xs,d)=some (xs.headD d) := by
  have hf : ∀ (ys : List (Value a)) (z : Value a),
      foldValue (run O (fst (b:=a))) ys z=some (foldLast ys z) := by
    intro ys
    induction ys with
    | nil => intro z; rfl
    | cons y ys ih => intro z; exact ih y
  simp only [headD,onLeft,run,run_listReverse]
  change foldValue (run O (fst (b:=a))) xs.reverse d=_
  rw [hf,foldLast_reverse]
lemma run_getDCode {n : ℕ} (O : IndependenceOracle n) {a} (xs : List (Value a)) (k : ℕ) (d : Value a) :
    run O getDCode ((xs,k),d)=some (xs.getD k d) := by
  simp [getDCode,run]
  rw [run_dropCode O xs k]
  change run O headD (xs.drop k,d)=_
  rw [run_headD]
  congr 1
  induction k generalizing xs with
  | zero => cases xs <;> rfl
  | succ k ih => cases xs with
    | nil => rfl
    | cons x xs => exact ih xs
lemma run_boolOr {n : ℕ} (O : IndependenceOracle n) (x y : Bool) :
    run O boolOr (x,y)=some (x||y) := by cases x <;> rfl
lemma run_natEqual {n : ℕ} (O : IndependenceOracle n) (x y : ℕ) :
    run O natEqual (x,y)=some (decide (x=y)) := by
  simp [natEqual,run,swap]
  rw [run_boolOr]
  simp only [Option.bind_some]
  congr 1
  by_cases h : x=y
  · subst y; simp
  · have hn : x<y ∨ y<x := by omega
    rcases hn with hh|hh <;> simp [h,hh]
lemma run_listAll {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) :
    run O listAll xs=some (xs.all id) := by
  have hf : ∀ (ys : List Bool) (z : Bool),
      foldValue (run O boolAnd) ys z=some (z && ys.all id) := by
    intro ys
    induction ys with
    | nil => intro z; cases z <;> rfl
    | cons y ys ih =>
      intro z
      change ((run O boolAnd (y,z)).bind (foldValue (run O boolAnd) ys))=_
      rw [run_boolAnd,Option.bind_some,ih]
      cases z <;> cases y <;> simp
  change foldValue (run O boolAnd) xs true=_
  simpa using hf xs true
lemma run_filterStep {n : ℕ} (O : IndependenceOracle n) {a b} (p : Expression (.prod a b) .bool)
    (f : Value a → Value b → Bool) (hp : ∀ x z,run O p (x,z)=some (f x z))
    (x : Value a) (ys : List (Value a)) (z : Value b) :
    run O (filterStep p) (x,(ys,z))=some ((if f x z then x::ys else ys),z) := by
  simp only [filterStep,run_both,run_applyIf]
  change ((run O p (x,z)).bind fun t => if t then some (x::ys) else some ys).bind
    (fun v => (some z).map (fun w => (v,w)))=_
  rw [hp]
  cases f x z <;> rfl
lemma run_filterWith {n : ℕ} (O : IndependenceOracle n) {a b} (p : Expression (.prod a b) .bool)
    (f : Value a → Value b → Bool) (hp : ∀ x z,run O p (x,z)=some (f x z))
    (xs : List (Value a)) (z : Value b) :
    run O (filterWith p) (xs,z)=some (xs.filter (fun x => f x z)) := by
  have hf : ∀ (ys acc : List (Value a)),
      foldValue (run O (filterStep p)) ys (acc,z)=some ((ys.filter (fun x => f x z)).reverse++acc,z) := by
    intro ys
    induction ys with
    | nil => intro acc; rfl
    | cons y ys ih =>
      intro acc
      rw [foldValue,run_filterStep O p f hp,Option.bind_some]
      cases h : f y z <;> simp [h,ih,List.append_assoc]
  change ((foldValue (run O (filterStep p)) xs ([],z)).bind fun yz => run O listReverse yz.1)=_
  rw [hf]
  change run O listReverse ((xs.filter (fun x => f x z)).reverse++[])=_
  rw [List.append_nil,run_listReverse,List.reverse_reverse]

def powStepCode : Expression (.prod .nat .nat) (.prod .nat .nat) := both fst mul
def powCode : Expression NN .nat :=
  both snd (both fst (constant 1)) >>> iterateNat powStepCode >>> snd
lemma run_powCode {n : ℕ} (O : IndependenceOracle n) (a k : ℕ) :
    run O powCode (a,k)=some (a^k) := by
  let f : ℕ×ℕ → ℕ×ℕ := fun z => (z.1,z.1*z.2)
  have hi : ∀ j v,(f^[j]) (a,v)=(a,a^j*v) := by
    intro j
    induction j with
    | zero => intro v; simp [f]
    | succ j ih => intro v; rw [Function.iterate_succ_apply',ih]; simp [f,pow_succ]; ring
  have hh := run_iterateNat O powStepCode f (fun _ => rfl) k (a,1)
  simp [powCode,run,hh,hi]

def ratPowCode : Expression (.prod NN .nat) NN :=
  both (both (fst >>> fst) snd >>> powCode) (both (fst >>> snd) snd >>> powCode) >>> normalizeRat
lemma run_ratPowCode {n : ℕ} (O : IndependenceOracle n) (q : ℚ) (hq : 0≤q) (k : ℕ) :
    run O ratPowCode (rationalPair q,k)=some (rationalPair (q^k)) := by
  simp [ratPowCode,run]
  rw [run_powCode O _ _,run_powCode O _ _]
  change run O normalizeRat ((rationalPair q).1^k,(rationalPair q).2^k)=_
  rw [run_normalizeRat_pair]
  congr 2
  conv_rhs => rw [←rationalPair_value hq]
  push_cast
  rw [div_pow]
end Expression

open Expression
lemma width_take {a : DataType} (xs : List (Value a)) (k : ℕ) :
    width (a:=.list a) (xs.take k)≤width (a:=.list a) xs := by
  have hh := width_list_append (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at hh
  omega
lemma width_drop {a : DataType} (xs : List (Value a)) (k : ℕ) :
    width (a:=.list a) (xs.drop k)≤width (a:=.list a) xs := by
  have hh := width_list_append (xs.take k) (xs.drop k)
  rw [List.take_append_drop] at hh
  omega
lemma controlled_fromList : Controlled fromList := by
  unfold fromList
  apply controlled_compose
  · exact controlled_both _ _ controlled_listReverse (controlled_atomic _ trivial)
  · apply controlled_fold consBit (controlled_atomic _ trivial) (.mul (.constant 2) .input)
    intro n O xs z pre post he y hy
    have hh := foldValue_eq_foldl (run O consBit) (fun z x => x::z) (fun _ _ => rfl) pre z
    rw [hh] at hy
    cases hy
    rw [List.foldl_flip_cons_eq_append',width_word,List.length_append,List.length_reverse]
    have hp : pre.length≤xs.length := by rw [he,List.length_append]; omega
    rw [width_pair (a:=.list .bool) (b:=.word),width_list_bool,width_word]
    dsimp [SizePolynomial.eval]
    omega
lemma controlled_splitStep {a : DataType} : Controlled (splitStep (a:=a)) := by unfold splitStep; repeat first
                                                                                                    | assumption
                                                                                                    | exact controlled_atomic _ trivial
                                                                                                    | apply controlled_compose
                                                                                                    | apply controlled_both
                                                                                                    | apply controlled_branch
lemma controlled_splitFold {a : DataType} : Controlled (.fold (splitStep (a:=a))) := by
  apply controlled_fold splitStep controlled_splitStep (.mul (.constant 8) .input)
  intro n O xs z pre post he y hy
  rcases z with ⟨k,u,v⟩
  rw [fold_splitStep] at hy
  cases hy
  have hpre : width (a:=.list a) pre≤width (a:=.list a) xs := by rw [he,width_list_append]; omega
  have ht := width_take (a:=a) pre k
  have hd := width_drop (a:=a) pre k
  have hk := bits_length_mono (Nat.sub_le k pre.length)
  simp only [width_pair (a:=.nat) (b:=.prod (.list a) (.list a)),
    width_pair (a:=.list a) (b:=.list a),width_nat,width_list_append,width_list_reverse,
    width_pair (a:=.list a) (b:=SplitState a),SizePolynomial.eval]
  omega
lemma controlled_splitAt {a : DataType} : Controlled (splitAtCode (a:=a)) := by
  have hf := controlled_splitFold (a:=a)
  have hr := controlled_listReverse (a:=a)
  unfold splitAtCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_take {a : DataType} : Controlled (takeCode (a:=a)) :=
  controlled_compose _ _ controlled_splitAt (controlled_atomic _ trivial)
lemma controlled_drop {a : DataType} : Controlled (dropCode (a:=a)) :=
  controlled_compose _ _ controlled_splitAt (controlled_atomic _ trivial)
lemma fold_fst_mem {A : Type*} (xs : List A) (z y : A)
    (hy : foldValue (fun p : A×A => some p.1) xs z=some y) : y=z ∨ y∈xs := by
  induction xs generalizing z with
  | nil => cases hy; exact Or.inl rfl
  | cons x xs ih =>
    change foldValue (fun p : A×A => some p.1) xs x=some y at hy
    rcases ih x hy with h|h
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])
lemma controlled_headD {a : DataType} : Controlled (headD (a:=a)) := by
  unfold headD
  apply controlled_compose
  · exact controlled_onLeft _ controlled_listReverse
  · apply controlled_fold (Expression.fst (a:=a) (b:=a)) (controlled_atomic _ trivial) (.mul (.constant 2) .input)
    intro n O xs z pre post he y hy
    have hh := fold_fst_mem pre z y hy
    have hw : width y≤width z+width (a:=.list a) xs := by
      rcases hh with hh|hh
      · subst y; omega
      · have hm : y∈xs := by rw [he]; exact List.mem_append_left post hh
        have hb := width_list_member y xs hm
        omega
    rw [width_pair (a:=.list a) (b:=a)]
    dsimp [SizePolynomial.eval]
    omega
lemma controlled_getD {a : DataType} : Controlled (getDCode (a:=a)) := by
  have hd := controlled_drop (a:=a)
  have hh := controlled_headD (a:=a)
  unfold getDCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_boolOr : Controlled boolOr := by unfold boolOr; repeat first
                                                                   | assumption
                                                                   | exact controlled_atomic _ trivial
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
lemma controlled_natEqual : Controlled natEqual := by unfold natEqual; repeat first
                                                                         | assumption
                                                                         | exact controlled_atomic _ trivial
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
lemma controlled_listAll : Controlled listAll := by
  unfold listAll
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · apply controlled_fold boolAnd controlled_boolAnd (.add .input (.constant 1))
    intro n O xs z pre post he y hy
    simp only [width_bool,SizePolynomial.eval]
    omega

open Expression
def wordDouble (w : Word) (b : Bool) : Word := if b then false::(w++w) else w++w
lemma wordDouble_length_le (w : Word) (b : Bool) : w.length≤(wordDouble w b).length := by
  cases b <;> simp [wordDouble,List.length_append] ; omega
lemma wordDouble_fold_length_le (xs : List Bool) (z : Word) : z.length≤(xs.foldl wordDouble z).length := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih => exact (wordDouble_length_le z b).trans (ih (wordDouble z b))
lemma wordDouble_prefix_length_le (pre post : List Bool) (z : Word) :
    (pre.foldl wordDouble z).length≤((pre++post).foldl wordDouble z).length := by
  rw [List.foldl_append]
  exact wordDouble_fold_length_le post _
lemma fold_wordDouble {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) (z : Word) :
    foldValue (run O wordRepeatStep) xs z=some (xs.foldl wordDouble z) := by
  apply foldValue_eq_foldl
  intro b w
  exact run_wordRepeatStep O b w
lemma controlled_wordRepeatStep : Controlled wordRepeatStep := by unfold wordRepeatStep; repeat first
                                                                                           | assumption
                                                                                           | exact controlled_atomic _ trivial
                                                                                           | apply controlled_compose
                                                                                           | apply controlled_both
                                                                                           | apply controlled_branch
lemma polySafe_wordRepeatFold : PolySafe (.fold wordRepeatStep)
    (fun S x => x.1.length≤S ∧ (x.1.foldl wordDouble x.2).length≤S) := by
  apply polySafe_fold wordRepeatStep _ (fun S x => width x≤5*S+4)
    (polySafe_of_controlled wordRepeatStep controlled_wordRepeatStep _
      (.add (.mul (.constant 5) .input) (.constant 4)) (by intros; assumption))
    (.add (.mul (.constant 10) .input) (.constant 4))
  · intro S x hx
    obtain ⟨xs,z⟩ := x
    dsimp only [Prod.fst,Prod.snd] at hx
    have hh := wordDouble_fold_length_le xs z
    rw [width_pair (a:=.list .bool) (b:=.word),width_list_bool,width_word]
    dsimp [SizePolynomial.eval]
    omega
  · intro n O S xs z hx pre post he y hy
    dsimp only [Prod.fst,Prod.snd] at hx
    rw [fold_wordDouble] at hy
    cases hy
    have hh := wordDouble_prefix_length_le pre post z
    rw [←he] at hh
    rw [width_word]
    dsimp [SizePolynomial.eval]
    omega
  · intro n O S xs z hx pre b post he y hy
    dsimp only [Prod.fst,Prod.snd] at hx
    rw [fold_wordDouble] at hy
    cases hy
    have hh := wordDouble_prefix_length_le pre (b::post) z
    rw [←he] at hh
    rw [width_pair (a:=.bool) (b:=.word),width_bool,width_word]
    omega
lemma polySafe_unary : PolySafe unary (fun S x => x≤S) := by
  unfold unary
  apply polySafe_compose _ _ _ _
    (polySafe_of_controlled _ (by repeat first
                                    | assumption
                                    | exact controlled_atomic _ trivial
                                    | apply controlled_compose
                                    | apply controlled_both
                                    | apply controlled_branch) _ .input (by
      intro S x hx
      exact (bits_length_le_value x).trans hx)) polySafe_wordRepeatFold
  intro n O S x hx y hy
  cases hy
  obtain ⟨w,hw,hlen⟩ := unary_value O x.bits []
  rw [fold_wordDouble] at hw
  have hwe : (x.bits.reverse.foldl wordDouble [])=w := Option.some.inj hw
  refine ⟨?_,?_⟩
  · simpa only [List.length_reverse] using (bits_length_le_value x).trans hx
  · rw [hwe,hlen]
    simpa only [List.length_nil,mul_zero,zero_add,binaryValue_bits] using hx

abbrev StateData := DataType.prod .word .word

def representedState (n : ℕ) (p : Word×Word) : Set (Fin n⊕Fin n) :=
  {i | Sum.elim (fun j => j∈wordSet n p.1) (fun j => j∈wordSet n p.2) i}
@[simp] lemma representedState_inl (n : ℕ) (p : Word×Word) (i : Fin n) :
    Sum.inl i∈representedState n p ↔ p.1[i.val]?.getD false=true := Iff.rfl
@[simp] lemma representedState_inr (n : ℕ) (p : Word×Word) (i : Fin n) :
    Sum.inr i∈representedState n p ↔ p.2[i.val]?.getD false=true := Iff.rfl
@[simp] lemma representedState_preinl (n : ℕ) (p : Word×Word) :
    Sum.inl ⁻¹' representedState n p=wordSet n p.1 := rfl
@[simp] lemma representedState_preinr (n : ℕ) (p : Word×Word) :
    Sum.inr ⁻¹' representedState n p=wordSet n p.2 := rfl
lemma wordSet_not {n : ℕ} (x : Word) (hx : x.length=n) :
    wordSet n (x.map Bool.not)=(wordSet n x)ᶜ := by
  ext i
  simp only [wordSet,Set.mem_ofPred_eq,Set.mem_compl_iff]
  have hi : i.val<x.length := by omega
  rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem (by simpa using hi),List.getElem_map]
  cases x[i.val] <;> simp

namespace Expression

def wordGet : Expression (.prod .word .nat) .bool :=
  both (both (fst >>> toList) snd) (constant false) >>> getDCode
def wordNot : Expression .word .word :=
  toList >>> both ident (constant (b:=.unit) ()) >>> mapWith (c:=.unit) (fst >>> boolNot) >>> fromList
def wordCountStep : Expression (.prod .bool .nat) .nat := branch ident (both ident (constant 1) >>> add)
def wordCount : Expression .word .nat := toList >>> both ident (constant 0) >>> fold wordCountStep

lemma run_wordGet {n : ℕ} (O : IndependenceOracle n) (x : Word) (j : ℕ) :
    run O wordGet (x,j)=some (x[j]?.getD false) := by
  change run O (getDCode (a:=.bool)) ((x,j),false)=_
  exact run_getDCode O (a:=.bool) x j false
lemma run_wordNot {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    run O wordNot x=some (x.map Bool.not) := by
  change ((run O (mapWith (c:=.unit) (fst >>> boolNot)) (x,())).bind (run O fromList))=_
  rw [run_mapWith O _ (fun b (_ : Unit) => !b) (by intro b z; exact run_boolNot O b)]
  change run O fromList (x.map Bool.not)=_
  exact run_fromList O _
lemma run_wordCount {n : ℕ} (O : IndependenceOracle n) (x : Word) :
    run O wordCount x=some (x.count true) := by
  have hf : ∀ (xs : Word) k,foldValue (run O wordCountStep) xs k=some (k+xs.count true) := by
    intro xs
    induction xs with
    | nil => intro k; simp [foldValue]
    | cons b xs ih =>
      intro k
      cases b with
      | false =>
        change foldValue (run O wordCountStep) xs k=some (k+(false::xs).count true)
        rw [ih]; simp
      | true =>
        change foldValue (run O wordCountStep) xs (k+1)=some (k+(true::xs).count true)
        rw [ih]; simp [Nat.add_comm,Nat.add_left_comm]
  change foldValue (run O wordCountStep) x 0=_
  simpa using hf x 0

def deficiencyCode : Expression (.prod .nat StateData) .nat :=
  both (both (snd >>> fst >>> wordLength) fst >>> add)
    (both (both (snd >>> fst >>> rank false) (snd >>> snd >>> wordCount) >>> add)
      (snd >>> snd >>> wordNot >>> rank true) >>> add) >>> natSub
lemma run_deficiencyCode {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (x y : Word)
    (hx : x.length=n) (hy : y.length=n) :
    run O deficiencyCode (r,(x,y))=
      some (n+r-(rankWord O false x+y.count true+rankWord O true (y.map Bool.not))) := by
  simp only [deficiencyCode,run_compose,run_both]
  simp [run,run_wordLength,run_wordCount,run_wordNot,hx,hy]
  rw [run_natSub]
end Expression

open scoped Classical in
lemma deficiencyCode_source {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r : ℕ) (x y : Word) (hx : x.length=n) (hy : y.length=n) :
    run O Expression.deficiencyCode (r,(x,y))=some (oracleDeficiency n r O (representedState n (x,y))) := by
  rw [Expression.run_deficiencyCode O r x y hx hy]
  unfold oracleDeficiency pairedDeficiencyOracle
  rw [representedState_preinl,representedState_preinr,
    rankWord_eq_rankOracle M₁ M₂ O hO hE₁ hE₂ false x hx,
    rankWord_eq_rankOracle M₁ M₂ O hO hE₁ hE₂ true (y.map Bool.not) (by simpa using hy),
    wordSet_not y hy]
  rw [Set.toFinset_compl]
  have hc : (wordSet n y).toFinset.card=y.count true := by
    simpa using wordSet_card y hy
  simp only [hc]

abbrev Optional (a : DataType) := DataType.prod .bool a
abbrev RandomRows := DataType.list .word

def optionData {a : DataType} (d : Value a) : Option (Value a) → Value (Optional a)
  | none => (false,d)
  | some x => (true,x)
lemma foldValue_append {A B : Type*} (f : A×B → Option B) (xs ys : List A) (z : B) :
    foldValue f (xs++ys) z=(foldValue f xs z).bind (foldValue f ys) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,foldValue,ih,Option.bind_assoc]

namespace Expression
@[simp] lemma run_ident {n : ℕ} (O : IndependenceOracle n) {a : DataType} (x : Value a) :
  run O (ident (a:=a)) x=some x := rfl
@[simp] lemma run_fst {n : ℕ} (O : IndependenceOracle n) {a b : DataType} :
  run O (fst (a:=a) (b:=b))=(fun x => some x.1) := rfl
@[simp] lemma run_snd {n : ℕ} (O : IndependenceOracle n) {a b : DataType} :
  run O (snd (a:=a) (b:=b))=(fun x => some x.2) := rfl
@[simp] lemma run_constant {n : ℕ} (O : IndependenceOracle n) {a b : DataType} (x : Value a) (y : Value b) :
  run O (constant (a:=a) (b:=b) y) x=some y := rfl
@[simp] lemma run_reverse {n : ℕ} (O : IndependenceOracle n) (x : Word) :
  run O reverse x=some x.reverse := rfl
@[simp] lemma run_toNat {n : ℕ} (O : IndependenceOracle n) (x : Word) :
  run O toNat x=some (binaryValue x) := rfl
@[simp] lemma run_less {n : ℕ} (O : IndependenceOracle n) (x y : ℕ) :
  run O less (x,y)=some (decide (x<y)) := rfl

def wordTake : Expression (.prod .word .nat) .word := onLeft toList >>> takeCode >>> fromList
def wordDrop : Expression (.prod .word .nat) .word := onLeft toList >>> dropCode >>> fromList
lemma run_wordTake {n : ℕ} (O : IndependenceOracle n) (x : Word) (k : ℕ) :
    run O wordTake (x,k)=some (x.take k) := by
  change ((run O (takeCode (a:=.bool)) (x,k)).bind (run O fromList))=_
  rw [run_takeCode]; exact run_fromList O _
lemma run_wordDrop {n : ℕ} (O : IndependenceOracle n) (x : Word) (k : ℕ) :
    run O wordDrop (x,k)=some (x.drop k) := by
  change ((run O (dropCode (a:=.bool)) (x,k)).bind (run O fromList))=_
  rw [run_dropCode]; exact run_fromList O _

abbrev RejectState := DataType.prod NN (Optional .nat)
def rejectStep : Expression (.prod .word RejectState) RejectState :=
  both (snd >>> fst)
    (letIn (both fst (snd >>> fst >>> snd) >>> wordTake >>> reverse >>> toNat)
      (applyIf (both snd (fst >>> snd >>> fst >>> fst) >>> less)
        (fst >>> snd >>> snd) (both (constant true) snd)))
def rejectCode : Expression (.prod RandomRows NN) (Optional .nat) :=
  both (fst >>> listReverse) (both snd (constant (false,0))) >>> fold rejectStep >>> snd

def rejectValue (v k : ℕ) : List Word → Option ℕ
  | [] => none
  | x::xs => let z := binaryValue (x.take k).reverse
      if z<v then some z else rejectValue v k xs
lemma run_rejectStep {n : ℕ} (O : IndependenceOracle n) (x : Word) (v k : ℕ) (z : Bool×ℕ) :
    run O rejectStep (x,((v,k),z))=some ((v,k),
      if binaryValue (x.take k).reverse<v then (true,binaryValue (x.take k).reverse) else z) := by
  simp only [rejectStep,run_both,run_letIn,run_compose,run_fst,run_snd,run_constant,
    run_reverse,run_toNat,run_applyIf,Option.bind_some,Option.map_some]
  rw [run_wordTake O x k]
  by_cases h : binaryValue (x.take k).reverse<v <;> simp [run,h]
lemma fold_reject {n : ℕ} (O : IndependenceOracle n) (v k : ℕ) (xs : List Word) (z : Bool×ℕ) :
    foldValue (run O rejectStep) xs.reverse ((v,k),z)=
      some ((v,k),match rejectValue v k xs with | none => z | some y => (true,y)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons,foldValue_append,ih]
    simp only [Option.bind_some,foldValue]
    rw [run_rejectStep]
    simp only [Option.bind_some]
    change _=some ((v,k),match rejectValue v k (x::xs) with | none => z | some y => (true,y))
    simp only [rejectValue]
    split_ifs <;> rfl
lemma run_rejectCode {n : ℕ} (O : IndependenceOracle n) (xs : List Word) (v k : ℕ) :
    run O rejectCode (xs,(v,k))=some (optionData 0 (rejectValue v k xs)) := by
  simp only [rejectCode,run_compose,run_both,run_fst,run_snd,run_constant,Option.bind_some,
    run_listReverse,Option.map_some]
  change ((foldValue (run O rejectStep) xs.reverse ((v,k),(false,0))).bind fun z => some z.2)=_
  rw [fold_reject]
  cases rejectValue v k xs <;> rfl
end Expression

lemma binaryValue_ofFn_reverse (h : ℕ) (bits : BitWord h) :
    binaryValue (List.ofFn bits).reverse=(wordEquiv h bits).val := by
  induction h with
  | zero => simp [wordEquiv,binaryValue]
  | succ h ih =>
    rw [List.ofFn_succ,List.reverse_cons,binaryValue_append]
    simp only [List.length_reverse,List.length_ofFn,ih,binaryValue]
    simp [wordEquiv,Equiv.trans_apply,Fin.consEquiv,finProdFinEquiv,finTwoEquiv]
    cases bits 0 <;> simp <;> rfl

lemma ofFn_bitPrefix (h H : ℕ) (hh : h≤H) (bits : BitWord H) :
    List.ofFn (bitPrefix h H hh bits)=(List.ofFn bits).take h := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simp [bitPrefix]

lemma rejectValue_ofFn (v h D : ℕ) (bits : Fin D → BitWord h) :
    Expression.rejectValue v h (List.ofFn (fun i => List.ofFn (bits i)))=
      (boundedUniform v h D bits).map Fin.val := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [List.ofFn_succ]
    simp only [Expression.rejectValue]
    rw [List.take_of_length_le (by simp),binaryValue_ofFn_reverse]
    simp only [boundedUniform]
    split_ifs <;> first | rfl | exact ih (Fin.tail bits)

lemma rejectValue_prefix (v h H D : ℕ) (hh : h≤H) (bits : Fin D → BitWord H) :
    Expression.rejectValue v h (List.ofFn (fun i => List.ofFn (bits i)))=
      (boundedUniform v h D (fun i => bitPrefix h H hh (bits i))).map Fin.val := by
  induction D with
  | zero => rfl
  | succ D ih =>
    rw [List.ofFn_succ]
    simp only [Expression.rejectValue,←ofFn_bitPrefix h H hh,binaryValue_ofFn_reverse,boundedUniform]
    split_ifs <;> first | rfl | exact ih (Fin.tail bits)

abbrev BankData := DataType.list RandomRows
abbrev Bank := List (List Word)
lemma rejectValue_lt (v h : ℕ) (xs : List Word) {i : ℕ}
    (hi : Expression.rejectValue v h xs=some i) : i<v := by
  induction xs with
  | nil => cases hi
  | cons x xs ih =>
    simp only [Expression.rejectValue] at hi
    split_ifs at hi with hx
    · cases hi; exact hx
    · exact ih hi

def bankEval {A : Type*} : DrawTree A → Bank → Option A × Bank
  | .leaf a,bank => (some a,bank)
  | .draw _ _,[] => (none,[])
  | .draw v k,rows::bank =>
    match hi : Expression.rejectValue (v+1) (Nat.clog 2 (v+1)) rows with
    | none => (none,bank)
    | some i => bankEval (k ⟨i,rejectValue_lt _ _ _ hi⟩) bank

lemma bankEval_bind {A B : Type*} (t : DrawTree A) (f : A → DrawTree B) (bank : Bank) :
    bankEval (t.bind f) bank=
      match bankEval t bank with
      | (none,rest) => (none,rest)
      | (some a,rest) => bankEval (f a) rest := by
  induction t generalizing bank with
  | leaf a => rfl
  | draw v k ih =>
    cases bank with
    | nil => rfl
    | cons rows bank =>
      simp only [DrawTree.bind,bankEval]
      split <;> first | rfl | exact ih _ bank
lemma bankEval_map {A B : Type*} (t : DrawTree A) (f : A → B) (bank : Bank) :
    bankEval (t.map f) bank=((bankEval t bank).1.map f,(bankEval t bank).2) := by
  rw [DrawTree.map,bankEval_bind]
  cases bankEval t bank with
  | mk o rest => cases o <;> rfl

def bankEncode {H D M : ℕ} (bits : Fin M → Fin D → BitWord H) : Bank :=
  List.ofFn (fun m => List.ofFn (fun d => List.ofFn (bits m d)))
lemma bankEncode_succ {H D M : ℕ} (bits : Fin (M+1) → Fin D → BitWord H) :
    bankEncode bits=List.ofFn (fun d => List.ofFn (bits 0 d))::bankEncode (Fin.tail bits) := by
  exact List.ofFn_succ
lemma bankEval_run {A : Type*} (H D M : ℕ) (t : DrawTree A) (ht : DrawTree.Fits H M t)
    (bits : Fin M → Fin D → BitWord H) :
    (bankEval t (bankEncode bits)).1=DrawTree.run H D M t bits := by
  induction t generalizing M with
  | leaf a => cases M <;> rfl
  | draw v k ih =>
    cases M with
    | zero => exact False.elim ht
    | succ M =>
      rw [bankEncode_succ]
      simp only [bankEval,DrawTree.run,dif_pos ht.1]
      have he := rejectValue_prefix (v+1) (Nat.clog 2 (v+1)) H D ht.1 (bits 0)
      cases hu : boundedUniform (v+1) (Nat.clog 2 (v+1)) D
          (fun i => bitPrefix _ H ht.1 (bits 0 i)) with
      | none =>
        simp only [hu,Option.map_none] at he
        split
        · rfl
        · rename_i i hi
          have hh := he.symm.trans hi
          cases hh
      | some i =>
        simp only [hu,Option.map_some] at he
        split
        · rename_i hi
          have hh := he.symm.trans hi
          cases hh
        · rename_i j hj
          have hh := Option.some.inj (he.symm.trans hj)
          subst j
          exact ih i M (ht.2 i) (Fin.tail bits)

open Expression

def zeroValue : (a : DataType) → Value a
  | .unit => ()
  | .bool => false
  | .nat => 0
  | .word => []
  | .prod a b => (zeroValue a,zeroValue b)
  | .list _ => []
def optionalValue (a : DataType) : Option (Value a) → Value (Optional a) := optionData (zeroValue a)
def decodeOptional {a : DataType} (x : Value (Optional a)) : Option (Value a) := if x.1 then some x.2 else none
@[simp] lemma decode_optionalValue (a : DataType) (x : Option (Value a)) :
    decodeOptional (optionalValue a x)=x := by cases x <;> rfl

abbrev Effect (a b : DataType) := Expression (.prod a BankData) (.prod (Optional b) BankData)
namespace Expression
lemma clog_two_size_pred (v : ℕ) : Nat.clog 2 v=(v-1).size := by
  apply Nat.le_antisymm
  · apply (Nat.clog_le_iff_le_pow (by norm_num)).mpr
    have h := Nat.lt_size_self (v-1)
    omega
  · apply Nat.size_le.mpr
    have h := Nat.le_pow_clog (by norm_num : 1<2) v
    have hp : 0<2^(Nat.clog 2 v) := by positivity
    omega

def clogCode : Expression .nat .nat := both ident (constant 1) >>> natSub >>> toBits >>> wordLength
lemma run_clogCode {n : ℕ} (O : IndependenceOracle n) (v : ℕ) :
    run O clogCode v=some (Nat.clog 2 v) := by
  simp only [clogCode,run_compose,run_both,run_ident,run_constant,Option.bind_some,Option.map_some]
  rw [run_natSub]
  change run O wordLength (v-1).bits=_
  rw [run_wordLength,Nat.size_eq_bits_len,clog_two_size_pred]

end Expression
open Expression
namespace Effect

def pure {a b} (p : Expression a b) : Effect a b := both (both (constant true) (fst >>> p)) snd
def fail {a b} : Effect a b := both (constant (optionalValue b none)) snd

def bind {a b c} (p : Effect a b) (q : Effect b c) : Effect a c :=
  p >>> applyIf (fst >>> fst)
    (both (constant (optionalValue c none)) snd)
    (both (fst >>> snd) snd >>> q)

def keep {a b} (p : Effect a b) : Effect a (.prod a b) :=
  letIn p (both
    (applyIf (snd >>> fst >>> fst) (constant (optionalValue (.prod a b) none))
      (both (constant true) (both (fst >>> fst) (snd >>> fst >>> snd))))
    (snd >>> snd))

def letIn {a b c} (p : Effect a b) (q : Effect (.prod a b) c) : Effect a c :=
  bind (keep p) q

def draw : Effect .nat .nat :=
  both
    (both (snd >>> both ident (constant []) >>> headD) (both fst (fst >>> clogCode)) >>> rejectCode)
    (snd >>> both ident (constant 1) >>> dropCode)

lemma run_pure {n : ℕ} (O : IndependenceOracle n) {a b} (p : Expression a b)
    (x : Value a) (y : Value b) (bank : Bank) (hp : run O p x=some y) :
    run O (pure p) (x,bank)=some (optionalValue b (some y),bank) := by
  simp only [pure,run_both,run_compose,run_fst,run_snd,run_constant,
    Option.bind_some,hp,Option.map_some]
  rfl
lemma run_fail {n : ℕ} (O : IndependenceOracle n) {a b} (x : Value a) (bank : Bank) :
    run O (fail (a:=a) (b:=b)) (x,bank)=some (optionalValue b none,bank) := rfl
lemma run_bind {n : ℕ} (O : IndependenceOracle n) {a b c} (p : Effect a b) (q : Effect b c)
    (x : Value a) (bank rest : Bank) (y : Option (Value b))
    (hp : run O p (x,bank)=some (optionalValue b y,rest)) :
    run O (bind p q) (x,bank)=
      match y with
      | none => some (optionalValue c none,rest)
      | some z => run O q (z,rest) := by
  cases y <;> dsimp only <;> rw [bind,run_compose,hp,Option.bind_some,run_applyIf] <;> rfl
lemma run_keep {n : ℕ} (O : IndependenceOracle n) {a b} (p : Effect a b)
    (x : Value a) (bank rest : Bank) (y : Value b)
    (hp : run O p (x,bank)=some (optionalValue b (some y),rest)) :
    run O (keep p) (x,bank)=some (optionalValue (.prod a b) (some (x,y)),rest) := by
  rw [keep,run_letIn,hp]
  rfl
lemma run_draw {n : ℕ} (O : IndependenceOracle n) (v : ℕ) (bank : Bank) :
    run O draw (v,bank)=some (optionData 0
      (Expression.rejectValue v (Nat.clog 2 v) (bank.headD [])),bank.drop 1) := by
  simp only [draw,run_both,run_compose,run_fst,run_snd,run_ident,run_constant,Option.bind_some,Option.map_some]
  rw [run_headD,run_clogCode,run_dropCode]
  simp only [Option.bind_some,Option.map_some]
  rw [run_rejectCode]
  rfl

def Realizes {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b : DataType}
    (p : Effect a b) (encode : A → Value b) (x : Value a) (t : DrawTree A) : Prop :=
  ∀ bank, run O p (x,bank)=some
    (optionalValue b ((bankEval t bank).1.map encode),(bankEval t bank).2)

lemma realizes_pure {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b : DataType}
    (p : Expression a b) (encode : A → Value b) (x : Value a) (y : A)
    (hp : run O p x=some (encode y)) : Realizes O (pure p) encode x (.leaf y) := by
  intro bank
  exact run_pure O p x (encode y) bank hp

lemma realizes_bind {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c : DataType}
    (p : Effect a b) (q : Effect b c) (ea : A → Value b) (eb : B → Value c)
    (x : Value a) (t : DrawTree A) (f : A → DrawTree B)
    (hp : Realizes O p ea x t) (hq : ∀ y,Realizes O q eb (ea y) (f y)) :
    Realizes O (bind p q) eb x (t.bind f) := by
  intro bank
  rw [bankEval_bind]
  cases ht : bankEval t bank with
  | mk out rest =>
    have hh := hp bank
    rw [ht] at hh
    cases out with
    | none => exact run_bind O p q x bank rest none hh
    | some y =>
      rw [run_bind O p q x bank rest (some (ea y)) hh]
      exact hq y rest

lemma realizes_keep {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b : DataType}
    (p : Effect a b) (ea : A → Value b) (x : Value a) (t : DrawTree A)
    (hp : Realizes O p ea x t) :
    Realizes O (keep p) (fun y => (x,ea y)) x t := by
  intro bank
  have hh := hp bank
  cases ht : bankEval t bank with
  | mk out rest =>
    rw [ht] at hh
    cases out with
    | none => rw [keep,run_letIn,hh]; rfl
    | some y => exact run_keep O p x bank rest (ea y) hh

lemma realizes_letIn {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c : DataType}
    (p : Effect a b) (q : Effect (.prod a b) c) (ea : A → Value b) (eb : B → Value c)
    (x : Value a) (t : DrawTree A) (f : A → DrawTree B)
    (hp : Realizes O p ea x t) (hq : ∀ y,Realizes O q eb (x,ea y) (f y)) :
    Realizes O (letIn p q) eb x (t.bind f) :=
  realizes_bind O (keep p) q _ eb x t f (realizes_keep O p ea x t hp) hq

lemma realizes_draw {n : ℕ} (O : IndependenceOracle n) (v : ℕ) :
    Realizes O draw Fin.val (v+1) (.draw v DrawTree.leaf) := by
  intro bank
  rw [run_draw]
  cases bank with
  | nil => rfl
  | cons rows bank =>
    simp only [bankEval]
    split
    · rename_i hi
      simp only [List.headD_cons,List.drop_succ_cons,List.drop_zero,hi,Option.map_none]
      rfl
    · rename_i i hi
      simp only [List.headD_cons,List.drop_succ_cons,List.drop_zero,hi,Option.map_some]
      rfl

def map {a b c} (p : Effect a b) (q : Expression b c) : Effect a c := bind p (pure q)
def precompose {a b c} (p : Expression a b) (q : Effect b c) : Effect a c := onLeft p >>> q

def choose {a b} (test : Expression a .bool) (p q : Effect a b) : Effect a b :=
  applyIf (fst >>> test) p q

lemma run_precompose {n : ℕ} (O : IndependenceOracle n) {a b c} (p : Expression a b)
    (q : Effect b c) (x : Value a) (y : Value b) (bank : Bank)
    (hp : run O p x=some y) : run O (precompose p q) (x,bank)=run O q (y,bank) := by
  simp only [precompose,onLeft,run_compose,run_both,run_fst,run_snd,Option.bind_some,hp,Option.map_some]

lemma realizes_precompose {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b c}
    (p : Expression a b) (q : Effect b c) (ea : A → Value c) (x : Value a) (y : Value b)
    (t : DrawTree A) (hp : run O p x=some y) (hq : Realizes O q ea y t) :
    Realizes O (precompose p q) ea x t := by
  intro bank
  rw [run_precompose O p q x y bank hp]
  exact hq bank

lemma run_choose {n : ℕ} (O : IndependenceOracle n) {a b} (test : Expression a .bool)
    (p q : Effect a b) (x : Value a) (bank : Bank) (v : Bool)
    (ht : run O test x=some v) :
    run O (choose test p q) (x,bank)=if v then run O q (x,bank) else run O p (x,bank) := by
  rw [choose,run_applyIf]
  change ((run O test x).bind fun v => if v then _ else _)=_
  rw [ht,Option.bind_some]

lemma realizes_map {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c}
    (p : Effect a b) (q : Expression b c) (ea : A → Value b) (eb : B → Value c)
    (x : Value a) (t : DrawTree A) (f : A → B)
    (hp : Realizes O p ea x t) (hq : ∀ y,run O q (ea y)=some (eb (f y))) :
    Realizes O (map p q) eb x (t.map f) :=
  realizes_bind O p (pure q) ea eb x t (fun y => .leaf (f y)) hp
    (fun y => realizes_pure O q eb (ea y) (f y) (hq y))
end Effect

def iterateM {A : Type*} (f : A → Option A) : ℕ → A → Option A
  | 0,x => some x
  | k+1,x => (f x).bind (iterateM f k)
lemma iterateM_some {A : Type*} (f : A → Option A) (x : A) (h : f x=some x) (k : ℕ) :
    iterateM f k x=some x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterateM,h,Option.bind_some,ih]
namespace Expression
lemma run_iterateNatM {n : ℕ} (O : IndependenceOracle n) {a : DataType}
    (p : Expression a a) (k : ℕ) (x : Value a) :
    run O (iterateNat p) (k,x)=iterateM (run O p) k x := by
  have hf : ∀ (w : Word) (z : Value a),
      foldValue (run O (snd (a:=.bool) >>> p)) w z=iterateM (run O p) w.length z := by
    intro w
    induction w with
    | nil => intro z; rfl
    | cons b w ih =>
      intro z
      change ((run O p z).bind (foldValue (run O (snd (a:=.bool) >>> p)) w))=_
      simp only [List.length_cons,iterateM]
      congr 1
      funext v
      exact ih v
  obtain ⟨w,hw,hlen⟩ := run_unary O k
  simp only [iterateNat,onLeft,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [hw]
  change foldValue (run O (snd (a:=.bool) >>> p)) w x=_
  rw [hf,hlen]
end Expression
namespace Effect

def loopStep {a} (p : Effect a a) : Expression (.prod (Optional a) BankData) (.prod (Optional a) BankData) :=
  applyIf (fst >>> fst) ident (both (fst >>> snd) snd >>> p)
def repeatCode {a} (p : Effect a a) : Effect (.prod .nat a) a :=
  both (fst >>> fst) (both (both (constant (b:=.bool) true) (fst >>> snd)) snd) >>> iterateNat (loopStep p)
lemma run_loopStep_none {n : ℕ} (O : IndependenceOracle n) {a} (p : Effect a a) (bank : Bank) :
    run O (loopStep p) (optionalValue a none,bank)=some (optionalValue a none,bank) := rfl
lemma run_loopStep_some {n : ℕ} (O : IndependenceOracle n) {a} (p : Effect a a)
    (x : Value a) (bank : Bank) :
    run O (loopStep p) (optionalValue a (some x),bank)=run O p (x,bank) := rfl
lemma run_repeat {n : ℕ} (O : IndependenceOracle n) {a} (p : Effect a a)
    (k : ℕ) (x : Value a) (bank : Bank) :
    run O (repeatCode p) ((k,x),bank)=iterateM (run O (loopStep p)) k (optionalValue a (some x),bank) := by
  change run O (iterateNat (loopStep p)) (k,(optionalValue a (some x),bank))=_
  exact run_iterateNatM O _ _ _

def treeRepeat {A : Type*} (f : A → DrawTree A) : ℕ → A → DrawTree A
  | 0,x => .leaf x
  | k+1,x => (f x).bind (treeRepeat f k)
lemma realizes_repeat {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a}
    (p : Effect a a) (ea : A → Value a) (f : A → DrawTree A)
    (hp : ∀ x,Realizes O p ea (ea x) (f x)) (k : ℕ) (x : A) :
    Realizes O (repeatCode p) ea (k,ea x) (treeRepeat f k x) := by
  intro bank
  rw [run_repeat]
  induction k generalizing x bank with
  | zero => rfl
  | succ k ih =>
    rw [iterateM,run_loopStep_some,hp x bank,Option.bind_some,treeRepeat,bankEval_bind]
    cases ht : bankEval (f x) bank with
    | mk out rest =>
      cases out with
      | none =>
        simpa only [Option.map_none] using iterateM_some (run O (loopStep p))
          (optionalValue a none,rest) (run_loopStep_none O p rest) k
      | some y => exact ih y rest

end Effect
end MachineCode

namespace DrawTree
variable {A B : Type*}
lemma Reindexed.trans {t u v : DrawTree A} (h : Reindexed t u) (g : Reindexed u v) :
    Reindexed t v := by
  induction h generalizing v with
  | leaf a => cases g; exact .leaf a
  | draw m k l e h ih =>
    cases g with
    | draw _ _ z f gz =>
      exact .draw m k z (e.trans f) (fun i => ih i (gz (e i)))
lemma uniformVia_reindexed_via (A : Type*) [Fintype A] [Nonempty A]
    (e f : Fin (Fintype.card A) ≃ A) : Reindexed (uniformVia A e) (uniformVia A f) :=
  (uniformVia_reindexed A e).trans (uniformVia_reindexed A f).symm
end DrawTree
namespace MachineCode
open Expression
namespace Effect

def RealizesLaw {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b : DataType}
    (p : Effect a b) (encode : A → Value b) (x : Value a) (t : DrawTree A) : Prop :=
  ∃ u, DrawTree.Reindexed t u ∧ Realizes O p encode x u
lemma Realizes.law {n : ℕ} {O : IndependenceOracle n} {A : Type*} {a b} {p : Effect a b}
    {e : A → Value b} {x : Value a} {t : DrawTree A} (h : Realizes O p e x t) :
    RealizesLaw O p e x t := ⟨t,.refl t,h⟩
lemma RealizesLaw.reindex {n : ℕ} {O : IndependenceOracle n} {A : Type*} {a b}
    {p : Effect a b} {e : A → Value b} {x : Value a} {t u : DrawTree A}
    (h : RealizesLaw O p e x u) (ht : DrawTree.Reindexed t u) : RealizesLaw O p e x t := by
  rcases h with ⟨v,hv,hp⟩
  exact ⟨v,ht.trans hv,hp⟩
lemma law_bind {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c}
    (p : Effect a b) (q : Effect b c) (ea : A → Value b) (eb : B → Value c)
    (x : Value a) (t : DrawTree A) (f : A → DrawTree B)
    (hp : RealizesLaw O p ea x t) (hq : ∀ y,RealizesLaw O q eb (ea y) (f y)) :
    RealizesLaw O (bind p q) eb x (t.bind f) := by
  classical
  rcases hp with ⟨u,hu,hp⟩
  choose g hg hq using hq
  exact ⟨u.bind g,hu.bind hg,realizes_bind O p q ea eb x u g hp hq⟩
lemma law_letIn {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c}
    (p : Effect a b) (q : Effect (.prod a b) c) (ea : A → Value b) (eb : B → Value c)
    (x : Value a) (t : DrawTree A) (f : A → DrawTree B)
    (hp : RealizesLaw O p ea x t) (hq : ∀ y,RealizesLaw O q eb (x,ea y) (f y)) :
    RealizesLaw O (letIn p q) eb x (t.bind f) := by
  classical
  rcases hp with ⟨u,hu,hp⟩
  choose g hg hq using hq
  exact ⟨u.bind g,hu.bind hg,realizes_letIn O p q ea eb x u g hp hq⟩
lemma law_precompose {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b c}
    (p : Expression a b) (q : Effect b c) (ea : A → Value c) (x : Value a) (y : Value b)
    (t : DrawTree A) (hp : run O p x=some y) (hq : RealizesLaw O q ea y t) :
    RealizesLaw O (precompose p q) ea x t := by
  rcases hq with ⟨u,hu,hq⟩
  exact ⟨u,hu,realizes_precompose O p q ea x y u hp hq⟩
lemma law_map {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c}
    (p : Effect a b) (q : Expression b c) (ea : A → Value b) (eb : B → Value c)
    (x : Value a) (t : DrawTree A) (f : A → B)
    (hp : RealizesLaw O p ea x t) (hq : ∀ y,run O q (ea y)=some (eb (f y))) :
    RealizesLaw O (map p q) eb x (t.map f) := by
  rcases hp with ⟨u,hu,hp⟩
  exact ⟨u.map f,hu.map f,realizes_map O p q ea eb x u f hp hq⟩
lemma law_choose {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b}
    (test : Expression a .bool) (p q : Effect a b) (ea : A → Value b)
    (x : Value a) (t : DrawTree A) (v : Bool) (ht : run O test x=some v)
    (h : RealizesLaw O (if v then q else p) ea x t) :
    RealizesLaw O (choose test p q) ea x t := by
  rcases h with ⟨u,hu,hp⟩
  refine ⟨u,hu,fun bank => ?_⟩
  rw [run_choose O test p q x bank v ht]
  cases v <;> exact hp bank
end Effect
end MachineCode

namespace DrawTree
variable {A B C : Type*}
lemma bind_leaf (t : DrawTree A) : t.bind leaf=t := by
  induction t with
  | leaf a => rfl
  | draw v f ih => simp only [bind,ih]
lemma map_bind (t : DrawTree A) (f : A → B) (g : B → DrawTree C) :
    (t.map f).bind g=t.bind (fun a => g (f a)) := by
  rw [DrawTree.map,bind_assoc]
  rfl
lemma bind_map (t : DrawTree A) (f : A → DrawTree B) (g : B → C) :
    (t.bind f).map g=t.bind (fun a => (f a).map g) := bind_assoc t f _
lemma map_map (t : DrawTree A) (f : A → B) (g : B → C) :
    (t.map f).map g=t.map (g ∘ f) := map_bind t f _
end DrawTree
namespace MachineCode

open Expression

def optionEncode {A : Type*} {a} (e : A → Value a) (x : Option A) : Value (Optional a) :=
  optionalValue a (x.map e)
@[simp] lemma optionEncode_none {A : Type*} {a} (e : A → Value a) :
    optionEncode e none=(false,zeroValue a) := rfl
@[simp] lemma optionEncode_some {A : Type*} {a} (e : A → Value a) (x : A) :
    optionEncode e (some x)=(true,e x) := rfl
namespace Effect

def someCode {a b} (p : Effect a b) : Effect a (Optional b) :=
  map p (both (constant true) ident)
def noneCode {a b} : Effect a (Optional b) := pure (constant (optionalValue b none))
def optionContinue {a b} (q : Effect a (Optional b)) : Effect (Optional a) (Optional b) :=
  choose fst noneCode (precompose snd q)
def optionBind {a b c} (p : Effect a (Optional b)) (q : Effect b (Optional c)) : Effect a (Optional c) :=
  bind p (optionContinue q)

lemma law_some {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b} (p : Effect a b)
    (ea : A → Value b) (x : Value a) (t : DrawTree A) (h : RealizesLaw O p ea x t) :
    RealizesLaw O (someCode p) (optionEncode ea) x (t.map some) :=
  law_map O p _ ea (optionEncode ea) x t some h (fun _ => rfl)
lemma law_none {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b} (ea : A → Value b) (x : Value a) :
    RealizesLaw O (noneCode (a:=a) (b:=b)) (optionEncode ea) x (.leaf none) :=
  (realizes_pure O _ _ _ none rfl).law
lemma law_optionContinue {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b}
    (q : Effect a (Optional b)) (ea : A → Value a) (eb : B → Value b)
    (f : A → DrawTree (Option B)) (x : Option A)
    (hq : ∀ y,RealizesLaw O q (optionEncode eb) (ea y) (f y)) :
    RealizesLaw O (optionContinue q) (optionEncode eb) (optionEncode ea x)
      (match x with | none => .leaf none | some y => f y) := by
  unfold optionContinue
  cases x with
  | none => exact law_choose O _ _ _ _ _ _ false rfl (law_none O eb _)
  | some y =>
    exact law_choose O _ _ _ _ _ _ true rfl
      (law_precompose O snd q _ _ _ _ rfl (hq y))
lemma law_optionBind {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c}
    (p : Effect a (Optional b)) (q : Effect b (Optional c))
    (ea : A → Value b) (eb : B → Value c) (x : Value a)
    (t : DrawTree (Option A)) (f : A → DrawTree (Option B))
    (hp : RealizesLaw O p (optionEncode ea) x t)
    (hq : ∀ y,RealizesLaw O q (optionEncode eb) (ea y) (f y)) :
    RealizesLaw O (optionBind p q) (optionEncode eb) x (t.optionBind f) :=
  law_bind O p (optionContinue q) (optionEncode ea) (optionEncode eb) x t _ hp
    (fun y => law_optionContinue O q ea eb f y hq)

lemma law_repeat {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a}
    (p : Effect a a) (ea : A → Value a) (f : A → DrawTree A)
    (hp : ∀ x,RealizesLaw O p ea (ea x) (f x)) (k : ℕ) (x : A) :
    RealizesLaw O (repeatCode p) ea (k,ea x) (treeRepeat f k x) := by
  classical
  choose g hg hp using hp
  have hh : ∀ k x, DrawTree.Reindexed (treeRepeat f k x) (treeRepeat g k x) := by
    intro k
    induction k with
    | zero => intro x; exact .leaf x
    | succ k ih => intro x; exact (hg x).bind ih
  exact ⟨treeRepeat g k x,hh k x,realizes_repeat O p ea g hp k x⟩
lemma treeRepeat_succ_last {A : Type*} (f : A → DrawTree A) (k : ℕ) (x : A) :
    treeRepeat f (k+1) x=(treeRepeat f k x).bind f := by
  induction k generalizing x with
  | zero => exact DrawTree.bind_leaf (f x)
  | succ k ih =>
    change (f x).bind (treeRepeat f (k+1))=((f x).bind (treeRepeat f k)).bind f
    rw [DrawTree.bind_assoc]
    congr 1
    funext y
    exact ih y
lemma treeRepeat_option {A : Type*} (f : A → DrawTree (Option A)) (k : ℕ) (x : A) :
    treeRepeat (fun u => match u with | none => .leaf none | some a => f a) k (some x)=
      DrawTree.iterate f k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [treeRepeat_succ_last,ih]; rfl

def iterateCode {a} (p : Effect a (Optional a)) : Effect (.prod .nat a) (Optional a) :=
  precompose (both fst (both (constant true) snd)) (repeatCode (optionContinue p))
lemma law_iterate {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a}
    (p : Effect a (Optional a)) (ea : A → Value a) (f : A → DrawTree (Option A))
    (hp : ∀ x,RealizesLaw O p (optionEncode ea) (ea x) (f x)) (k : ℕ) (x : A) :
    RealizesLaw O (iterateCode p) (optionEncode ea) (k,ea x) (DrawTree.iterate f k x) := by
  unfold iterateCode
  apply law_precompose O _ _ _ _ (k,optionEncode ea (some x)) _ rfl
  rw [←treeRepeat_option]
  apply law_repeat
  intro u
  exact law_optionContinue O p ea ea f u hp
end Effect

lemma polySafe_reparam {a b : DataType} (p : Expression a b) (R : ℕ → Value a → Prop)
    (hp : PolySafe p R) (g : SizePolynomial) : PolySafe p (fun S x => R (g.eval S) x) := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f.subst g,fun O S x hx => by rw [SizePolynomial.eval_subst]; exact hf O _ x hx⟩
lemma polySafe_post {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : ℕ → Value a → Prop) (hp : PolySafe p R) (hq : Controlled q) : PolySafe (p >>> q) R := by
  obtain ⟨f,hf⟩ := hp
  apply polySafe_compose p q R (fun S y => width y≤f.eval S) ⟨f,hf⟩
    (polySafe_of_controlled q hq _ f (by intros; assumption))
  intro n O S x hx y hy
  exact safe_output (hf O S x hx) hy
lemma foldValue_iterateM {n : ℕ} (O : IndependenceOracle n) {a : DataType}
    (p : Expression a a) (xs : List Bool) (z : Value a) :
    foldValue (run O (Expression.snd (a:=.bool) >>> p)) xs z=iterateM (run O p) xs.length z := by
  induction xs generalizing z with
  | nil => rfl
  | cons b xs ih => simp only [foldValue,run_compose,run_snd,Option.bind_some,List.length_cons,iterateM]; simp_rw [ih]

lemma polySafe_iterateNat {a : DataType} (p : Expression a a)
    (R : ℕ → Value (.prod .nat a) → Prop) (Q : ℕ → Value a → Prop)
    (hp : PolySafe p Q) (g : SizePolynomial)
    (hinput : ∀ S k z,R S (k,z) → k+width (a:=a) z≤g.eval S)
    (hacc : ∀ {n : ℕ} (O : IndependenceOracle n) S k z,R S (k,z) →
      ∀ j,j≤k → ∀ y,iterateM (run O p) j z=some y → width (a:=a) y≤g.eval S)
    (hbody : ∀ {n : ℕ} (O : IndependenceOracle n) S k z,R S (k,z) →
      ∀ j,j<k → ∀ y,iterateM (run O p) j z=some y → Q S y) :
    PolySafe (iterateNat p) R := by
  let T : SizePolynomial := .add (.mul (.constant 12) g) (.constant 4)
  have hnatwidth : ∀ S x,R S x → width x≤T.eval S := by
    intro S x hx
    obtain ⟨k,z⟩ := x
    have hh : k+width (a:=a) z≤g.eval S := hinput S k z hx
    have hb := bits_length_le_value k
    rw [width_pair (a:=.nat) (b:=a),width_nat]
    dsimp [T,SizePolynomial.eval]
    have h₁ := Nat.mul_le_mul_left 2 hh
    omega
  have hu : PolySafe (onLeft (c:=a) unary) R := by
    unfold onLeft
    apply polySafe_both
    · apply polySafe_compose _ _ R (fun S k => k≤g.eval S)
        (polySafe_of_controlled Expression.fst (by repeat first
                                                     | assumption
                                                     | exact controlled_atomic _ trivial
                                                     | apply controlled_compose
                                                     | apply controlled_both
                                                     | apply controlled_branch) R T hnatwidth)
        (polySafe_reparam unary (fun S k => k≤S) polySafe_unary g)
      intro n O S x hx y hy
      obtain ⟨k,z⟩ := x
      simp only [run_fst, Option.some.injEq] at hy
      subst y
      have hh : k+width (a:=a) z≤g.eval S := hinput S k z hx
      exact (Nat.le_add_right k (width (a:=a) z)).trans hh
    · exact polySafe_of_controlled Expression.snd (by repeat first
                                                        | assumption
                                                        | exact controlled_atomic _ trivial
                                                        | apply controlled_compose
                                                        | apply controlled_both
                                                        | apply controlled_branch) R T hnatwidth
  let Rw : ℕ → Value (.prod .word a) → Prop := fun S x => R S (x.1.length,x.2)
  let Rl : ℕ → Value (.prod (.list .bool) a) → Prop := fun S x => R S (x.1.length,x.2)
  have hw : ∀ S x,Rw S x → width x≤T.eval S := by
    intro S x hx
    obtain ⟨w,z⟩ := x
    have hh : w.length+width (a:=a) z≤g.eval S := hinput S w.length z hx
    rw [width_pair (a:=.word) (b:=a),width_word]
    dsimp [T,SizePolynomial.eval]
    omega
  have hfold : PolySafe (.fold (snd >>> p)) Rl := by
    refine polySafe_fold (Expression.snd (a:=.bool) >>> p) Rl
      (fun S x => width x≤T.eval S ∧ Q S x.2) ?_ T ?_ ?_ ?_
    · apply polySafe_compose _ _ _ Q
        (polySafe_of_controlled Expression.snd (by repeat first
                                                     | assumption
                                                     | exact controlled_atomic _ trivial
                                                     | apply controlled_compose
                                                     | apply controlled_both
                                                     | apply controlled_branch) _ T (by intro S x hx; exact hx.1)) hp
      intro n O S x hx y hy
      cases hy
      exact hx.2
    · intro S x hx
      obtain ⟨xs,z⟩ := x
      have hh : xs.length+width (a:=a) z≤g.eval S := hinput S xs.length z hx
      rw [width_pair (a:=.list .bool) (b:=a),width_list_bool]
      dsimp [T,SizePolynomial.eval]
      omega
    · intro n O S xs z hx pre post he y hy
      rw [foldValue_iterateM] at hy
      have hj : pre.length≤xs.length := by rw [he,List.length_append]; omega
      have hh := hacc O S xs.length z hx pre.length hj y hy
      dsimp [T,SizePolynomial.eval]
      omega
    · intro n O S xs z hx pre b post he y hy
      rw [foldValue_iterateM] at hy
      have hj : pre.length<xs.length := by rw [he,List.length_append,List.length_cons]; omega
      have hh := hacc O S xs.length z hx pre.length hj.le y hy
      refine ⟨?_,hbody O S xs.length z hx pre.length hj y hy⟩
      rw [width_pair (a:=.bool) (b:=a),width_bool]
      dsimp [T,SizePolynomial.eval]
      omega
  unfold iterateNat iterateWord
  apply polySafe_compose _ _ R Rw hu
  · apply polySafe_compose _ _ Rw Rl
      (polySafe_of_controlled _ (by unfold onLeft; repeat first
                                                     | assumption
                                                     | exact controlled_atomic _ trivial
                                                     | apply controlled_compose
                                                     | apply controlled_both
                                                     | apply controlled_branch) Rw T hw) hfold
    intro n O S x hx y hy
    cases hy
    exact hx
  · intro n O S x hx y hy
    obtain ⟨k,z⟩ := x
    obtain ⟨w,hw,hk⟩ := run_unary O k
    simp only [onLeft,run_both,run_compose,run_fst,run_snd,Option.bind_some,hw,Option.map_some] at hy
    cases hy
    change R S (w.length,z)
    rwa [hk]

lemma iterateM_total {A : Type*} (p : A → Option A) (f : A → A)
    (hp : ∀ x,p x=some (f x)) (k : ℕ) (x : A) : iterateM p k x=some ((f^[k]) x) := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [iterateM,hp,Option.bind_some,ih,Function.iterate_succ_apply]
lemma width_list_le {a : DataType} (xs : List (Value a)) (S : ℕ)
    (hs : ∀ x∈xs,width (a:=a) x≤S) : width (a:=.list a) xs≤xs.length*(2*S+2) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := hs x (by simp)
    have hh := ih (fun y hy => hs y (by simp [hy]))
    rw [width_cons (a:=a),List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
lemma width_range (k : ℕ) : width (a:=.list .nat) (List.range k)≤k*(2*k+2) := by
  simpa only [List.length_range] using width_list_le (a:=.nat) (List.range k) k (by
    intro x hx
    exact (bits_length_le_value x).trans (List.mem_range.mp hx).le)
lemma width_rangeState (k : ℕ) : width (a:=.prod .nat (.list .nat)) (k,(List.range k).reverse)≤4*(k+1)^2 := by
  rw [width_pair (a:=.nat) (b:=.list .nat),width_nat,width_list_reverse (a:=.nat)]
  have h := width_range k
  have h' := bits_length_le_value k
  nlinarith
lemma controlled_rangeStep : Controlled rangeStepCode := by unfold rangeStepCode; repeat first
                                                                                    | assumption
                                                                                    | exact controlled_atomic _ trivial
                                                                                    | apply controlled_compose
                                                                                    | apply controlled_both
                                                                                    | apply controlled_branch
lemma polySafe_rangeCode : PolySafe rangeCode (fun S k => k≤S) := by
  let g : SizePolynomial := .mul (.constant 10) (.mul (.add .input (.constant 1)) (.add .input (.constant 1)))
  have hg (S : ℕ) : g.eval S=10*(S+1)^2 := by simp [g,SizePolynomial.eval,pow_two]
  let R : ℕ → Value (.prod .nat (.prod .nat (.list .nat))) → Prop := fun S x => x.1≤S ∧ x.2=(0,[])
  have hi : PolySafe (iterateNat rangeStepCode) R := by
    refine polySafe_iterateNat rangeStepCode R (fun S z => width z≤g.eval S)
      (polySafe_of_controlled _ controlled_rangeStep _ g (by intros; assumption)) g ?_ ?_ ?_
    · intro S k z hx
      dsimp [R] at hx
      rcases hx with ⟨hk,rfl⟩
      rw [hg]
      change k+1≤10*(S+1)^2
      exact (Nat.add_le_add_right hk 1).trans (by nlinarith)
    · intro n O S k z hx j hj y hy
      dsimp [R] at hx
      rcases hx with ⟨hk,rfl⟩
      rw [iterateM_total (run O rangeStepCode) rangeStep (fun _ => rfl),rangeStep_iterate] at hy
      cases hy
      apply (width_rangeState j).trans
      rw [hg]
      have hjk : Nat.le j S := hj.trans hk
      exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right hjk 1) 2)).trans
        (Nat.mul_le_mul_right _ (by decide : 4≤10))
    · intro n O S k z hx j hj y hy
      dsimp [R] at hx
      rcases hx with ⟨hk,rfl⟩
      rw [iterateM_total (run O rangeStepCode) rangeStep (fun _ => rfl),rangeStep_iterate] at hy
      cases hy
      apply (width_rangeState j).trans
      rw [hg]
      have hjk : Nat.le j S := hj.le.trans hk
      exact (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (Nat.add_le_add_right hjk 1) 2)).trans
        (Nat.mul_le_mul_right _ (by decide : 4≤10))
  unfold rangeCode
  apply polySafe_compose _ _ _ R
    (polySafe_of_controlled _ (by repeat first
                                    | assumption
                                    | exact controlled_atomic _ trivial
                                    | apply controlled_compose
                                    | apply controlled_both
                                    | apply controlled_branch) _ .input (by
      intro S k hk
      exact (bits_length_le_value k).trans hk))
    (polySafe_post _ _ R hi (controlled_compose _ _ (by repeat first
                                                          | assumption
                                                          | exact controlled_atomic _ trivial
                                                          | apply controlled_compose
                                                          | apply controlled_both
                                                          | apply controlled_branch) controlled_listReverse))
  intro n O S x hx y hy
  cases hy
  exact ⟨hx,rfl⟩
lemma controlled_wordRange : Controlled (wordLength >>> rangeCode) := by
  apply polySafe_controlled
  apply polySafe_compose _ _ _ (fun S k => k≤S)
    (polySafe_of_controlled _ controlled_wordLength _ .input (by intros; assumption)) polySafe_rangeCode
  intro n O S x hx y hy
  rw [run_wordLength] at hy
  cases hy
  exact hx

lemma run_filterStep_partial {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression (.prod a b) .bool) (x : Value a) (ys : List (Value a)) (z : Value b) :
    run O (filterStep p) (x,(ys,z))=(run O p (x,z)).map (fun t => ((if t then x::ys else ys),z)) := by
  simp only [filterStep,run_both,run_applyIf,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some]
  cases he : run O p (x,z) with
  | none => rfl
  | some t => cases t <;> rfl
lemma fold_filterStep_bound {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (p : Expression (.prod a b) .bool) (xs ys : List (Value a)) (z : Value b)
    (v : Value (.prod (.list a) b)) (hv : foldValue (run O (filterStep p)) xs (ys,z)=some v) :
    width (a:=.list a) v.1≤width (a:=.list a) xs+width (a:=.list a) ys ∧ v.2=z := by
  induction xs generalizing ys with
  | nil => cases hv; simp
  | cons x xs ih =>
    rw [foldValue,run_filterStep_partial] at hv
    cases he : run O p (x,z) with
    | none => simp [he] at hv
    | some t =>
      simp only [he,Option.map_some,Option.bind_some] at hv
      cases t with
      | false =>
        have hh := ih ys hv
        rw [width_cons (a:=a)]
        exact ⟨by omega,hh.2⟩
      | true =>
        have hh := ih (x::ys) hv
        rw [width_cons (a:=a)] at hh ⊢
        exact ⟨by omega,hh.2⟩
lemma controlled_filterStep {a b : DataType} (p : Expression (.prod a b) .bool) (hp : Controlled p) :
    Controlled (filterStep p) := by unfold filterStep; repeat first
                                                         | assumption
                                                         | exact controlled_atomic _ trivial
                                                         | apply controlled_compose
                                                         | apply controlled_both
                                                         | apply controlled_branch
lemma controlled_filterFold {a b : DataType} (p : Expression (.prod a b) .bool) (hp : Controlled p) :
    Controlled (.fold (filterStep p)) := by
  apply controlled_fold _ (controlled_filterStep p hp) (.mul (.constant 3) .input)
  intro n O xs z pre post he y hy
  obtain ⟨ys,ctx⟩ := z
  have hh := fold_filterStep_bound O p pre ys ctx y hy
  have hpre : width (a:=.list a) pre≤width (a:=.list a) xs := by rw [he,width_list_append]; omega
  obtain ⟨out,outctx⟩ := y
  dsimp only [Prod.fst,Prod.snd] at hh
  rw [width_pair (a:=.list a) (b:=b),width_pair (a:=.list a) (b:=.prod (.list a) b),
    width_pair (a:=.list a) (b:=b),hh.2]
  dsimp [SizePolynomial.eval]
  omega
lemma controlled_filterWith {a b : DataType} (p : Expression (.prod a b) .bool) (hp : Controlled p) :
    Controlled (filterWith p) := by
  unfold filterWith
  have hf := controlled_filterFold p hp
  have hr := controlled_listReverse (a:=a)
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch

open scoped Classical
noncomputable def stateEncode {n : ℕ} (S : Set (Fin n⊕Fin n)) : Value StateData :=
  (List.ofFn (fun i => decide (Sum.inl i∈S)),List.ofFn (fun i => decide (Sum.inr i∈S)))
@[simp] lemma stateEncode_left_length {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    (stateEncode S).1.length=n := List.length_ofFn
@[simp] lemma stateEncode_right_length {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    (stateEncode S).2.length=n := List.length_ofFn
@[simp] lemma stateEncode_repr {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    representedState n (stateEncode S)=S := by
  ext i
  cases i <;> simp [representedState,stateEncode,wordSet]
lemma stateEncode_get_left {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n) :
    (stateEncode S).1[i.val]?.getD false=decide (Sum.inl i∈S) := by simp [stateEncode]
lemma stateEncode_get_right {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n) :
    (stateEncode S).2[i.val]?.getD false=decide (Sum.inr i∈S) := by simp [stateEncode]

namespace Expression

def boolXor : Expression (.prod .bool .bool) .bool := branch ident boolNot
lemma run_boolXor {n : ℕ} (O : IndependenceOracle n) (a b : Bool) :
    run O boolXor (a,b)=some (xor a b) := by cases a <;> cases b <;> rfl

def singleAt : Expression (.prod .nat StateData) .bool :=
  both (both (snd >>> fst) fst >>> wordGet) (both (snd >>> snd) fst >>> wordGet) >>> boolXor
def fullAt : Expression (.prod .nat StateData) .bool :=
  both (both (snd >>> fst) fst >>> wordGet) (both (snd >>> snd) fst >>> wordGet) >>> boolAnd
def emptyAt : Expression (.prod .nat StateData) .bool :=
  both (both (snd >>> fst) fst >>> wordGet) (both (snd >>> snd) fst >>> wordGet) >>> boolOr >>> boolNot

def singleValue (i : ℕ) (S : Word×Word) : Bool := xor (S.1[i]?.getD false) (S.2[i]?.getD false)
def fullValue (i : ℕ) (S : Word×Word) : Bool := (S.1[i]?.getD false) && (S.2[i]?.getD false)
def emptyValue (i : ℕ) (S : Word×Word) : Bool := !(S.1[i]?.getD false || S.2[i]?.getD false)
lemma run_singleAt {n : ℕ} (O : IndependenceOracle n) (i : ℕ) (S : Word×Word) :
    run O singleAt (i,S)=some (singleValue i S) := by
  simp only [singleAt,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_wordGet,run_wordGet]
  exact run_boolXor O _ _
lemma run_fullAt {n : ℕ} (O : IndependenceOracle n) (i : ℕ) (S : Word×Word) :
    run O fullAt (i,S)=some (fullValue i S) := by
  simp only [fullAt,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_wordGet,run_wordGet]
  exact run_boolAnd O _ _
lemma run_emptyAt {n : ℕ} (O : IndependenceOracle n) (i : ℕ) (S : Word×Word) :
    run O emptyAt (i,S)=some (emptyValue i S) := by
  simp only [emptyAt,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_wordGet,run_wordGet]
  change ((run O boolOr _).bind (run O boolNot))=_
  rw [run_boolOr]; exact run_boolNot O _

def plainValue (S : Word×Word) : Bool := ((List.range S.1.length).map (fun i => singleValue i S)).all id
def plainCode : Expression StateData .bool :=
  both (fst >>> wordLength >>> rangeCode) ident >>> mapWith singleAt >>> listAll
lemma run_plainCode {n : ℕ} (O : IndependenceOracle n) (S : Word×Word) :
    run O plainCode S=some (plainValue S) := by
  simp only [plainCode,run_compose,run_both,run_fst,run_ident,Option.bind_some,Option.map_some]
  rw [run_wordLength,Option.bind_some,run_rangeCode]
  change ((run O (mapWith singleAt) (List.range S.1.length,S)).bind (run O listAll))=_
  rw [run_mapWith O singleAt singleValue (run_singleAt O)]
  exact run_listAll O _
end Expression

lemma singleValue_source {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n) :
    Expression.singleValue i.val (stateEncode S)=decide (PairSingle (slotPair i) S) := by
  rw [Expression.singleValue,stateEncode_get_left,stateEncode_get_right]
  unfold PairSingle slotPair
  by_cases ha : Sum.inl i∈S <;> by_cases hb : Sum.inr i∈S <;> simp [ha,hb]
lemma fullValue_source {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n) :
    Expression.fullValue i.val (stateEncode S)=decide (PairFull (slotPair i) S) := by
  rw [Expression.fullValue,stateEncode_get_left,stateEncode_get_right]
  unfold PairFull slotPair
  by_cases ha : Sum.inl i∈S <;> by_cases hb : Sum.inr i∈S <;> simp [ha,hb]
lemma emptyValue_source {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n) :
    Expression.emptyValue i.val (stateEncode S)=decide (PairEmpty (slotPair i) S) := by
  rw [Expression.emptyValue,stateEncode_get_left,stateEncode_get_right]
  unfold PairEmpty slotPair
  by_cases ha : Sum.inl i∈S <;> by_cases hb : Sum.inr i∈S <;> simp [ha,hb]

lemma plainValue_source {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    Expression.plainValue (stateEncode S)=decide (PlainState (pairedSlots n) S) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Expression.plainValue,List.all_map,List.all_eq_true,Function.comp_apply,id_eq,
    stateEncode_left_length,List.mem_range,decide_eq_true_eq]
  constructor
  · intro h p hp
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hp
    have hh := h i.val i.isLt
    rw [singleValue_source] at hh
    exact of_decide_eq_true hh
  · intro h i hi
    rw [singleValue_source S ⟨i,hi⟩]
    exact decide_eq_true (h _ (by simp [pairedSlots]))

lemma plainCode_source {n : ℕ} (O : IndependenceOracle n) (S : Set (Fin n⊕Fin n)) :
    run O Expression.plainCode (stateEncode S)=some (decide (PlainState (pairedSlots n) S)) := by
  rw [Expression.run_plainCode,plainValue_source]

abbrev DefectInput := DataType.prod Expression.NN StateData
namespace Expression

def defectAt : Expression (.prod .nat DefectInput) .bool :=
  applyIf (both fst (snd >>> fst >>> fst) >>> natEqual)
    (applyIf (both fst (snd >>> fst >>> snd) >>> natEqual)
      (both fst (snd >>> snd) >>> singleAt) (both fst (snd >>> snd) >>> fullAt))
    (both fst (snd >>> snd) >>> emptyAt)
def defectAtValue (i : ℕ) (p : (ℕ×ℕ)×(Word×Word)) : Bool :=
  if i=p.1.1 then emptyValue i p.2 else if i=p.1.2 then fullValue i p.2 else singleValue i p.2
lemma run_defectAt {n : ℕ} (O : IndependenceOracle n) (i p r : ℕ) (S : Word×Word) :
    run O defectAt (i,((p,r),S))=some (defectAtValue i ((p,r),S)) := by
  simp only [defectAt,run_applyIf,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_natEqual]
  by_cases hi : i=p
  · subst i; simp only [decide_true,Option.bind_some,ite_true]; simpa only [defectAtValue,ite_true] using run_emptyAt O p S
  · simp only [hi,decide_false,Option.bind_some,Bool.false_eq_true,ite_false]
    rw [run_natEqual]
    by_cases hr : i=r
    · subst i; simp only [decide_true,Option.bind_some,ite_true]
      simpa only [defectAtValue,hi,ite_false,ite_true] using run_fullAt O r S
    · simp only [hr,decide_false,Option.bind_some,Bool.false_eq_true,ite_false]
      simpa only [defectAtValue,hi,hr,ite_false] using run_singleAt O i S

def defectValue (p r : ℕ) (S : Word×Word) : Bool :=
  decide (p≠r) && ((List.range S.1.length).map (fun i => defectAtValue i ((p,r),S))).all id
def defectCode : Expression DefectInput .bool :=
  both (fst >>> natEqual >>> boolNot)
    (both (snd >>> fst >>> wordLength >>> rangeCode) ident >>> mapWith defectAt >>> listAll) >>> boolAnd
lemma run_defectCode {n : ℕ} (O : IndependenceOracle n) (p r : ℕ) (S : Word×Word) :
    run O defectCode ((p,r),S)=some (defectValue p r S) := by
  simp only [defectCode,run_compose,run_both,run_fst,run_snd,run_ident,Option.bind_some,Option.map_some]
  rw [run_natEqual,run_wordLength]
  simp only [Option.bind_some]
  rw [run_rangeCode]
  simp only [Option.bind_some,run_boolNot,run_compose]
  rw [run_mapWith O defectAt defectAtValue (by intro i v; rcases v with ⟨⟨p,r⟩,S⟩; exact run_defectAt O i p r S)]
  simp only [Option.bind_some,run_listAll,Option.map_some]
  rw [run_boolAnd]
  congr 1
  simp only [defectValue,decide_not]
end Expression

lemma slotPair_inj {α : Type*} (i j : α) : slotPair i=slotPair j ↔ i=j := by simp [slotPair]
lemma slotPair_mem {n : ℕ} (i : Fin n) : slotPair i∈pairedSlots n := by simp [pairedSlots]
lemma defect_paired_iff {n : ℕ} (p r : Fin n) (S : Set (Fin n⊕Fin n)) :
    DefectState (pairedSlots n) (slotPair p) (slotPair r) S ↔
      p≠r ∧ PairEmpty (slotPair p) S ∧ PairFull (slotPair r) S ∧
      ∀ i, i≠p → i≠r → PairSingle (slotPair i) S := by
  constructor
  · intro h
    refine ⟨fun hp => h.2.2.1 (congrArg slotPair hp),h.2.2.2.1,h.2.2.2.2.1,?_⟩
    intro i hip hir
    exact h.2.2.2.2.2 (slotPair i) (slotPair_mem i) (fun he => hip ((slotPair_inj i p).mp he)) (fun he => hir ((slotPair_inj i r).mp he))
  · rintro ⟨hpr,hp,hr,h⟩
    refine ⟨slotPair_mem p,slotPair_mem r,fun he => hpr ((slotPair_inj p r).mp he),hp,hr,?_⟩
    intro t ht htp htr
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ht
    exact h i (fun he => htp (congrArg slotPair he)) (fun he => htr (congrArg slotPair he))

lemma defectValue_source {n : ℕ} (S : Set (Fin n⊕Fin n)) (p r : Fin n) :
    Expression.defectValue p.val r.val (stateEncode S)=
      decide (DefectState (pairedSlots n) (slotPair p) (slotPair r) S) := by
  apply Bool.eq_iff_iff.mpr
  simp only [Expression.defectValue,Bool.and_eq_true,decide_eq_true_eq,List.all_map,List.all_eq_true,
    Function.comp_apply,id_eq,stateEncode_left_length,List.mem_range]
  rw [defect_paired_iff]
  constructor
  · rintro ⟨hne,h⟩
    have hpr : p≠r := fun he => hne (congrArg Fin.val he)
    refine ⟨hpr,?_,?_,?_⟩
    · have hh := h p.val p.isLt
      simpa only [Expression.defectAtValue,ite_true,emptyValue_source,decide_eq_true_eq] using hh
    · have hh := h r.val r.isLt
      have hrp : r.val≠p.val := Ne.symm hne
      simpa only [Expression.defectAtValue,hrp,ite_false,ite_true,fullValue_source,decide_eq_true_eq] using hh
    · intro i hip hir
      have hh := h i.val i.isLt
      have hip' : i.val≠p.val := fun he => hip (Fin.ext he)
      have hir' : i.val≠r.val := fun he => hir (Fin.ext he)
      simpa only [Expression.defectAtValue,hip',hir',ite_false,singleValue_source,decide_eq_true_eq] using hh
  · rintro ⟨hpr,hp,hr,h⟩
    refine ⟨fun he => hpr (Fin.ext he),?_⟩
    intro i hi
    let j : Fin n := ⟨i,hi⟩
    change Expression.defectAtValue j.val ((p.val,r.val),stateEncode S)=true
    by_cases hjp : j=p
    · subst p
      simpa only [Expression.defectAtValue,ite_true,emptyValue_source,decide_eq_true_eq] using hp
    · by_cases hjr : j=r
      · subst r
        have hne : j.val≠p.val := fun he => hjp (Fin.ext he)
        simpa only [Expression.defectAtValue,hne,ite_false,ite_true,fullValue_source,decide_eq_true_eq] using hr
      · have hip : j.val≠p.val := fun he => hjp (Fin.ext he)
        have hir : j.val≠r.val := fun he => hjr (Fin.ext he)
        simpa only [Expression.defectAtValue,hip,hir,ite_false,singleValue_source,decide_eq_true_eq] using h j hjp hjr

lemma defectCode_source {n : ℕ} (O : IndependenceOracle n) (S : Set (Fin n⊕Fin n)) (p r : Fin n) :
    run O Expression.defectCode ((p.val,r.val),stateEncode S)=
      some (decide (DefectState (pairedSlots n) (slotPair p) (slotPair r) S)) := by
  rw [Expression.run_defectCode,defectValue_source]

abbrev SampleData := DataType.list StateData
abbrev HistoryData := DataType.list SampleData
namespace Expression

def countWith {a b} (p : Expression (.prod a b) .bool) : Expression (.prod (.list a) b) .nat :=
  filterWith p >>> listLength
lemma run_countWith {n : ℕ} (O : IndependenceOracle n) {a b} (p : Expression (.prod a b) .bool)
    (f : Value a → Value b → Bool) (hp : ∀ x z,run O p (x,z)=some (f x z))
    (xs : List (Value a)) (z : Value b) :
    run O (countWith p) (xs,z)=some (xs.countP (fun x => f x z)) := by
  rw [countWith,run_compose,run_filterWith O p f hp,Option.bind_some,run_listLength]
  simp only [List.countP_eq_length_filter]

def countPlainCode : Expression SampleData .nat :=
  both ident (constant (b:=.unit) ()) >>> countWith (fst >>> plainCode)
def countDefectCode : Expression (.prod SampleData NN) .nat := countWith (swap >>> defectCode)
def countPlainValue (xs : List (Word×Word)) : ℕ := xs.countP plainValue
def countDefectValue (xs : List (Word×Word)) (p r : ℕ) : ℕ := xs.countP (fun S => defectValue p r S)
lemma run_countPlainCode {n : ℕ} (O : IndependenceOracle n) (xs : List (Word×Word)) :
    run O countPlainCode xs=some (countPlainValue xs) := by
  change run O (countWith (fst (b:=.unit) >>> plainCode)) (xs,())=_
  exact run_countWith (a:=StateData) (b:=.unit) O _ (fun x (_ : Unit) => plainValue x) (fun x _ => run_plainCode O x) xs ()
lemma run_countDefectCode {n : ℕ} (O : IndependenceOracle n) (xs : List (Word×Word)) (p r : ℕ) :
    run O countDefectCode (xs,(p,r))=some (countDefectValue xs p r) := by
  exact run_countWith (a:=StateData) (b:=NN) O _ (fun S u => defectValue u.1 u.2 S)
    (fun S u => run_defectCode O u.1 u.2 S) xs (p,r)

def learningRatioCode : Expression (.prod SampleData NN) NN :=
  both (fst >>> countPlainCode) countDefectCode >>> normalizeRat
def learningRatio (xs : List (Word×Word)) (p r : ℕ) : ℚ := (countPlainValue xs:ℚ)/countDefectValue xs p r
lemma learningRatio_nonneg (xs : List (Word×Word)) (p r : ℕ) : 0≤learningRatio xs p r := by
  unfold learningRatio; positivity
lemma run_learningRatio {n : ℕ} (O : IndependenceOracle n) (xs : List (Word×Word)) (p r : ℕ) :
    run O learningRatioCode (xs,(p,r))=some (rationalPair (learningRatio xs p r)) := by
  simp only [learningRatioCode,run_compose,run_both,run_fst,Option.bind_some]
  rw [run_countPlainCode,run_countDefectCode]
  exact run_normalizeRat_pair O _ _

def weightStep : Expression (.prod SampleData (.prod NN NN)) (.prod NN NN) :=
  both (snd >>> fst)
    (applyIf (snd >>> fst >>> natEqual)
      (both (snd >>> snd) (both fst (snd >>> fst) >>> learningRatioCode) >>> ratMul)
      (snd >>> snd))
def weightUpdate (p r : ℕ) (xs : List (Word×Word)) (q : ℚ) : ℚ :=
  if p=r then q else q*learningRatio xs p r
lemma weightUpdate_nonneg (p r : ℕ) (xs : List (Word×Word)) (q : ℚ) (hq : 0≤q) :
    0≤weightUpdate p r xs q := by
  unfold weightUpdate
  split_ifs
  · exact hq
  · exact mul_nonneg hq (learningRatio_nonneg xs p r)
lemma run_weightStep {n : ℕ} (O : IndependenceOracle n) (p r : ℕ) (xs : List (Word×Word)) (q : ℚ) (hq : 0≤q) :
    run O weightStep (xs,((p,r),rationalPair q))=some ((p,r),rationalPair (weightUpdate p r xs q)) := by
  simp only [weightStep,run_both,run_compose,run_fst,run_snd,Option.bind_some,run_applyIf]
  rw [run_natEqual]
  by_cases hpr : p=r
  · subst p; simp only [decide_true,Option.bind_some,ite_true,Option.map_some,weightUpdate]
  · simp only [hpr,decide_false,Option.bind_some,Option.map_some,Bool.false_eq_true,ite_false]
    rw [run_learningRatio]
    simp only [Option.bind_some,Option.map_some]
    rw [run_ratMul O q _ hq (learningRatio_nonneg xs p r)]
    simp only [Option.map_some,weightUpdate,hpr,ite_false]

def historyWeightValue (p r : ℕ) (h : List (List (Word×Word))) : ℚ :=
  h.foldl (fun q xs => weightUpdate p r xs q) 4
def historyWeightCode : Expression (.prod HistoryData NN) NN :=
  both fst (both snd (constant (b:=NN) (4,1))) >>> fold weightStep >>> snd
lemma fold_weightStep {n : ℕ} (O : IndependenceOracle n) (p r : ℕ) (h : List (List (Word×Word)))
    (q : ℚ) (hq : 0≤q) :
    foldValue (run O weightStep) h ((p,r),rationalPair q)=some
      ((p,r),rationalPair (h.foldl (fun q xs => weightUpdate p r xs q) q)) := by
  induction h generalizing q with
  | nil => rfl
  | cons xs h ih =>
    rw [foldValue,run_weightStep O p r xs q hq,Option.bind_some]
    exact ih _ (weightUpdate_nonneg p r xs q hq)
lemma run_historyWeightCode {n : ℕ} (O : IndependenceOracle n) (p r : ℕ) (h : List (List (Word×Word))) :
    run O historyWeightCode (h,(p,r))=some (rationalPair (historyWeightValue p r h)) := by
  change ((foldValue (run O weightStep) h ((p,r),rationalPair 4)).bind fun z => some z.2)=_
  rw [fold_weightStep O p r h 4 (by norm_num)]
  rfl
end Expression

noncomputable def sampleEncode {n : ℕ} (xs : List (Set (Fin n⊕Fin n))) : Value SampleData := xs.map stateEncode
noncomputable def historyEncode {n : ℕ} (h : List (List (Set (Fin n⊕Fin n)))) : Value HistoryData := h.map sampleEncode
lemma countPlainValue_source {n : ℕ} (xs : List (Set (Fin n⊕Fin n))) :
    Expression.countPlainValue (sampleEncode xs)=xs.countP (fun S => decide (PlainState (pairedSlots n) S)) := by
  simp only [Expression.countPlainValue,sampleEncode,List.countP_map,plainValue_source,Function.comp_def]
lemma countDefectValue_source {n : ℕ} (xs : List (Set (Fin n⊕Fin n))) (p r : Fin n) :
    Expression.countDefectValue (sampleEncode xs) p.val r.val=
      xs.countP (fun S => decide (DefectState (pairedSlots n) (slotPair p) (slotPair r) S)) := by
  simp only [Expression.countDefectValue,sampleEncode,List.countP_map,defectValue_source,Function.comp_def]

lemma weightUpdate_source {n : ℕ} (xs : List (Set (Fin n⊕Fin n))) (p r : Fin n)
    (w : ((Fin n⊕Fin n)×(Fin n⊕Fin n)) → ((Fin n⊕Fin n)×(Fin n⊕Fin n)) → ℚ) :
    Expression.weightUpdate p.val r.val (sampleEncode xs) (w (slotPair p) (slotPair r))=
      rationalLearn (pairedSlots n) w xs (slotPair p) (slotPair r) := by
  unfold Expression.weightUpdate rationalLearn
  by_cases hpr : p=r
  · subst p; simp
  · have hv : p.val≠r.val := fun he => hpr (Fin.ext he)
    have hs : slotPair p≠slotPair r := fun he => hpr ((slotPair_inj p r).mp he)
    rw [if_neg hv,if_pos ⟨slotPair_mem p,slotPair_mem r,hs⟩,rationalTypeRatio]
    rw [Expression.learningRatio,countPlainValue_source,countDefectValue_source]

lemma historyWeight_source {n : ℕ} (h : List (List (Set (Fin n⊕Fin n)))) (p r : Fin n) :
    Expression.historyWeightValue p.val r.val (historyEncode h)=
      rationalHistory (pairedSlots n) id h (slotPair p) (slotPair r) := by
  have hf : ∀ (l : List (List (Set (Fin n⊕Fin n))))
      (w : ((Fin n⊕Fin n)×(Fin n⊕Fin n)) → ((Fin n⊕Fin n)×(Fin n⊕Fin n)) → ℚ),
      (historyEncode l).foldl (fun q xs => Expression.weightUpdate p.val r.val xs q) (w (slotPair p) (slotPair r))=
        (l.foldl (fun w xs => rationalLearn (pairedSlots n) w xs) w) (slotPair p) (slotPair r) := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons xs l ih =>
      intro w
      change (historyEncode l).foldl _ (Expression.weightUpdate p.val r.val (sampleEncode xs) (w (slotPair p) (slotPair r)))=_
      rw [weightUpdate_source]
      exact ih _
  exact hf h (fun _ _ => 4)

lemma historyWeightCode_source {n : ℕ} (O : IndependenceOracle n)
    (h : List (List (Set (Fin n⊕Fin n)))) (p r : Fin n) :
    run O Expression.historyWeightCode (historyEncode h,(p.val,r.val))=
      some (rationalPair (rationalHistory (pairedSlots n) id h (slotPair p) (slotPair r))) := by
  rw [Expression.run_historyWeightCode,historyWeight_source]

namespace Expression

def listAppend {a} : Expression (.prod (.list a) (.list a)) (.list a) :=
  onLeft listReverse >>> fold cons
lemma run_listAppend {n : ℕ} (O : IndependenceOracle n) {a} (xs ys : List (Value a)) :
    run O listAppend (xs,ys)=some (xs++ys) := by
  have hf : ∀ (us vs : List (Value a)),foldValue (run O cons) us vs=some (us.reverse++vs) := by
    intro us
    induction us with
    | nil => intro vs; rfl
    | cons u us ih => intro vs; simpa [foldValue,run,List.reverse_cons,List.append_assoc] using ih (u::vs)
  simp only [listAppend,onLeft,run_compose,run_both,run_fst,run_snd,Option.bind_some]
  rw [run_listReverse]
  simp only [Option.bind_some,Option.map_some]
  change foldValue (run O cons) xs.reverse ys=_
  rw [hf,List.reverse_reverse]

def productStep {a b} : Expression (.prod a (.prod (.list (.prod a b)) (.list b)))
    (.prod (.list (.prod a b)) (.list b)) :=
  both (both (snd >>> fst) (both (snd >>> snd) fst >>> mapWith swap) >>> listAppend) (snd >>> snd)
def productCode {a b} : Expression (.prod (.list a) (.list b)) (.list (.prod a b)) :=
  both fst (both (constant []) snd) >>> fold productStep >>> fst
lemma run_productStep {n : ℕ} (O : IndependenceOracle n) {a b}
    (x : Value a) (zs : List (Value a × Value b)) (ys : List (Value b)) :
    run O productStep (x,(zs,ys))=some (zs++ys.map (fun y => (x,y)),ys) := by
  simp only [productStep,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_mapWith O swap (fun y x => (x,y)) (fun _ _ => rfl)]
  simp only [Option.map_some,Option.bind_some]
  rw [run_listAppend]
  rfl
lemma run_productCode {n : ℕ} (O : IndependenceOracle n) {a b}
    (xs : List (Value a)) (ys : List (Value b)) :
    run O productCode (xs,ys)=some ((xs ×ˢ ys)) := by
  have hf : ∀ (us : List (Value a)) (acc : List (Value a × Value b)),
      foldValue (run O productStep) us (acc,ys)=some (acc++(us ×ˢ ys),ys) := by
    intro us
    induction us with
    | nil => intro acc; simp [foldValue]
    | cons u us ih =>
      intro acc
      rw [foldValue,run_productStep,Option.bind_some,ih]
      simp [List.product_cons,List.append_assoc]
  change ((foldValue (run O productStep) xs ([],ys)).bind fun z => some z.1)=_
  rw [hf]
  rfl

def indexPairs : Expression .nat (.list NN) := both rangeCode rangeCode >>> productCode
lemma run_indexPairs {n : ℕ} (O : IndependenceOracle n) (k : ℕ) :
    run O indexPairs k=some ((List.range k) ×ˢ (List.range k)) := by
  simp only [indexPairs,run_compose,run_both]
  rw [run_rangeCode]
  simp only [Option.bind_some,Option.map_some]
  exact run_productCode O _ _
end Expression

open Expression
lemma controlled_listAppend {a : DataType} : Controlled (listAppend (a:=a)) := by
  unfold listAppend
  apply controlled_compose
  · exact controlled_onLeft _ controlled_listReverse
  · apply controlled_fold (Expression.cons (a:=a)) (controlled_atomic _ trivial) (.mul (.constant 2) .input)
    intro n O xs z pre post he y hy
    have hh := foldValue_eq_foldl (run O (cons (a:=a))) (fun z x => x::z) (fun _ _ => rfl) pre z
    rw [hh] at hy
    cases hy
    rw [List.foldl_flip_cons_eq_append',width_list_append,width_list_reverse]
    have hp : width (a:=.list a) pre≤width (a:=.list a) xs := by rw [he,width_list_append]; omega
    rw [width_pair (a:=.list a) (b:=.list a)]
    dsimp [SizePolynomial.eval]
    omega
lemma width_list_map_pair {a b : DataType} (x : Value a) (ys : List (Value b)) :
    width (a:=.list (.prod a b)) (ys.map (fun y => (x,y)))≤
      4*(width x+1)*(width (a:=.list b) ys+1) := by
  have he : width (a:=.list (.prod a b)) (ys.map (fun y => (x,y)))=
      (4*width x+2)*ys.length+width (a:=.list b) ys := by
    induction ys with
    | nil => rfl
    | cons y ys ih =>
      simp only [List.map_cons,width_cons (a:=.prod a b),width_pair (a:=a) (b:=b),ih,
        List.length_cons,width_cons (a:=b)]
      ring
  rw [he]
  have hl := list_length_le_width ys
  nlinarith
lemma width_list_product {a b : DataType} (xs : List (Value a)) (ys : List (Value b)) :
    width (a:=.list (.prod a b)) (xs ×ˢ ys)≤
      8*(width (a:=.list a) xs+1)*(width (a:=.list b) ys+1) := by
  have hh : width (a:=.list (.prod a b)) (xs ×ˢ ys)≤
      4*width (a:=.list a) xs*(width (a:=.list b) ys+1) := by
    induction xs with
    | nil => simp only [List.nil_product,width_nil (a:=.prod a b)]; omega
    | cons x xs ih =>
      rw [List.product_cons,width_list_append (a:=.prod a b)]
      have hx := width_list_map_pair x ys
      rw [width_cons (a:=a)]
      nlinarith
  nlinarith
lemma controlled_productStep {a b : DataType} : Controlled (productStep (a:=a) (b:=b)) := by
  have hm := controlled_mapWith (Expression.swap (a:=b) (b:=a)) controlled_swap
  have ha := controlled_listAppend (a:=.prod a b)
  unfold productStep
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma fold_productStep {n : ℕ} (O : IndependenceOracle n) {a b : DataType}
    (xs : List (Value a)) (zs : List (Value a×Value b)) (ys : List (Value b)) :
    foldValue (run O (productStep (a:=a) (b:=b))) xs (zs,ys)=some (zs++(xs ×ˢ ys),ys) := by
  induction xs generalizing zs with
  | nil => simp [foldValue]
  | cons x xs ih =>
    rw [foldValue,run_productStep,Option.bind_some,ih]
    simp [List.product_cons,List.append_assoc]
lemma controlled_productCode {a b : DataType} : Controlled (productCode (a:=a) (b:=b)) := by
  unfold productCode
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · apply controlled_compose
    · apply controlled_fold productStep controlled_productStep
        (.mul (.constant 32) (.mul (.add .input (.constant 1)) (.add .input (.constant 1))))
      intro n O xs z pre post he y hy
      rcases z with ⟨zs,ys⟩
      rw [fold_productStep] at hy
      cases hy
      have hp : width (a:=.list a) pre≤width (a:=.list a) xs := by rw [he,width_list_append]; omega
      have hb := width_list_product pre ys
      rw [width_pair (a:=.list (.prod a b)) (b:=.list b),width_list_append,
        width_pair (a:=.list a) (b:=.prod (.list (.prod a b)) (.list b)),
        width_pair (a:=.list (.prod a b)) (b:=.list b)]
      dsimp [SizePolynomial.eval]
      nlinarith
    · repeat first
        | assumption
        | exact controlled_atomic _ trivial
        | apply controlled_compose
        | apply controlled_both
        | apply controlled_branch
lemma controlled_wordGet : Controlled wordGet := by
  have hg := controlled_getD (a:=.bool)
  unfold wordGet
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_wordNot : Controlled wordNot := by
  have hm := controlled_mapWith (c:=.unit) (fst >>> boolNot) (by
    apply controlled_compose; exact controlled_atomic _ trivial; exact controlled_boolNot)
  have hf := controlled_fromList
  unfold wordNot
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_wordCountStep : Controlled wordCountStep := by unfold wordCountStep; repeat first
                                                                                        | assumption
                                                                                        | exact controlled_atomic _ trivial
                                                                                        | apply controlled_compose
                                                                                        | apply controlled_both
                                                                                        | apply controlled_branch
lemma fold_wordCount_bound {n : ℕ} (O : IndependenceOracle n) (xs : List Bool) (z y : ℕ)
    (hy : foldValue (run O wordCountStep) xs z=some y) : y≤z+xs.length := by
  induction xs generalizing z with
  | nil => cases hy; simp
  | cons b xs ih =>
    cases b with
    | false => have hh := ih z hy; simp only [List.length_cons]; omega
    | true => have hh := ih (z+1) hy; simp only [List.length_cons]; omega
lemma controlled_wordCount : Controlled wordCount := by
  unfold wordCount
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · apply controlled_compose
    · repeat first
        | assumption
        | exact controlled_atomic _ trivial
        | apply controlled_compose
        | apply controlled_both
        | apply controlled_branch
    · apply controlled_fold wordCountStep controlled_wordCountStep (.mul (.constant 2) .input)
      intro n O xs z pre post he y hy
      have hh := bits_length_mono (fold_wordCount_bound O pre z y hy)
      have ha := bits_length_add z pre.length
      have hp : pre.length≤xs.length := by rw [he,List.length_append]; omega
      have hl := bits_length_le_value pre.length
      rw [width_nat,width_pair (a:=.list .bool) (b:=.nat),width_nat,width_list_bool]
      dsimp [SizePolynomial.eval]
      omega
lemma controlled_deficiency : Controlled deficiencyCode := by
  have hl := controlled_wordLength
  have hc := controlled_wordCount
  have hn := controlled_wordNot
  have hs := controlled_natSub
  unfold deficiencyCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch

open Expression
lemma controlled_normalizeRat : Controlled normalizeRat := by
  have hg := controlled_gcd
  unfold normalizeRat
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_ratCross : Controlled ratCross := by unfold ratCross; repeat first
                                                                         | assumption
                                                                         | exact controlled_atomic _ trivial
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
lemma controlled_ratAdd : Controlled ratAdd := by
  have hg := controlled_normalizeRat
  unfold ratAdd
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_ratMul : Controlled ratMul := by
  have hg := controlled_normalizeRat
  unfold ratMul
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_ratDiv : Controlled ratDiv := by
  have hg := controlled_normalizeRat
  unfold ratDiv
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
lemma controlled_ratLess : Controlled ratLess := by unfold ratLess; repeat first
                                                                      | assumption
                                                                      | exact controlled_atomic _ trivial
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
lemma controlled_ratMinOne : Controlled ratMinOne := by unfold ratMinOne; repeat first
                                                                            | assumption
                                                                            | exact controlled_atomic _ trivial
                                                                            | apply controlled_compose
                                                                            | apply controlled_both
                                                                            | apply controlled_branch

lemma iterateM_succ_last {A : Type*} (f : A → Option A) (k : ℕ) (x : A) :
    iterateM f (k+1) x=(iterateM f k x).bind f := by
  induction k generalizing x with
  | zero => simp [iterateM]
  | succ k ih =>
    simp only [iterateM,Option.bind_assoc]
    congr 1
    funext y
    exact ih y
open Expression
open scoped Classical
namespace Effect
lemma realizes_repeat_succ_last {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a}
    (p : Effect a a) (ea : A → Value a) (eb : B → Value a) (k : ℕ) (x : Value a)
    (t : DrawTree A) (f : A → DrawTree B)
    (hp : Realizes O (repeatCode p) ea (k,x) t)
    (hq : ∀ y,Realizes O p eb (ea y) (f y)) :
    Realizes O (repeatCode p) eb (k+1,x) (t.bind f) := by
  intro bank
  rw [run_repeat,iterateM_succ_last,←run_repeat,hp,Option.bind_some,bankEval_bind]
  cases ht : bankEval t bank with
  | mk out rest =>
    cases out with
    | none => rfl
    | some y => exact hq y rest
lemma law_repeat_succ_last {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a}
    (p : Effect a a) (ea : A → Value a) (eb : B → Value a) (k : ℕ) (x : Value a)
    (t : DrawTree A) (f : A → DrawTree B)
    (hp : RealizesLaw O (repeatCode p) ea (k,x) t)
    (hq : ∀ y,RealizesLaw O p eb (ea y) (f y)) :
    RealizesLaw O (repeatCode p) eb (k+1,x) (t.bind f) := by
  classical
  rcases hp with ⟨u,hu,hp⟩
  choose g hg hq using hq
  exact ⟨u.bind g,hu.bind hg,realizes_repeat_succ_last O p ea eb k x u g hp hq⟩

def phaseRepeat {A : Type*} (f : ℕ → A → DrawTree (Option A)) : ℕ → A → DrawTree (Option A)
  | 0,x => .leaf (some x)
  | k+1,x => (phaseRepeat f k x).optionBind (f (k+1))
lemma phaseRepeat_bind {A B : Type*} (f : ℕ → A → DrawTree (Option A)) (t : DrawTree B)
    (g : B → A) (k : ℕ) :
    (t.bind (fun x => phaseRepeat f (k+1) (g x)))=
      (t.bind (fun x => phaseRepeat f k (g x))).optionBind (f (k+1)) := by
  simp only [phaseRepeat,DrawTree.optionBind,DrawTree.bind_assoc]
lemma law_phaseRepeat {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a}
    (p : Effect a (Optional a)) (e : ℕ → A → Value a)
    (f : ℕ → A → DrawTree (Option A))
    (hp : ∀ j x,RealizesLaw O p (optionEncode (e (j+1))) (e j x) (f (j+1) x))
    (k : ℕ) (x : A) :
    RealizesLaw O (repeatCode (optionContinue p)) (optionEncode (e k))
      (k,optionEncode (e 0) (some x)) (phaseRepeat f k x) := by
  induction k with
  | zero => exact ⟨.leaf (some x),.leaf (some x),fun _ => rfl⟩
  | succ k ih =>
    apply law_repeat_succ_last O (optionContinue p) (optionEncode (e k)) _ k _ _ _ ih
    intro y
    exact law_optionContinue O p (e k) (e (k+1)) (f (k+1)) y (hp k)

def hitStepCode {a} (step : Effect a a) (test : Expression a .bool) : Effect (.prod a .bool) (.prod a .bool) :=
  choose snd (map (precompose fst step) (both ident test)) (pure ident)
def hitFinish {a} : Expression (.prod a .bool) (Optional a) :=
  applyIf snd (constant (optionalValue a none)) (both (constant true) fst)
def hittingCode {a} (step : Effect a a) (test : Expression a .bool) : Effect (.prod .nat a) (Optional a) :=
  precompose (both fst (both snd (constant false))) (map (repeatCode (hitStepCode step test)) hitFinish)

abbrev SearchState (X : Type*) (P : X → Prop) := X ⊕ FiniteChain.Inside P
noncomputable def searchStep {X : Type*} (step : X → DrawTree X) (P : X → Prop) :
    SearchState X P → DrawTree (SearchState X P)
  | .inl x => (step x).map (fun y => if hy : P y then .inr ⟨y,hy⟩ else .inl y)
  | .inr y => .leaf (.inr y)
def searchFinish {X : Type*} {P : X → Prop} : SearchState X P → Option (FiniteChain.Inside P)
  | .inl _ => none
  | .inr y => some y
def searchEncode {X : Type*} {P : X → Prop} {a} (e : X → Value a) : SearchState X P → Value (.prod a .bool)
  | .inl x => (e x,false)
  | .inr y => (e y.val,true)

lemma searchRepeat_done {X : Type*} (step : X → DrawTree X) (P : X → Prop) (k : ℕ) (y : FiniteChain.Inside P) :
    treeRepeat (searchStep step P) k (.inr y)=.leaf (.inr y) := by
  induction k with
  | zero => rfl
  | succ k ih => exact ih
lemma searchRepeat_finish {X : Type*} [Fintype X] (step : X → DrawTree X) (P : X → Prop) (k : ℕ) (x : X) :
    (treeRepeat (searchStep step P) k (.inl x)).map searchFinish=hittingTree step P k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    simp only [treeRepeat,searchStep,DrawTree.map_bind,DrawTree.bind_map,hittingTree]
    congr 1
    funext y
    by_cases hy : P y
    · rw [dif_pos hy,searchRepeat_done,dif_pos hy]; rfl
    · rw [dif_neg hy,ih,dif_neg hy]

lemma law_hitStep {n : ℕ} (O : IndependenceOracle n) {X : Type*} {a}
    (step : Effect a a) (test : Expression a .bool) (e : X → Value a)
    (f : X → DrawTree X) (P : X → Prop)
    (hs : ∀ x,RealizesLaw O step e (e x) (f x))
    (ht : ∀ x,run O test (e x)=some (decide (P x))) (u : SearchState X P) :
    RealizesLaw O (hitStepCode step test) (searchEncode e) (searchEncode e u) (searchStep f P u) := by
  unfold hitStepCode
  cases u with
  | inl x =>
    apply law_choose O _ _ _ _ _ _ false rfl
    change RealizesLaw O (map (precompose fst step) (both ident test)) _ _ _
    apply law_map O _ _ e _ _ _ _
    · exact law_precompose O fst step _ _ _ _ rfl (hs x)
    · intro y
      rw [run_both,run_ident,Option.bind_some,ht]
      by_cases hy : P y
      · simp only [hy,dif_pos,decide_true,Option.map_some]; rfl
      · simp only [hy,decide_false,Option.map_some]; rfl
  | inr y =>
    apply law_choose O _ _ _ _ _ _ true rfl
    change RealizesLaw O (pure ident) (searchEncode e) _ (.leaf (.inr y))
    exact (realizes_pure O ident (searchEncode e) _ (Sum.inr y) rfl).law

lemma law_hitting {n : ℕ} (O : IndependenceOracle n) {X : Type*} [Fintype X] {a}
    (step : Effect a a) (test : Expression a .bool) (e : X → Value a)
    (f : X → DrawTree X) (P : X → Prop)
    (hs : ∀ x,RealizesLaw O step e (e x) (f x))
    (ht : ∀ x,run O test (e x)=some (decide (P x))) (k : ℕ) (x : X) :
    RealizesLaw O (hittingCode step test) (optionEncode (fun y : FiniteChain.Inside P => e y.val))
      (k,e x) (hittingTree f P k x) := by
  unfold hittingCode
  apply law_precompose O _ _ _ _ (k,searchEncode e (.inl x : SearchState X P)) _ rfl
  rw [←searchRepeat_finish]
  apply law_map O _ _ (searchEncode e) _ _ _ searchFinish
  · exact law_repeat O _ _ _ (law_hitStep O step test e f P hs ht) k (.inl x)
  · intro u
    cases u <;> rfl
end Effect

open Expression
namespace Expression

def optionMapCode {a b} (p : Expression a b) : Expression (Optional a) (Optional b) :=
  applyIf fst (constant (optionalValue b none)) (both (constant true) (snd >>> p))
lemma run_optionMapCode {n : ℕ} (O : IndependenceOracle n) {a b} (p : Expression a b)
    (f : Value a → Value b) (hp : ∀ x,run O p x=some (f x)) (x : Option (Value a)) :
    run O (optionMapCode p) (optionalValue a x)=some (optionalValue b (x.map f)) := by
  cases x with
  | none => rfl
  | some x =>
    change ((run O p x).bind fun y => some (true,y))=_
    rw [hp]; rfl
end Expression
namespace Effect
lemma law_recode {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b c}
    (p : Effect a b) (q : Expression b c) (ea : A → Value b) (eb : A → Value c)
    (x : Value a) (t : DrawTree A) (hp : RealizesLaw O p ea x t)
    (hq : ∀ y,run O q (ea y)=some (eb y)) : RealizesLaw O (map p q) eb x t := by
  have hh := law_map O p q ea eb x t id hp hq
  simpa only [DrawTree.map,id_eq,DrawTree.bind_leaf] using hh

def withContext {a b c} (p : Effect (.prod c a) b) : Effect (.prod c a) (.prod c b) :=
  letIn p (pure (both (fst >>> fst) snd))
lemma law_withContext {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b c}
    (p : Effect (.prod c a) b) (e : A → Value b) (ctx : Value c) (x : Value a)
    (t : DrawTree A) (hp : RealizesLaw O p e (ctx,x) t) :
    RealizesLaw O (withContext p) (fun y => (ctx,e y)) (ctx,x) t := by
  unfold withContext
  rw [←DrawTree.bind_leaf t]
  apply law_letIn O p _ e _ _ t DrawTree.leaf hp
  intro y
  exact (realizes_pure O _ _ _ y rfl).law

lemma law_optionMap {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b c}
    (p : Effect a (Optional b)) (q : Expression b c) (ea : A → Value b) (eb : B → Value c)
    (x : Value a) (t : DrawTree (Option A)) (f : A → B)
    (hp : RealizesLaw O p (optionEncode ea) x t)
    (hq : ∀ y,run O q (ea y)=some (eb (f y))) :
    RealizesLaw O (map p (optionMapCode q)) (optionEncode eb) x (t.map (Option.map f)) := by
  apply law_map O p _ (optionEncode ea) (optionEncode eb) x t _ hp
  intro y
  cases y with
  | none => rfl
  | some y =>
    change ((run O q (ea y)).bind fun z => some (true,z))=_
    rw [hq]; rfl

lemma law_optionRecode {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b c}
    (p : Effect a (Optional b)) (q : Expression b c) (ea : A → Value b) (eb : A → Value c)
    (x : Value a) (t : DrawTree (Option A))
    (hp : RealizesLaw O p (optionEncode ea) x t)
    (hq : ∀ y,run O q (ea y)=some (eb y)) :
    RealizesLaw O (map p (optionMapCode q)) (optionEncode eb) x t := by
  apply law_recode O p _ (optionEncode ea) (optionEncode eb) x t hp
  intro y
  cases y with
  | none => rfl
  | some y =>
    change ((run O q (ea y)).bind fun z => some (true,z))=_
    rw [hq]; rfl
end Effect

open scoped Classical
namespace Expression

def defectPairsValue (S : Word×Word) : List (ℕ×ℕ) :=
  ((List.range S.1.length) ×ˢ (List.range S.1.length)).filter (fun pr => defectValue pr.1 pr.2 S)
def defectPairsCode : Expression StateData (.list NN) :=
  both (fst >>> wordLength >>> indexPairs) ident >>> filterWith defectCode
lemma run_defectPairsCode {n : ℕ} (O : IndependenceOracle n) (S : Word×Word) :
    run O defectPairsCode S=some (defectPairsValue S) := by
  simp only [defectPairsCode,run_compose,run_both,run_fst,run_ident,Option.bind_some]
  rw [run_wordLength,Option.bind_some,run_indexPairs]
  simp only [Option.bind_some,Option.map_some]
  exact run_filterWith (a:=NN) (b:=StateData) O defectCode (fun pr S => defectValue pr.1 pr.2 S)
    (fun pr S => run_defectCode O pr.1 pr.2 S) _ S

def chainValue (S : Word×Word) : Bool := plainValue S || decide ((defectPairsValue S).length≠0)
def chainCode : Expression StateData .bool :=
  both plainCode (defectPairsCode >>> listLength >>> natEqZero >>> boolNot) >>> boolOr
lemma run_chainCode {n : ℕ} (O : IndependenceOracle n) (S : Word×Word) :
    run O chainCode S=some (chainValue S) := by
  simp only [chainCode,run_compose,run_both]
  rw [run_plainCode,run_defectPairsCode]
  simp only [Option.bind_some,run_compose,run_listLength,run_natEqZero,run_boolNot,Option.map_some]
  rw [run_boolOr]
  simp only [chainValue,decide_not]

def multiplierValue (h : List (List (Word×Word))) (S : Word×Word) : ℚ :=
  if (defectPairsValue S).length=0 then 1 else
    historyWeightValue ((defectPairsValue S).headD (0,0)).1 ((defectPairsValue S).headD (0,0)).2 h
def multiplierCode : Expression (.prod HistoryData StateData) NN :=
  letIn (snd >>> defectPairsCode)
    (applyIf (snd >>> listLength >>> natEqZero)
      (both (fst >>> fst) (both snd (constant (0,0)) >>> headD) >>> historyWeightCode)
      (constant (1,1)))
lemma run_multiplierCode {n : ℕ} (O : IndependenceOracle n) (h : List (List (Word×Word))) (S : Word×Word) :
    run O multiplierCode (h,S)=some (rationalPair (multiplierValue h S)) := by
  simp only [multiplierCode,run_letIn,run_compose,run_snd,Option.bind_some]
  rw [run_defectPairsCode]
  simp only [Option.bind_some,run_applyIf,run_compose,run_snd,run_listLength,run_natEqZero]
  by_cases he : (defectPairsValue S).length=0
  · simp only [he,decide_true,ite_true,multiplierValue,run_constant]
    rfl
  · simp only [he,decide_false,Option.bind_some,Bool.false_eq_true,ite_false,multiplierValue,
      run_compose,run_both,run_fst,run_snd,run_constant,Option.map_some]
    rw [run_headD]
    simp only [Option.map_some,Option.bind_some]
    exact run_historyWeightCode O _ _ h
end Expression

lemma mem_defectPairsValue {n : ℕ} (S : Set (Fin n⊕Fin n)) (p r : ℕ) :
    (p,r)∈Expression.defectPairsValue (stateEncode S) ↔
      ∃ (hp : p<n) (hr : r<n),DefectState (pairedSlots n) (slotPair ⟨p,hp⟩) (slotPair ⟨r,hr⟩) S := by
  simp only [Expression.defectPairsValue,List.mem_filter,List.mem_product,List.mem_range,stateEncode_left_length]
  constructor
  · rintro ⟨⟨hp,hr⟩,h⟩
    exact ⟨hp,hr,of_decide_eq_true (by simpa only [defectValue_source S ⟨p,hp⟩ ⟨r,hr⟩] using h)⟩
  · rintro ⟨hp,hr,h⟩
    exact ⟨⟨hp,hr⟩,by simpa only [defectValue_source S ⟨p,hp⟩ ⟨r,hr⟩] using decide_eq_true h⟩

lemma defectPairs_nonempty_source {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    (Expression.defectPairsValue (stateEncode S)).length≠0 ↔
      ∃ p r,DefectState (pairedSlots n) p r S := by
  rw [Ne, List.length_eq_zero_iff]
  constructor
  · intro h
    obtain ⟨⟨p,r⟩,hm⟩ := List.exists_mem_of_ne_nil _ h
    obtain ⟨hp,hr,hd⟩ := (mem_defectPairsValue S p r).mp hm
    exact ⟨_,_,hd⟩
  · rintro ⟨p,r,h⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h.1
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h.2.1
    exact List.ne_nil_of_mem ((mem_defectPairsValue S i.val j.val).mpr ⟨i.isLt,j.isLt,h⟩)

lemma chainValue_source {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    Expression.chainValue (stateEncode S)=decide (ChainState (pairedSlots n) S) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hh
    apply decide_eq_true
    have ho : Expression.plainValue (stateEncode S)=true ∨
        decide ((Expression.defectPairsValue (stateEncode S)).length≠0)=true := by
      simpa only [Expression.chainValue,Bool.or_eq_true] using hh
    rcases ho with hp|hd
    · exact Or.inl (of_decide_eq_true (by simpa only [plainValue_source] using hp))
    · exact Or.inr ((defectPairs_nonempty_source S).mp (of_decide_eq_true hd))
  · intro hh
    rw [Expression.chainValue,Bool.or_eq_true]
    rcases of_decide_eq_true hh with hp|hd
    · exact Or.inl (by rw [plainValue_source]; exact decide_eq_true hp)
    · exact Or.inr (decide_eq_true ((defectPairs_nonempty_source S).mpr hd))

lemma multiplierValue_source {n : ℕ} (h : List (List (Set (Fin n⊕Fin n)))) (S : Set (Fin n⊕Fin n)) :
    Expression.multiplierValue (historyEncode h) (stateEncode S)=
      rationalMultiplier (pairedSlots n) (rationalHistory (pairedSlots n) id h) S := by
  unfold Expression.multiplierValue rationalMultiplier
  by_cases he : (Expression.defectPairsValue (stateEncode S)).length=0
  · have hn : ¬∃ p r,DefectState (pairedSlots n) p r S := by
      intro hh
      exact ((defectPairs_nonempty_source S).mpr hh) he
    rw [if_pos he,dif_neg hn]
  · let l := Expression.defectPairsValue (stateEncode S)
    have hl : l≠[] := by simpa only [List.length_eq_zero_iff] using he
    have hm : l.headD (0,0)∈l := by
      cases hh : l with
      | nil => exact False.elim (hl hh)
      | cons a l => simp
    obtain ⟨hp,hr,hd⟩ := (mem_defectPairsValue S (l.headD (0,0)).1 (l.headD (0,0)).2).mp hm
    have hex : ∃ p r,DefectState (pairedSlots n) p r S := ⟨_,_,hd⟩
    rw [if_neg he,dif_pos hex,historyWeight_source h ⟨_,hp⟩ ⟨_,hr⟩]
    have hh := hex.choose_spec.choose_spec.unique hd
    exact congrArg₂ (rationalHistory (pairedSlots n) id h) hh.1.symm hh.2.symm

namespace Expression

@[simp] lemma run_append {n : ℕ} (O : IndependenceOracle n) (S : Word×Word) :
    run O append S=some (S.1++S.2) := rfl

def updateAt : Expression (.prod .nat (.prod .word (.prod .nat .bool))) .bool :=
  applyIf (both fst (snd >>> snd >>> fst) >>> natEqual)
    (both (snd >>> fst) fst >>> wordGet) (snd >>> snd >>> snd)
def updateWord : Expression (.prod .word (.prod .nat .bool)) .word :=
  both (fst >>> wordLength >>> rangeCode) ident >>> mapWith updateAt >>> fromList
lemma run_updateAt {n : ℕ} (O : IndependenceOracle n) (i : ℕ) (w : Word) (j : ℕ) (b : Bool) :
    run O updateAt (i,(w,(j,b)))=some (if i=j then b else w[i]?.getD false) := by
  simp only [updateAt,run_applyIf,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_natEqual,run_wordGet]
  by_cases h : i=j <;> simp [h]
lemma run_updateWord {n : ℕ} (O : IndependenceOracle n) (w : Word) (j : ℕ) (b : Bool) :
    run O updateWord (w,(j,b))=some (w.set j b) := by
  simp only [updateWord,run_compose,run_both,run_fst,run_ident,Option.bind_some]
  rw [run_wordLength,Option.bind_some,run_rangeCode]
  simp only [Option.bind_some,Option.map_some,run_compose]
  rw [run_mapWith (a:=.nat) (b:=.bool) (c:=.prod .word (.prod .nat .bool)) O updateAt
    (fun i z => if i=z.2.1 then z.2.2 else z.1[i]?.getD false)
    (fun i z => run_updateAt O i z.1 z.2.1 z.2.2)]
  simp only [Option.bind_some]
  rw [run_fromList]
  congr 1
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range,List.getElem_set]
    rw [List.getElem?_eq_getElem (by simpa using hi)]
    simp only [Option.getD_some]
    by_cases he : i=j
    · simp [he]
    · simp [he,Ne.symm he]

def splitWord : Expression (.prod .word .nat) StateData :=
  onLeft toList >>> splitAtCode >>> both (fst >>> fromList) (snd >>> fromList)
lemma run_splitWord {n : ℕ} (O : IndependenceOracle n) (w : Word) (k : ℕ) :
    run O splitWord (w,k)=some (w.take k,w.drop k) := by
  change ((run O (splitAtCode (a:=.bool)) (w,k)).bind (run O (both (fst >>> fromList) (snd >>> fromList))))=_
  rw [run_splitAtCode]
  simp only [Option.bind_some,run_both,run_compose,run_fst,run_snd]
  rw [run_fromList,run_fromList]
  rfl

def exchangeWord : Expression (.prod .word NN) .word :=
  letIn (both fst (both (snd >>> fst) (constant false)) >>> updateWord)
    (both snd (both (fst >>> snd >>> snd) (constant true)) >>> updateWord)
lemma run_exchangeWord {n : ℕ} (O : IndependenceOracle n) (w : Word) (a b : ℕ) :
    run O exchangeWord (w,(a,b))=some ((w.set a false).set b true) := by
  simp only [exchangeWord,run_letIn,run_compose,run_both,run_fst,run_snd,run_constant,
    Option.bind_some,Option.map_some]
  rw [run_updateWord]
  simp only [Option.bind_some]
  exact run_updateWord O _ _ _

def exchangeSetCode : Expression (.prod StateData NN) StateData :=
  both (both (fst >>> append) snd >>> exchangeWord) (fst >>> fst >>> wordLength) >>> splitWord
lemma run_exchangeSetCode {n : ℕ} (O : IndependenceOracle n) (S : Word×Word) (a b : ℕ) :
    run O exchangeSetCode (S,(a,b))=some
      ((((S.1++S.2).set a false).set b true).take S.1.length,
       (((S.1++S.2).set a false).set b true).drop S.1.length) := by
  simp only [exchangeSetCode,run_compose,run_both,run_fst,run_snd,run_append,Option.bind_some,Option.map_some]
  rw [run_exchangeWord,run_wordLength]
  simp only [Option.bind_some,Option.map_some]
  exact run_splitWord O _ _
end Expression

open scoped Classical
noncomputable def combinedEncode {n : ℕ} (S : Set (Fin n⊕Fin n)) : Word := (stateEncode S).1++(stateEncode S).2
def position {n : ℕ} (i : Fin n⊕Fin n) : ℕ := (finSumFinEquiv i).val
lemma position_lt {n : ℕ} (i : Fin n⊕Fin n) : position i<n+n := (finSumFinEquiv i).isLt
lemma position_inj {n : ℕ} (i j : Fin n⊕Fin n) : position i=position j ↔ i=j := by
  exact ⟨fun h => finSumFinEquiv.injective (Fin.ext h),fun h => congrArg position h⟩
@[simp] lemma combinedEncode_length {n : ℕ} (S : Set (Fin n⊕Fin n)) : (combinedEncode S).length=n+n := by
  simp [combinedEncode]
lemma combinedEncode_get {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n⊕Fin n) :
    (combinedEncode S)[position i]?.getD false=decide (i∈S) := by
  cases i with
  | inl i =>
    simp only [combinedEncode,position,finSumFinEquiv,Equiv.coe_fn_mk]
    rw [List.getElem?_append_left (by simp)]
    exact stateEncode_get_left S i
  | inr i => simp [combinedEncode,stateEncode,position,finSumFinEquiv,i.isLt]

lemma combinedEncode_update {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n⊕Fin n) (b : Bool) :
    (combinedEncode S).set (position i) b=combinedEncode (if b then insert i S else S\{i}) := by
  apply List.ext_getElem
  · simp
  · intro k hk hk'
    let j : Fin n⊕Fin n := finSumFinEquiv.symm ⟨k,by simpa using hk'⟩
    have hj : position j=k := by simp [position,j]
    have ha := combinedEncode_get S j
    have hb := combinedEncode_get (if b then insert i S else S\{i}) j
    rw [hj,List.getElem?_eq_getElem (by simpa using hk),Option.getD_some] at ha
    rw [hj,List.getElem?_eq_getElem hk',Option.getD_some] at hb
    rw [List.getElem_set,ha,hb]
    have he : position i=k ↔ i=j := by rw [←hj,position_inj]
    simp only [he]
    cases b <;> by_cases hij : i=j <;> simp [hij,eq_comm]

lemma exchangeSetCode_source {n : ℕ} (O : IndependenceOracle n) (S : Set (Fin n⊕Fin n)) (a : ExchangeChoice S) :
    run O Expression.exchangeSetCode (stateEncode S,(position a.1.val,position a.2.val))=
      some (stateEncode (exchangedSet S a)) := by
  rw [Expression.run_exchangeSetCode,stateEncode_left_length]
  change some (((combinedEncode S).set (position a.1.val) false |>.set (position a.2.val) true).take n,
    ((combinedEncode S).set (position a.1.val) false |>.set (position a.2.val) true).drop n)=_
  rw [combinedEncode_update]
  simp only [Bool.false_eq_true,ite_false]
  rw [combinedEncode_update]
  simp only [ite_true]
  change some ((combinedEncode (exchangedSet S a)).take n,(combinedEncode (exchangedSet S a)).drop n)=_
  have hh (x y : Word) : some ((x++y).take x.length,(x++y).drop x.length)=some (x,y) := by simp
  simpa only [combinedEncode, stateEncode_left_length, Prod.eta] using hh (stateEncode (exchangedSet S a)).1 (stateEncode (exchangedSet S a)).2

open scoped Classical
namespace Expression
lemma historyWeightValue_nonneg (p r : ℕ) (h : List (List (Word×Word))) :
    0≤historyWeightValue p r h := by
  have hf : ∀ (l : List (List (Word×Word))) (q : ℚ),0≤q →
      0≤l.foldl (fun q xs => weightUpdate p r xs q) q := by
    intro l
    induction l with
    | nil => intro q hq; exact hq
    | cons xs l ih => intro q hq; exact ih _ (weightUpdate_nonneg p r xs q hq)
  exact hf h 4 (by norm_num)
lemma multiplierValue_nonneg (h : List (List (Word×Word))) (S : Word×Word) :
    0 ≤ multiplierValue h S := by
  unfold multiplierValue
  split_ifs
  · norm_num
  · exact historyWeightValue_nonneg _ _ h

def rhoCode : Expression .nat NN := applyIf natEqZero
  (letIn (both ident (constant 2) >>> mul)
    (both (both snd (constant 1) >>> natSub) snd >>> normalizeRat))
  (constant (1,1))
lemma rationalRho_nonneg (n : ℕ) : 0≤rationalRho n := by
  cases n with
  | zero => norm_num [rationalRho]
  | succ n =>
    unfold rationalRho
    have hh : (1:ℚ) ≤ 2*((n+1:ℕ):ℚ) := by push_cast; linarith [Nat.cast_nonneg (α:=ℚ) n]
    exact sub_nonneg.mpr ((div_le_one (by positivity : (0:ℚ)<2*((n+1:ℕ):ℚ))).mpr hh)
lemma run_rhoCode {n : ℕ} (O : IndependenceOracle n) (m : ℕ) :
    run O rhoCode m=some (rationalPair (rationalRho m)) := by
  simp only [rhoCode,run_applyIf,run_natEqZero]
  by_cases hm : m=0
  · subst m; simp only [decide_true,Option.bind_some,ite_true,run_constant]
    norm_num [rationalPair,rationalRho]
  · simp only [hm,decide_false,Option.bind_some,Bool.false_eq_true,ite_false]
    change run O (both (both (snd (a:=.nat) (b:=.nat)) (constant 1) >>> natSub) snd >>> normalizeRat) (m,m*2)=_
    simp only [run_compose,run_both,run_snd,run_constant,Option.bind_some,Option.map_some]
    rw [run_natSub]
    simp only [Option.bind_some]
    rw [run_normalizeRat_pair]
    congr 2
    have hp : 1 ≤ m*2 := by omega
    have hz : (m:ℚ)≠0 := by exact_mod_cast hm
    rw [Nat.cast_sub hp,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
    unfold rationalRho
    field_simp

abbrev WeightContext := DataType.prod NN HistoryData
abbrev WeightInput := DataType.prod WeightContext StateData

def annealCode : Expression WeightInput NN :=
  both (both (snd >>> fst >>> wordLength >>> rhoCode) (fst >>> fst >>> snd) >>> ratPowCode)
    (both (fst >>> fst >>> fst) snd >>> deficiencyCode) >>> ratPowCode
def weightCode : Expression WeightInput NN :=
  both (both (fst >>> snd) snd >>> multiplierCode) annealCode >>> ratMul
end Expression

lemma rationalHistory_nonnegative {n : ℕ} (h : List (List (Set (Fin n⊕Fin n)))) (p r : (Fin n⊕Fin n)×(Fin n⊕Fin n)) :
    0≤rationalHistory (pairedSlots n) id h p r := by
  have hf : ∀ (l : List (List (Set (Fin n⊕Fin n))))
      (w : ((Fin n⊕Fin n)×(Fin n⊕Fin n)) → ((Fin n⊕Fin n)×(Fin n⊕Fin n)) → ℚ),
      (∀ p r,0≤w p r) → ∀ p r,0≤(l.foldl (fun w xs => rationalLearn (pairedSlots n) w xs) w) p r := by
    intro l
    induction l with
    | nil => intro w hw p r; exact hw p r
    | cons xs l ih =>
      intro w hw p r
      apply ih
      intro a b
      dsimp only [rationalLearn]
      split_ifs
      · rw [rationalTypeRatio]
        exact mul_nonneg (hw _ _) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      · exact hw _ _
  exact hf h (fun _ _ => 4) (by intros; norm_num) p r

lemma annealCode_source {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r j : ℕ) (h : List (List (Set (Fin n⊕Fin n)))) (S : Set (Fin n⊕Fin n)) :
    run O Expression.annealCode (((r,j),historyEncode h),stateEncode S)=
      some (rationalPair ((rationalRho n^j)^(oracleDeficiency n r O S))) := by
  simp only [Expression.annealCode,Expression.run_compose,Expression.run_both,
    Expression.run_fst,Expression.run_snd,Option.bind_some,Option.map_some]
  rw [Expression.run_wordLength,stateEncode_left_length]
  simp only [Option.bind_some]
  rw [Expression.run_rhoCode]
  simp only [Option.bind_some]
  rw [Expression.run_ratPowCode O _ (Expression.rationalRho_nonneg n)]
  simp only [Option.bind_some]
  rw [deficiencyCode_source M₁ M₂ O hO hE₁ hE₂ r _ _ (stateEncode_left_length S) (stateEncode_right_length S),stateEncode_repr]
  simp only [Option.bind_some,Option.map_some]
  exact Expression.run_ratPowCode O _ (pow_nonneg (Expression.rationalRho_nonneg n) _) _

lemma weightCode_source {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r j : ℕ) (h : List (List (Set (Fin n⊕Fin n)))) (S : Set (Fin n⊕Fin n)) :
    run O Expression.weightCode (((r,j),historyEncode h),stateEncode S)=some
      (rationalPair (rationalMultiplier (pairedSlots n) (rationalHistory (pairedSlots n) id h) S*
        (rationalRho n^j)^(oracleDeficiency n r O S))) := by
  simp only [Expression.weightCode,Expression.run_compose,Expression.run_both,
    Expression.run_fst,Expression.run_snd,Option.bind_some,Option.map_some]
  rw [Expression.run_multiplierCode,multiplierValue_source,annealCode_source M₁ M₂ O hO hE₁ hE₂]
  simp only [Option.bind_some,Option.map_some]
  apply Expression.run_ratMul
  · rw [←multiplierValue_source]
    exact Expression.multiplierValue_nonneg _ _
  · exact pow_nonneg (pow_nonneg (Expression.rationalRho_nonneg n) j) _

open Expression
namespace Effect

def bernoulliCode : Effect NN .bool :=
  letIn (precompose snd draw) (pure (both snd (fst >>> fst) >>> less))
lemma bernoulliCode_source {n : ℕ} (O : IndependenceOracle n) (q : ℚ) :
    Realizes O bernoulliCode id (rationalPair q) (DrawTree.bernoulli q) := by
  have hd : q.den-1+1=q.den := by have hh := q.den_pos; omega
  have hh : Realizes O draw Fin.val q.den (.draw (q.den-1) DrawTree.leaf) := by
    simpa only [hd] using realizes_draw O (q.den-1)
  have hp : Realizes O (precompose (snd (a:=.nat)) draw) Fin.val (rationalPair q)
      (.draw (q.den-1) DrawTree.leaf) :=
    realizes_precompose (a:=NN) (b:=.nat) (c:=.nat) O snd draw Fin.val (rationalPair q) q.den _ rfl hh
  change Realizes O (letIn (precompose snd draw) (pure (both snd (fst >>> fst) >>> less))) id
    (rationalPair q) _
  have hr := realizes_letIn O (precompose (snd (a:=.nat)) draw)
    (pure (both snd (fst >>> fst) >>> less)) Fin.val id (rationalPair q)
    (.draw (q.den-1) DrawTree.leaf) (fun (i : Fin (q.den-1+1)) => .leaf (decide (i.val<q.num.natAbs))) hp
    (fun i => realizes_pure O _ id _ _ rfl)
  exact hr
end Effect

open Expression
open scoped Classical
namespace Expression
abbrev AcceptanceInput := DataType.prod WeightContext (.prod StateData StateData)
def acceptanceCode : Expression AcceptanceInput NN :=
  both (both fst (snd >>> snd) >>> weightCode) (both fst (snd >>> fst) >>> weightCode) >>>
    ratDiv >>> ratMinOne
end Expression

lemma acceptanceCode_source {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r j : ℕ) (h : List (List (Set (Fin n⊕Fin n)))) (S T : ChainIndex (pairedSlots n)) :
    run O acceptanceCode (((r,j),historyEncode h),(stateEncode S.val,stateEncode T.val))=some
      (rationalPair (rationalAcceptance (pairedSlots n) (rationalHistory (pairedSlots n) id h)
        (oracleAnneal n r O j) S T)) := by
  have hn (U : Set (Fin n⊕Fin n)) : 0 ≤ rationalWeight (pairedSlots n)
      (rationalHistory (pairedSlots n) id h) (oracleAnneal n r O j) U := by
    unfold rationalWeight
    apply mul_nonneg
    · rw [←multiplierValue_source]; exact multiplierValue_nonneg _ _
    · exact pow_nonneg (pow_nonneg (rationalRho_nonneg n) j) _
  simp only [acceptanceCode,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [weightCode_source M₁ M₂ O hO hE₁ hE₂,weightCode_source M₁ M₂ O hO hE₁ hE₂]
  simp only [Option.bind_some,Option.map_some]
  change ((run O ratDiv (rationalPair (rationalWeight (pairedSlots n) (rationalHistory (pairedSlots n) id h)
    (oracleAnneal n r O j) T.val),rationalPair (rationalWeight (pairedSlots n) (rationalHistory (pairedSlots n) id h)
    (oracleAnneal n r O j) S.val))).bind (run O ratMinOne))=_
  rw [run_ratDiv O _ _ (hn _) (hn _),Option.bind_some]
  exact run_ratMinOne O _ (div_nonneg (hn _) (hn _))

open scoped Classical
namespace Expression

def memberPositions (w : Word) : List ℕ := (List.range w.length).filter (fun i => w[i]?.getD false)
def membersCode : Expression .word (.list .nat) :=
  both (wordLength >>> rangeCode) ident >>> filterWith (swap >>> wordGet)
lemma run_membersCode {n : ℕ} (O : IndependenceOracle n) (w : Word) :
    run O membersCode w=some (memberPositions w) := by
  simp only [membersCode,run_compose,run_both,run_ident,run_wordLength,Option.bind_some,Option.map_some]
  rw [run_rangeCode]
  simp only [Option.bind_some]
  apply run_filterWith
  intro i w
  exact run_wordGet O w i
lemma memberPositions_nodup (w : Word) : (memberPositions w).Nodup :=
  List.nodup_range.filter _
end Expression

lemma mem_memberPositions_source {n : ℕ} (S : Set (Fin n⊕Fin n)) (i : Fin n⊕Fin n) :
    position i∈Expression.memberPositions (combinedEncode S) ↔ i∈S := by
  simp only [Expression.memberPositions,List.mem_filter,List.mem_range,combinedEncode_length,
    combinedEncode_get,decide_eq_true_eq]
  exact and_iff_right (finSumFinEquiv i).isLt

noncomputable def memberPositionEquiv {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    {i : ℕ // i∈Expression.memberPositions (combinedEncode S)} ≃ S where
  toFun i := by
    have hi : i.val<n+n := by
      have hh := (List.mem_filter.mp i.property).1
      simpa only [List.mem_range,combinedEncode_length] using hh
    let j := finSumFinEquiv.symm ⟨i.val,hi⟩
    have hj : position j=i.val := by simp [position,j]
    exact ⟨j,(mem_memberPositions_source S j).mp (hj.symm ▸ i.property)⟩
  invFun i := ⟨position i.val,(mem_memberPositions_source S i.val).mpr i.property⟩
  left_inv i := by apply Subtype.ext; simp [position]
  right_inv i := by apply Subtype.ext; simp [position]

noncomputable def memberListEquiv {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    Fin (Expression.memberPositions (combinedEncode S)).length ≃ S :=
  (Expression.memberPositions_nodup (combinedEncode S)).getEquiv.trans (memberPositionEquiv S)
lemma memberListEquiv_position {n : ℕ} (S : Set (Fin n⊕Fin n))
    (i : Fin (Expression.memberPositions (combinedEncode S)).length) :
    position (memberListEquiv S i).val=(Expression.memberPositions (combinedEncode S)).get i := by
  simp [memberListEquiv,memberPositionEquiv,position,List.Nodup.getEquiv]

open Expression
namespace Effect

def uniformList {a} : Effect (.list a) a :=
  letIn (precompose listLength draw) (pure (both (both fst snd) (constant (zeroValue a)) >>> getDCode))

lemma uniformVia_size {A : Type*} [Fintype A] [Nonempty A] (m : ℕ) (e : Fin m ≃ A)
    (h : m=Fintype.card A) (hc : m-1+1=m) :
    (DrawTree.draw (m-1) (fun i => .leaf (e (Fin.cast hc i))))=
      DrawTree.uniformVia A ((finCongr h.symm).trans e) := by
  subst m
  rfl

lemma realizes_uniformList {n : ℕ} (O : IndependenceOracle n) {A : Type*} [Fintype A] [Nonempty A]
    {a} (encode : A → Value a) (l : List (Value a)) (e : Fin l.length ≃ A)
    (he : ∀ i,l.get i=encode (e i)) :
    RealizesLaw O uniformList encode l (DrawTree.uniformChoice A) := by
  have hlen : l.length=Fintype.card A := by simpa using Fintype.card_congr e
  have hp : 0<l.length := by rw [hlen]; exact Fintype.card_pos
  let hc : l.length-1+1=l.length := by omega
  let ee : Fin (Fintype.card A) ≃ A := (finCongr hlen.symm).trans e
  let t : DrawTree A := .draw (l.length-1) (fun i => .leaf (e (Fin.cast hc i)))
  have ht : t=DrawTree.uniformVia A ee := uniformVia_size l.length e hlen hc
  apply RealizesLaw.reindex (u:=t)
  · apply Realizes.law
    change Realizes O (letIn (precompose listLength draw) (pure _)) encode l
      ((DrawTree.draw (l.length-1) DrawTree.leaf).bind (fun i => .leaf (e (Fin.cast hc i))))
    apply realizes_letIn O (a:=.list a) (b:=.nat) (c:=a) _ _
      (fun i : Fin (l.length-1+1) => i.val) encode l _ _
    · apply realizes_precompose O (a:=.list a) (b:=.nat) (c:=.nat) listLength draw
        (fun i : Fin (l.length-1+1) => i.val) l l.length _ (run_listLength O l)
      simpa only [hc] using realizes_draw O (l.length-1)
    · intro i
      apply realizes_pure
      simp only [run_compose,run_both,run_fst,run_snd,run_constant,Option.bind_some,Option.map_some]
      rw [run_getDCode]
      rw [List.getD_eq_getElem (l:=l) (d:=zeroValue a) (n:=i.val) (by omega)]
      exact congrArg some (he (Fin.cast hc i))
  · rw [ht]
    exact (DrawTree.uniformVia_reindexed A ee).symm
end Effect

open scoped Classical
open Expression
lemma combinedEncode_compl {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    combinedEncode Sᶜ=(combinedEncode S).map Bool.not := by
  simp [combinedEncode,stateEncode,List.map_append,List.map_ofFn,Function.comp_def]

def exchangePositions (S : Word×Word) : List (ℕ×ℕ) :=
  memberPositions (S.1++S.2) ×ˢ memberPositions ((S.1++S.2).map Bool.not)
def Expression.exchangePositionsCode : Expression StateData (.list NN) :=
  append >>> both membersCode (wordNot >>> membersCode) >>> productCode
lemma run_exchangePositionsCode {n : ℕ} (O : IndependenceOracle n) (S : Word×Word) :
    run O exchangePositionsCode S=some (exchangePositions S) := by
  simp only [exchangePositionsCode,run_compose,run_both,run_append,Option.bind_some,run_membersCode,
    run_wordNot,Option.map_some]
  exact run_productCode O (a:=.nat) (b:=.nat) _ _
lemma exchangePositions_nodup (S : Word×Word) : (exchangePositions S).Nodup := by
  exact List.Nodup.product (memberPositions_nodup _) (memberPositions_nodup _)

lemma memberPositionEquiv_val {n : ℕ} (S : Set (Fin n⊕Fin n))
    (i : {i : ℕ // i∈memberPositions (combinedEncode S)}) :
    position (memberPositionEquiv S i).val=i.val := by simp [memberPositionEquiv,position]

noncomputable def exchangePositionEquiv {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    {p : ℕ×ℕ // p∈exchangePositions (stateEncode S)} ≃ ExchangeChoice S where
  toFun p :=
    let hp : p.val∈memberPositions (combinedEncode S) ×ˢ memberPositions (combinedEncode Sᶜ) := by
      rw [combinedEncode_compl]
      exact p.property
    (memberPositionEquiv S ⟨p.val.1,(List.mem_product.mp hp).1⟩,
      memberPositionEquiv Sᶜ ⟨p.val.2,(List.mem_product.mp hp).2⟩)
  invFun p := ⟨(position p.1.val,position p.2.val),by
    change (position p.1.val, position p.2.val)∈
      memberPositions (combinedEncode S) ×ˢ memberPositions ((combinedEncode S).map Bool.not)
    rw [←combinedEncode_compl]
    exact List.mem_product.mpr ⟨(mem_memberPositions_source S _).mpr p.1.property,
      (mem_memberPositions_source Sᶜ _).mpr p.2.property⟩⟩
  left_inv p := by apply Subtype.ext; simp [memberPositionEquiv_val]
  right_inv p := by
    apply Prod.ext <;> apply Subtype.ext <;> simp [memberPositionEquiv,position]

noncomputable def exchangeListEquiv {n : ℕ} (S : Set (Fin n⊕Fin n)) :
    Fin (exchangePositions (stateEncode S)).length ≃ ExchangeChoice S :=
  (exchangePositions_nodup (stateEncode S)).getEquiv.trans (exchangePositionEquiv S)
lemma exchangeListEquiv_val {n : ℕ} (S : Set (Fin n⊕Fin n))
    (i : Fin (exchangePositions (stateEncode S)).length) :
    (position (exchangeListEquiv S i).1.val,position (exchangeListEquiv S i).2.val)=
      (exchangePositions (stateEncode S)).get i := by
  simp [exchangeListEquiv,exchangePositionEquiv,memberPositionEquiv_val,List.Nodup.getEquiv]

namespace Effect

def proposal : Effect StateData NN := precompose exchangePositionsCode uniformList
lemma proposal_source {n : ℕ} (O : IndependenceOracle n) (S : Set (Fin n⊕Fin n))
    [Nonempty (ExchangeChoice S)] :
    RealizesLaw O proposal (fun a : ExchangeChoice S => (position a.1.val,position a.2.val))
      (stateEncode S) (DrawTree.uniformChoice (ExchangeChoice S)) := by
  apply law_precompose O _ _ _ _ _ _ (run_exchangePositionsCode O _)
  exact realizes_uniformList O _ _ (exchangeListEquiv S) (fun i => (exchangeListEquiv_val S i).symm)
end Effect

section
open Expression
open scoped Classical
namespace Effect
abbrev OfferInput := DataType.prod WeightInput StateData

def acceptancePrep : Expression OfferInput AcceptanceInput :=
  both (fst >>> fst) (both (fst >>> snd) snd)
def offerCore : Effect OfferInput StateData :=
  choose (snd >>> chainCode) (pure (fst >>> snd))
    (letIn (precompose (acceptancePrep >>> acceptanceCode) bernoulliCode)
      (pure (applyIf snd (fst >>> fst >>> snd) (fst >>> snd))))
def offerCode : Effect (.prod WeightInput NN) StateData :=
  precompose (both fst (both (fst >>> snd) snd >>> exchangeSetCode)) offerCore

def activeStepCode : Effect WeightInput StateData :=
  letIn (precompose snd proposal) offerCode

def stepCode : Effect WeightInput StateData :=
  letIn (precompose (constant (1,2)) bernoulliCode)
    (choose snd (precompose fst activeStepCode) (pure (fst >>> snd)))
end Effect

variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r j : ℕ) (h : List (List (Set (Fin n⊕Fin n))))
local notation "GS" => pairedSlots n
local notation "ctx" => (((r,j),historyEncode h) : Value WeightContext)
local notation "W" => rationalHistory GS id h
local notation "F" => oracleAnneal n r O j
open Effect
include M₁ M₂ hO hE₁ hE₂

lemma offerCore_source (S : ChainIndex GS) (U : Set (Fin n⊕Fin n)) :
    RealizesLaw O offerCore (fun T : ChainIndex GS => stateEncode T.val)
      ((ctx,stateEncode S.val),stateEncode U)
      (if hu : ChainState GS U then
        (DrawTree.bernoulli (rationalAcceptance GS W F S ⟨U,hu⟩)).map
          (fun b => if b then ⟨U,hu⟩ else S)
      else .leaf S) := by
  have ht : run O ((snd (a:=WeightInput) (b:=StateData)) >>> chainCode) ((ctx,stateEncode S.val),stateEncode U)=some (decide (ChainState GS U)) := by
    change run O chainCode (stateEncode U)=_
    rw [run_chainCode,chainValue_source]
  unfold offerCore
  apply law_choose O _ _ _ _ _ _ _ ht
  by_cases hu : ChainState GS U
  · simp only [hu,decide_true,ite_true,dif_pos]
    change RealizesLaw O (letIn (precompose _ bernoulliCode) (pure _)) _ _
      ((DrawTree.bernoulli (rationalAcceptance GS W F S ⟨U,hu⟩)).bind (fun b => .leaf (if b then ⟨U,hu⟩ else S)))
    apply law_letIn O (a:=OfferInput) (b:=.bool) (c:=StateData) _ _ id _ _ _ _
    · apply Realizes.law
      apply realizes_precompose O _ _ _ _ (rationalPair (rationalAcceptance GS W F S ⟨U,hu⟩))
      · exact acceptanceCode_source M₁ M₂ O hO hE₁ hE₂ r j h S ⟨U,hu⟩
      · exact bernoulliCode_source O _
    · intro b
      apply Realizes.law
      apply realizes_pure
      cases b <;> rfl
  · simp only [hu,decide_false,Bool.false_eq_true,ite_false]
    exact (realizes_pure O _ _ _ S rfl).law

lemma offerCode_source (S : ChainIndex GS) (a : ExchangeChoice S.val) :
    RealizesLaw O offerCode (fun T : ChainIndex GS => stateEncode T.val)
      ((ctx,stateEncode S.val),(position a.1.val,position a.2.val))
      (rationalExchange GS W F S a) := by
  unfold offerCode
  apply law_precompose O _ _ _ _ ((ctx,stateEncode S.val),stateEncode (exchangedSet S.val a))
  · simp only [run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some]
    rw [exchangeSetCode_source]
    rfl
  · exact offerCore_source M₁ M₂ O hO hE₁ hE₂ r j h S _

lemma activeStepCode_source (S : ChainIndex GS) [Nonempty (ExchangeChoice S.val)] :
    RealizesLaw O activeStepCode (fun T : ChainIndex GS => stateEncode T.val) (ctx,stateEncode S.val)
      ((DrawTree.uniformChoice (ExchangeChoice S.val)).bind (rationalExchange GS W F S)) := by
  unfold activeStepCode
  apply law_letIn O (a:=WeightInput) (b:=NN) (c:=StateData) _ _
    (fun a : ExchangeChoice S.val => (position a.1.val,position a.2.val)) _ _ _ _
  · exact law_precompose O snd proposal _ _ _ _ rfl (proposal_source O S.val)
  · exact offerCode_source M₁ M₂ O hO hE₁ hE₂ r j h S

lemma stepCode_source (hn : 0<n) (S : ChainIndex GS) :
    RealizesLaw O stepCode (fun T : ChainIndex GS => stateEncode T.val) (ctx,stateEncode S.val)
      (rationalMetropolis GS (pairedSlots_fresh n) (pairedSlots_ne_nil n hn) (pairedSlots_cover n) W F S) := by
  let : Nonempty (ExchangeChoice S.val) := Fintype.card_pos_iff.mp (by
    rw [exchangeChoice_card GS (pairedSlots_fresh n) (pairedSlots_cover n),pairedSlots_length]; positivity)
  unfold stepCode rationalMetropolis
  apply law_letIn O (a:=WeightInput) (b:=.bool) (c:=StateData) _ _ id _ _ _ _
  · apply Realizes.law
    exact realizes_precompose O _ bernoulliCode id _ (rationalPair (1/2)) _ (by norm_num [run_constant,rationalPair]) (bernoulliCode_source O _)
  · intro b
    apply law_choose O _ _ _ _ _ _ b rfl
    cases b with
    | false =>
      exact law_precompose O fst activeStepCode _ _ _ _ rfl (activeStepCode_source M₁ M₂ O hO hE₁ hE₂ r j h S)
    | true => exact (realizes_pure O _ _ _ S rfl).law
end

section
open Expression
open scoped Classical

lemma binaryValue_injective_length (x y : Word) (hlen : x.length=y.length)
    (hv : binaryValue x=binaryValue y) : x=y := by
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons b x ih =>
    cases y with
    | nil => simp at hlen
    | cons c y =>
      simp only [List.length_cons,Nat.add_right_cancel_iff] at hlen
      have hbc : b=c := by cases b <;> cases c <;> simp_all [binaryValue] <;> omega
      subst c
      have hxy : binaryValue x=binaryValue y := by cases b <;> simp_all [binaryValue]
      rw [ih y hlen hxy]

lemma binaryValue_replicate_false (k : ℕ) : binaryValue (List.replicate k false)=0 := by
  induction k with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ,binaryValue,ih]

lemma padded_range (w : Word) (k : ℕ) (hk : w.length≤k) :
    (List.range k).map (fun i => w[i]?.getD false)=w++List.replicate (k-w.length) false := by
  apply List.ext_getElem
  · simp; omega
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_range]
    by_cases h : i<w.length
    · rw [List.getElem?_eq_getElem h,List.getElem_append_left h]; rfl
    · rw [List.getElem?_eq_none (by omega),List.getElem_append_right (by omega)]
      simp
namespace Expression

def paddedBitsCode : Expression NN .word :=
  both (fst >>> rangeCode) (snd >>> toBits) >>> mapWith (swap >>> wordGet) >>> fromList >>> reverse
lemma run_paddedBitsCode {n : ℕ} (O : IndependenceOracle n) (k v : ℕ) (hv : v<2^k) :
    run O paddedBitsCode (k,v)=some (List.ofFn ((wordEquiv k).symm ⟨v,hv⟩)) := by
  have hk : v.bits.length≤k := by rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr hv
  have hr : (List.range k).map (fun i => v.bits[i]?.getD false)=v.bits++List.replicate (k-v.bits.length) false := padded_range _ _ hk
  have he : ((List.range k).map (fun i => v.bits[i]?.getD false)).reverse=
      List.ofFn ((wordEquiv k).symm ⟨v,hv⟩) := by
    apply List.reverse_inj.mp
    simp only [List.reverse_reverse]
    apply binaryValue_injective_length
    · simp
    · rw [hr,binaryValue_append,binaryValue_replicate_false,binaryValue_bits,binaryValue_ofFn_reverse]
      simp
  simp only [paddedBitsCode,run_compose,run_both,run_fst,run_snd,Option.bind_some]
  rw [run_rangeCode]
  change ((run O (mapWith (c:=.word) (Expression.swap >>> wordGet)) (List.range k,v.bits)).bind fun l =>
    (run O fromList l).bind (run O reverse))=_
  rw [run_mapWith O (c:=.word) (Expression.swap >>> wordGet) (fun i w => w[i]?.getD false) (fun i w => run_wordGet O w i)]
  simp only [Option.bind_some]
  rw [run_fromList]
  exact congrArg some he

def plainDecodeCode : Expression NN StateData := paddedBitsCode >>> both ident wordNot
lemma plainDecodeCode_source {n : ℕ} (O : IndependenceOracle n) (v : Fin (2^n)) :
    run O plainDecodeCode (n,v.val)=some (stateEncode (wordPlainEquiv n ((wordEquiv n).symm v)).val.val) := by
  rw [plainDecodeCode,run_compose,run_paddedBitsCode O n v.val v.isLt,Option.bind_some,run_both,run_ident,Option.bind_some,run_wordNot]
  simp only [Option.map_some]
  congr 1
  change (List.ofFn _,(List.ofFn _).map Bool.not)=_
  unfold stateEncode wordPlainEquiv
  simp only []
  apply Prod.ext
  · apply List.ext_getElem <;> simp [transversal]
  · apply List.ext_getElem <;> simp [transversal]
end Expression
namespace Effect
noncomputable local instance {n : ℕ} : Nonempty (PlainIndex (pairedSlots n)) :=
  plainIndex_nonempty _ (pairedSlots_fresh n) (pairedSlots_cover n)

def plainCode : Effect .nat StateData :=
  letIn (precompose (both (constant 2) ident >>> powCode) draw) (pure plainDecodeCode)
lemma plainCode_source {n : ℕ} (O : IndependenceOracle n) :
    RealizesLaw O plainCode (fun S : PlainIndex (pairedSlots n) => stateEncode S.val.val) n
      (DrawTree.uniformVia _ (canonicalPlainEnumeration n)) := by
  have hp : 0<2^n := by positivity
  let hc : 2^n-1+1=2^n := by omega
  let e : Fin (2^n) ≃ PlainIndex (pairedSlots n) := (wordEquiv n).symm.trans (wordPlainEquiv n)
  let t : DrawTree (PlainIndex (pairedSlots n)) := .draw (2^n-1) (fun i => .leaf (e (Fin.cast hc i)))
  have ht : t=DrawTree.uniformVia _ (canonicalPlainEnumeration n) := by
    exact uniformVia_size (2^n) e (plainIndex_card n).symm hc
  rw [←ht]
  apply Realizes.law
  change Realizes O (letIn (a:=.nat) (b:=.nat) (c:=StateData) _ _) _ n
    ((DrawTree.draw (2^n-1) DrawTree.leaf).bind (fun i => .leaf (e (Fin.cast hc i))))
  apply realizes_letIn O (a:=.nat) (b:=.nat) (c:=StateData) _ _
    (fun i : Fin (2^n-1+1) => i.val) _ n _ _
  · apply realizes_precompose O _ draw _ _ (2^n)
    · change run O powCode (2,n)=_; exact run_powCode O 2 n
    · simpa only [hc] using realizes_draw O (2^n-1)
  · intro i
    apply realizes_pure
    exact plainDecodeCode_source O (Fin.cast hc i)

def storedStepPrep : Expression WeightInput WeightInput :=
  both (both (fst >>> fst) (both (fst >>> snd) (fst >>> fst >>> snd) >>> takeCode)) snd

def storedStepCode : Effect WeightInput StateData := precompose storedStepPrep stepCode

def traceCode : Effect (.prod .nat WeightInput) (Optional StateData) :=
  map (hittingCode (withContext storedStepCode) (snd >>> Expression.plainCode)) (optionMapCode snd)
end Effect

lemma rationalHistory_map {X : Type*} {n : ℕ} (f : X → List (Set (Fin n⊕Fin n))) (h : List X) :
    rationalHistory (pairedSlots n) id (h.map f)=rationalHistory (pairedSlots n) f h := by
  simp only [rationalHistory,List.foldl_map,id_eq]
lemma historyEncode_take {n : ℕ} (h : List (List (Set (Fin n⊕Fin n)))) (j : ℕ) :
    (historyEncode h).take j=historyEncode (h.take j) := by simp only [historyEncode,List.map_take]

variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r N : ℕ) (h : List (PhaseSample n N)) (j : ℕ) (hn : 0<n)
local notation "GS" => pairedSlots n
local notation "ctx" => (((r,j),historyEncode (h.map (observedSets n N))) : Value WeightContext)
open Effect
include M₁ M₂ hO hE₁ hE₂

lemma storedStepCode_source (S : ChainIndex GS) :
    RealizesLaw O storedStepCode (fun T : ChainIndex GS => stateEncode T.val) (ctx,stateEncode S.val)
      (canonicalStepTree n hn r O N h j S) := by
  unfold storedStepCode
  apply law_precompose O storedStepPrep stepCode _ _
    (((r,j),historyEncode ((h.map (observedSets n N)).take j)),stateEncode S.val)
  · simp only [storedStepPrep,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some]
    rw [run_takeCode,historyEncode_take]; rfl
  · have hp := stepCode_source M₁ M₂ O hO hE₁ hE₂ r j
      ((h.map (observedSets n N)).take j) hn S
    have he : rationalHistory GS id ((h.map (observedSets n N)).take j)=rationalStored n N h j := by
      rw [←List.map_take,rationalHistory_map]; rfl
    rw [he] at hp
    exact hp.reindex (canonicalMetropolis_reindexed n hn _ _ S)

lemma traceCode_source (cap : ℕ) (S : PlainIndex GS) :
    RealizesLaw O traceCode (optionEncode (fun T : PlainIndex GS => stateEncode T.val.val))
      (cap+1,(ctx,stateEncode S.val.val)) (canonicalTraceTree n hn r O N h j cap S) := by
  unfold traceCode canonicalTraceTree
  apply law_optionRecode O _ snd
    (fun y : PlainIndex GS => (ctx,stateEncode y.val.val)) _ _ _
  · exact law_hitting O (withContext storedStepCode) (snd >>> Expression.plainCode)
      (fun T : ChainIndex GS => (ctx,stateEncode T.val)) (canonicalStepTree n hn r O N h j)
      (plainPredicate GS)
      (fun T => law_withContext O storedStepCode _ ctx _ _
        (storedStepCode_source M₁ M₂ O hO hE₁ hE₂ r N h j hn T))
      (fun T => plainCode_source O T.val) (cap+1) S.val
  · intro T; rfl
end

section
open Expression
namespace Effect

def withOptionContext {a b c} (p : Effect (.prod c a) (Optional b)) : Effect (.prod c a) (Optional (.prod c b)) :=
  letIn p (pure (applyIf (snd >>> fst) (constant (optionalValue (.prod c b) none))
    (both (constant true) (both (fst >>> fst) (snd >>> snd)))))
lemma law_withOptionContext {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b c}
    (p : Effect (.prod c a) (Optional b)) (e : A → Value b) (ctx : Value c) (x : Value a)
    (t : DrawTree (Option A)) (hp : RealizesLaw O p (optionEncode e) (ctx,x) t) :
    RealizesLaw O (withOptionContext p) (optionEncode (fun y => (ctx,e y))) (ctx,x) t := by
  unfold withOptionContext
  rw [←DrawTree.bind_leaf t]
  apply law_letIn O p _ (optionEncode e) _ _ t DrawTree.leaf hp
  intro y
  apply Realizes.law
  apply realizes_pure
  cases y <;> rfl
end Effect

open Expression
open scoped Classical
abbrev RestartContext : DataType := .prod (.prod .nat HistoryData) (.prod .nat .nat)
abbrev RestartState : DataType := .prod (.prod RestartContext .nat) StateData
abbrev RestartInput : DataType := .prod .nat (.prod .nat RestartContext)
namespace Effect

def traceAtPrep : Expression RestartState (.prod .nat WeightInput) :=
  both (fst >>> fst >>> snd >>> fst >>> (both ident (constant 1) >>> add))
    (both (both (both (fst >>> fst >>> fst >>> fst) (fst >>> snd))
      (fst >>> fst >>> fst >>> snd)) snd)
def traceAtCode : Effect RestartState (Optional StateData) := precompose traceAtPrep traceCode

def restartTickPrep : Expression RestartState (.prod .nat RestartState) :=
  both (fst >>> fst >>> snd >>> snd)
    (both (both (fst >>> fst) (fst >>> snd >>> (both ident (constant 1) >>> add))) snd)
def restartTick : Effect RestartState (Optional RestartState) :=
  precompose restartTickPrep (iterateCode (withOptionContext traceAtCode))

def restartPrep : Expression (.prod RestartInput StateData) (.prod .nat (Optional RestartState)) :=
  both (fst >>> snd >>> fst) (both (constant true)
    (both (both (fst >>> snd >>> snd) (constant 0)) snd))
def restartCode : Effect RestartInput (Optional StateData) :=
  map (letIn (precompose fst plainCode)
    (precompose restartPrep (repeatCode (optionContinue restartTick)))) (optionMapCode snd)
end Effect
section Correct
variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r N L : ℕ) (h : List (PhaseSample n N)) (hn : 0<n) (cap : ℕ)
local notation "GS" => pairedSlots n
local notation "tau" => 20*n^4*(n*(L+1)+2)
local notation "ctx" => (((r,historyEncode (h.map (observedSets n N))),(cap,tau)) : Value RestartContext)
local notation "enc" => (fun j (x : PlainIndex GS) => ((ctx,j),stateEncode (Subtype.val (Subtype.val x))))
open Effect
include M₁ M₂ hO hE₁ hE₂
lemma traceAtCode_source (j : ℕ) (x : PlainIndex GS) :
    RealizesLaw O traceAtCode (optionEncode (fun y : PlainIndex GS => stateEncode y.val.val))
      (enc j x) (canonicalTraceTree n hn r O N h j cap x) := by
  apply law_precompose O traceAtPrep traceCode _ _ _ _
  · rfl
  · exact traceCode_source M₁ M₂ O hO hE₁ hE₂ r N h j hn cap x
lemma restartTick_source (j : ℕ) (x : PlainIndex GS) :
    RealizesLaw O restartTick (optionEncode (enc (j+1))) (enc j x)
      (DrawTree.iterate (canonicalTraceTree n hn r O N h (j+1) cap) tau x) := by
  apply law_precompose O restartTickPrep _ _ _ _ _
  · rfl
  · apply law_iterate O (withOptionContext traceAtCode) (enc (j+1)) _ _ tau x
    intro y
    apply law_withOptionContext
    exact traceAtCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn cap (j+1) y
end Correct

open Effect
lemma canonicalRestart_phaseRepeat {n : ℕ} (hn : 0<n) (r : ℕ) (O : IndependenceOracle n)
    (N L : ℕ) (h : List (PhaseSample n N)) (cap k : ℕ) :
    canonicalRestartTree n hn r O N L h cap k =
      ((@DrawTree.uniformVia (PlainIndex (pairedSlots n)) _ (plainIndex_nonempty (pairedSlots n) (pairedSlots_fresh n) (pairedSlots_cover n)) (canonicalPlainEnumeration n)).bind
        (fun x => phaseRepeat (fun j => DrawTree.iterate (canonicalTraceTree n hn r O N h j cap)
          (20*n^4*(n*(L+1)+2))) k x)) := by
  let := plainIndex_nonempty (pairedSlots n) (pairedSlots_fresh n) (pairedSlots_cover n)
  induction k with
  | zero => rfl
  | succ k ih => rw [canonicalRestartTree,ih,Effect.phaseRepeat_bind]

variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r N L : ℕ) (h : List (PhaseSample n N)) (hn : 0<n) (cap k : ℕ)
local notation "GS" => pairedSlots n
local notation "tau" => 20*n^4*(n*(L+1)+2)
local notation "ctx" => (((r,historyEncode (h.map (observedSets n N))),(cap,tau)) : Value RestartContext)
local notation "enc" => (fun j (x : PlainIndex GS) => ((ctx,j),stateEncode (Subtype.val (Subtype.val x))))
open Effect
include M₁ M₂ hO hE₁ hE₂
lemma restartCode_source :
    RealizesLaw O restartCode (optionEncode (fun x : PlainIndex GS => stateEncode x.val.val))
      (n,(k,ctx)) (canonicalRestartTree n hn r O N L h cap k) := by
  rw [canonicalRestart_phaseRepeat]
  unfold restartCode
  apply law_optionRecode O _ snd (enc k) _ _ _
  · apply law_letIn O _ _ (fun x : PlainIndex GS => stateEncode x.val.val) _ _ _ _
    · exact law_precompose O fst plainCode _ _ n _ rfl (Effect.plainCode_source O)
    · intro x
      apply law_precompose O restartPrep _ _ _ _ _
      · rfl
      · exact law_phaseRepeat O restartTick enc _
          (restartTick_source M₁ M₂ O hO hE₁ hE₂ r N L h hn cap) k x
  · intro x; rfl
end

open Expression
open scoped Classical
namespace Expression

def allRange {a} (p : Expression (.prod .nat a) .bool) : Expression (.prod .nat a) .bool :=
  both (fst >>> rangeCode) snd >>> mapWith p >>> listAll
lemma run_allRange {n : ℕ} (O : IndependenceOracle n) {a} (p : Expression (.prod .nat a) .bool)
    (f : ℕ → Value a → Bool) (hp : ∀ i x,run O p (i,x)=some (f i x)) (m : ℕ) (x : Value a) :
    run O (allRange p) (m,x)=some (decide (∀ i < m,f i x=true)) := by
  simp only [allRange,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_rangeCode]
  simp only [Option.bind_some,run_compose]
  rw [run_mapWith O p f hp,Option.bind_some,run_listAll]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp
end Expression
lemma rationalPair_pos {q : ℚ} (hq : 0 ≤ q) : 0 < (rationalPair q).1 ↔ 0 < q := by
  have hd : (0:ℚ) < (rationalPair q).2 := by exact_mod_cast rationalPair_den q
  conv_rhs => rw [←rationalPair_value hq]
  rw [div_pos_iff_of_pos_right hd]
  exact_mod_cast (Iff.rfl : 0 < (rationalPair q).1 ↔ 0 < (rationalPair q).1)
namespace Expression

def pairPositiveCode : Expression (.prod HistoryData NN) .bool :=
  historyWeightCode >>> fst >>> natEqZero >>> boolNot
lemma run_pairPositiveCode {n : ℕ} (O : IndependenceOracle n) (h : List (List (Word×Word))) (p q : ℕ) :
    run O pairPositiveCode (h,(p,q))=some (decide (0 < historyWeightValue p q h)) := by
  simp only [pairPositiveCode,run_compose]
  rw [run_historyWeightCode]
  simp only [Option.bind_some,run_compose,run_fst]
  rw [run_natEqZero]
  simp only [Option.bind_some,run_boolNot]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq]
  exact (Nat.pos_iff_ne_zero.symm).trans (rationalPair_pos (historyWeightValue_nonneg p q h))

def slotRowCode : Expression (.prod .nat (.prod .nat HistoryData)) .bool :=
  both (snd >>> fst) (both fst (snd >>> snd)) >>>
    allRange (both (snd >>> snd) (both (snd >>> fst) fst) >>> pairPositiveCode)
def slotsPositiveCode : Expression (.prod .nat HistoryData) .bool :=
  both fst ident >>> allRange slotRowCode
def prefixPositiveCode : Expression (.prod .nat (.prod .nat HistoryData)) .bool :=
  both (snd >>> fst) (both (snd >>> snd) fst >>> takeCode) >>> slotsPositiveCode
def historyPositiveCode : Expression (.prod .nat HistoryData) .bool :=
  both (snd >>> listLength >>> (both ident (constant 1) >>> add)) ident >>> allRange prefixPositiveCode

lemma run_slotRowCode {n : ℕ} (O : IndependenceOracle n) (p m : ℕ) (h : List (List (Word×Word))) :
    run O slotRowCode (p,(m,h))=some (decide (∀ q < m,0 < historyWeightValue p q h)) := by
  change run O (allRange (a:=.prod .nat HistoryData) _) (m,(p,h))=_
  rw [run_allRange (a:=.prod .nat HistoryData) O _ (fun q u => decide (0 < historyWeightValue u.1 q u.2))]
  · simp
  · intro q u; exact run_pairPositiveCode O u.2 u.1 q
lemma run_slotsPositiveCode {n : ℕ} (O : IndependenceOracle n) (m : ℕ) (h : List (List (Word×Word))) :
    run O slotsPositiveCode (m,h)=some (decide (∀ p < m,∀ q < m,0 < historyWeightValue p q h)) := by
  change run O (allRange slotRowCode) (m,(m,h))=_
  rw [run_allRange (a:=.prod .nat HistoryData) O _ (fun p u => decide (∀ q < u.1,0 < historyWeightValue p q u.2))
    (fun p u => run_slotRowCode O p u.1 u.2)]
  simp
lemma run_prefixPositiveCode {n : ℕ} (O : IndependenceOracle n) (j m : ℕ) (h : List (List (Word×Word))) :
    run O prefixPositiveCode (j,(m,h))=some (decide (∀ p < m,∀ q < m,0 < historyWeightValue p q (h.take j))) := by
  simp only [prefixPositiveCode,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some]
  rw [run_takeCode]
  exact run_slotsPositiveCode O m (h.take j)
lemma run_historyPositiveCode {n : ℕ} (O : IndependenceOracle n) (m : ℕ) (h : List (List (Word×Word))) :
    run O historyPositiveCode (m,h)=some (decide (∀ j ≤ h.length,∀ p < m,∀ q < m,0 < historyWeightValue p q (h.take j))) := by
  simp only [historyPositiveCode,run_compose,run_both,run_snd,run_ident,run_constant,Option.bind_some,Option.map_some]
  rw [run_listLength]
  change run O (allRange prefixPositiveCode) (h.length+1,(m,h))=_
  rw [run_allRange (a:=.prod .nat HistoryData) O _ (fun j u => decide (∀ p < u.1,∀ q < u.1,0 < historyWeightValue p q (u.2.take j)))
    (fun j u => run_prefixPositiveCode O j u.1 u.2)]
  simp only [decide_eq_true_eq,Nat.lt_add_one_iff]
end Expression

lemma rationalHistory_inactive {Γ X : Type*} [DecidableEq Γ] (gs : List (Γ×Γ)) (s : X → List (Set Γ))
    (h : List X) (p q : Γ×Γ) (hp : ¬(p∈gs ∧ q∈gs ∧ p≠q)) : rationalHistory gs s h p q=4 := by
  have hh : ∀ (l : List X) (w : (Γ×Γ) → (Γ×Γ) → ℚ),
      (l.foldl (fun w x => rationalLearn gs w (s x)) w) p q=w p q := by
    intro l
    induction l with
    | nil => intro w; rfl
    | cons x l ih => intro w; rw [List.foldl_cons,ih]; simp [rationalLearn,hp]
  exact hh h _
lemma rationalHistoryPositive_slots {n N : ℕ} (h : List (PhaseSample n N)) :
    rationalHistoryPositive n N h ↔ ∀ j ≤ h.length,∀ p q : Fin n,0 < rationalStored n N h j (slotPair p) (slotPair q) := by
  constructor
  · intro hh j hj p q; exact hh j hj _ _
  · intro hh j hj p q
    by_cases hpq : p∈pairedSlots n ∧ q∈pairedSlots n ∧ p≠q
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hpq.1
      obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hpq.2.1
      exact hh j hj a b
    · change 0 < rationalHistory _ _ _ p q
      have hz := rationalHistory_inactive (pairedSlots n) (observedSets n N) (h.take j) p q hpq
      rw [hz]; norm_num
lemma historyPositiveCode_source {n N : ℕ} (O : IndependenceOracle n) (h : List (PhaseSample n N)) :
    run O Expression.historyPositiveCode (n,historyEncode (h.map (observedSets n N)))=
      some (decide (rationalHistoryPositive n N h)) := by
  rw [Expression.run_historyPositiveCode]
  congr 1
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  rw [rationalHistoryPositive_slots]
  have hlen : (historyEncode (h.map (observedSets n N))).length=h.length := by simp [historyEncode]
  rw [hlen]
  constructor
  · intro hp j hj p q
    have hh := hp j hj p.val p.isLt q.val q.isLt
    rw [historyEncode_take,historyWeight_source,←List.map_take,rationalHistory_map] at hh
    exact hh
  · intro hp j hj p hp' q hq'
    rw [historyEncode_take,historyWeight_source (p:=⟨p,hp'⟩) (r:=⟨q,hq'⟩),←List.map_take,rationalHistory_map]
    exact hp j hj ⟨p,hp'⟩ ⟨q,hq'⟩
end MachineCode

namespace DrawTree
lemma Reindexed.lift_map {A B : Type*} (f : A → B) (t : DrawTree A) (u : DrawTree B)
    (h : Reindexed (t.map f) u) : ∃ v, Reindexed t v ∧ v.map f=u := by
  classical
  induction t generalizing u with
  | leaf a =>
    cases h
    exact ⟨.leaf a,.leaf a,rfl⟩
  | draw w k ih =>
    cases h with
    | draw _ _ l e hh =>
      choose v hv he using fun i => ih i (l (e i)) (hh i)
      refine ⟨.draw w (fun i => v (e.symm i)),.draw w k _ e (by intro i; simpa using hv i),?_⟩
      simp only [DrawTree.map,DrawTree.bind] at he ⊢
      congr 1
      funext i
      simpa using he (e.symm i)
end DrawTree
namespace MachineCode

open Expression
namespace Effect
lemma law_unmap {n : ℕ} (O : IndependenceOracle n) {A B : Type*} {a b}
    (p : Effect a b) (e : B → Value b) (x : Value a) (t : DrawTree A) (f : A → B)
    (h : RealizesLaw O p e x (t.map f)) : RealizesLaw O p (e ∘ f) x t := by
  rcases h with ⟨u,hu,hp⟩
  obtain ⟨v,hv,rfl⟩ := hu.lift_map f t u
  refine ⟨v,hv,fun bank => ?_⟩
  simpa only [bankEval_map,Option.map_map,Function.comp_def] using hp bank

def sampleTick {a} (p : Effect a a) : Effect (.prod (.list a) a) (.prod (.list a) a) :=
  letIn (precompose snd p) (pure (both (both (fst >>> snd) (fst >>> fst) >>> cons) snd))
def sampleFinish {a} : Expression (.prod (.list a) a) (.list a) :=
  both (fst >>> listReverse) (both snd (constant []) >>> cons) >>> listAppend
def sampleCode {a} (p : Effect a a) : Effect (.prod .nat a) (.list a) :=
  precompose (both fst (both (constant []) snd)) (map (repeatCode (sampleTick p)) sampleFinish)

def sampleTickTree {X : Type*} (f : X → DrawTree X) (s : List X × X) : DrawTree (List X × X) :=
  (f s.2).map (fun y => (s.2::s.1,y))
lemma sampleRepeat_finish {X : Type*} (f : X → DrawTree X) (k : ℕ) (acc : List X) (x : X) :
    (treeRepeat (sampleTickTree f) k (acc,x)).map (fun s => s.1.reverse++[s.2])=
      (DrawTree.sample f k x).map (fun v => acc.reverse++v.toList) := by
  induction k generalizing acc x with
  | zero => rfl
  | succ k ih =>
    simp only [treeRepeat,sampleTickTree,DrawTree.map_bind,DrawTree.bind_map,DrawTree.sample]
    congr 1
    funext y
    rw [ih]
    change (DrawTree.sample f k y).map (fun v => (x::acc).reverse++v.toList)=
      ((DrawTree.sample f k y).map (fun v => (x,v))).map (fun v : X × FiniteChain.Sample X k => acc.reverse++v.1::v.2.toList)
    rw [DrawTree.map_map]
    congr 1
    funext v
    simp [List.reverse_cons,List.append_assoc]

lemma law_sampleTick {n : ℕ} (O : IndependenceOracle n) {X : Type*} {a}
    (p : Effect a a) (e : X → Value a) (f : X → DrawTree X)
    (hp : ∀ x,RealizesLaw O p e (e x) (f x)) (s : List X × X) :
    RealizesLaw O (sampleTick p) (fun u => (u.1.map e,e u.2)) (s.1.map e,e s.2) (sampleTickTree f s) := by
  unfold sampleTick sampleTickTree DrawTree.map
  apply law_letIn O (a:=.prod (.list a) a) (b:=a) (c:=.prod (.list a) a) _ _ e _ _ _ _
  · exact law_precompose O snd p _ _ _ _ rfl (hp s.2)
  · intro y
    exact (realizes_pure O _ _ _ (s.2::s.1,y) rfl).law

lemma law_sample {n : ℕ} (O : IndependenceOracle n) {X : Type*} {a}
    (p : Effect a a) (e : X → Value a) (f : X → DrawTree X)
    (hp : ∀ x,RealizesLaw O p e (e x) (f x)) (k : ℕ) (x : X) :
    RealizesLaw O (sampleCode p) (fun v => v.toList.map e) (k,e x) (DrawTree.sample f k x) := by
  apply law_unmap O (a:=.prod .nat a) (b:=.list a) (sampleCode p)
    (fun l : List X => l.map e) (k,e x) (DrawTree.sample f k x) (fun v => v.toList)
  unfold sampleCode
  apply law_precompose O _ _ _ _ (k,(([] : List (Value a)),e x)) _ rfl
  have he := sampleRepeat_finish f k [] x
  simp only [List.reverse_nil,List.nil_append] at he
  rw [←he]
  apply law_map O _ _ (fun u : List X × X => (u.1.map e,e u.2)) _ _ _ _
  · exact law_repeat O (sampleTick p) _ _ (law_sampleTick O p e f hp) k ([],x)
  · intro u
    simp only [sampleFinish,run_compose,run_both,run_fst,run_snd,run_constant,Option.bind_some,Option.map_some]
    rw [run_listReverse]
    change run O listAppend ((u.1.map e).reverse,[e u.2])=_
    rw [run_listAppend]
    simp
end Effect

section
open Expression
open scoped Classical
abbrev AlgorithmParams : DataType := .prod NN (.prod NN NN)
abbrev PhaseInput : DataType := .prod AlgorithmParams HistoryData
def params (n r N L : ℕ) : Value AlgorithmParams :=
  ((n,r),((N,L),(restartCap n L,20*n^4*(n*(L+1)+2))))
namespace Expression
def mapEach {a b} (p : Expression a b) : Expression (.list a) (.list b) :=
  both ident (constant (b:=.unit) ()) >>> mapWith (fst >>> p)
lemma run_mapEach {n : ℕ} (O : IndependenceOracle n) {a b} (p : Expression a b)
    (f : Value a → Value b) (hp : ∀ x,run O p x=some (f x)) (xs : List (Value a)) :
    run O (mapEach p) xs=some (xs.map f) := by
  change run O (mapWith (c:=.unit) (fst >>> p)) (xs,())=_
  exact run_mapWith (c:=.unit) O _ (fun x _ => f x) (fun x _ => hp x) xs ()
end Expression
namespace Effect
def retainOption {a b} (p : Effect a (Optional b)) : Effect a (Optional (.prod a b)) :=
  letIn p (pure (applyIf (snd >>> fst) (constant (optionalValue (.prod a b) none))
    (both (constant true) (both fst (snd >>> snd)))))
lemma law_retainOption {n : ℕ} (O : IndependenceOracle n) {A : Type*} {a b}
    (p : Effect a (Optional b)) (e : A → Value b) (x : Value a)
    (t : DrawTree (Option A)) (hp : RealizesLaw O p (optionEncode e) x t) :
    RealizesLaw O (retainOption p) (optionEncode (fun y => (x,e y))) x t := by
  unfold retainOption
  rw [←DrawTree.bind_leaf t]
  apply law_letIn O p _ (optionEncode e) _ _ t DrawTree.leaf hp
  intro y
  apply Realizes.law
  apply realizes_pure
  cases y <;> rfl

def phaseRestartPrep : Expression PhaseInput RestartInput :=
  both (fst >>> fst >>> fst) (both (snd >>> listLength)
    (both (both (fst >>> fst >>> snd) snd) (fst >>> snd >>> snd)))
def phaseRestartCode : Effect PhaseInput (Optional StateData) := precompose phaseRestartPrep restartCode
def startCode : Effect PhaseInput (Optional StateData) := map phaseRestartCode (optionMapCode ident)
def phaseStepPrep : Expression (.prod PhaseInput StateData) WeightInput :=
  both (both (both (fst >>> fst >>> fst >>> snd) (fst >>> snd >>> listLength)) (fst >>> snd)) snd
def phaseStepCode : Effect (.prod PhaseInput StateData) StateData := precompose phaseStepPrep storedStepCode

def phaseSamplePrep : Expression (.prod PhaseInput StateData) (.prod .nat (.prod PhaseInput StateData)) :=
  both (both (fst >>> fst >>> snd >>> fst >>> fst) (constant 1) >>> natSub) ident
def phaseSampleCode : Effect (.prod PhaseInput StateData) SampleData :=
  precompose phaseSamplePrep (map (sampleCode (withContext phaseStepCode)) (mapEach snd))
def positiveTest : Expression PhaseInput .bool := both (fst >>> fst >>> fst) snd >>> historyPositiveCode
def phaseCode : Effect PhaseInput (Optional SampleData) :=
  choose positiveTest noneCode (optionBind (retainOption startCode) (someCode phaseSampleCode))
def witnessCode : Effect PhaseInput (Optional StateData) := choose positiveTest noneCode phaseRestartCode
end Effect
variable {n : ℕ} (M₁ M₂ : Matroid (Fin n)) (O : IndependenceOracle n)
    (hO : ExactOracles M₁ M₂ O) (hE₁ : M₁.E=Set.univ) (hE₂ : M₂.E=Set.univ)
    (r N L : ℕ) (h : List (PhaseSample n N)) (hn : 0<n)
local notation "GS" => pairedSlots n
local notation "ctx" => ((params n r N L,historyEncode (h.map (observedSets n N))) : Value PhaseInput)
open Effect
include M₁ M₂ hO hE₁ hE₂
lemma phaseRestartCode_source :
    RealizesLaw O phaseRestartCode (optionEncode (fun x : PlainIndex GS => stateEncode x.val.val)) ctx
      (canonicalRestartTree n hn r O N L h (restartCap n L) h.length) := by
  apply law_precompose O phaseRestartPrep restartCode _ ctx _ _
  · simp only [phaseRestartPrep,params,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some]
    rw [run_listLength]
    simp only [historyEncode,List.length_map]
    rfl
  · exact restartCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn _ _
lemma startCode_source :
    RealizesLaw O startCode (optionEncode (fun x : ChainIndex GS => stateEncode x.val)) ctx
      (canonicalStartTree n hn r O N L h) := by
  apply law_optionMap O phaseRestartCode ident (fun x : PlainIndex GS => stateEncode x.val.val) _ ctx _ Subtype.val
  · exact phaseRestartCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn
  · intro x; rfl
lemma phaseStepCode_source (x : ChainIndex GS) :
    RealizesLaw O phaseStepCode (fun y : ChainIndex GS => stateEncode y.val) (ctx,stateEncode x.val)
      (canonicalStepTree n hn r O N h h.length x) := by
  apply law_precompose O phaseStepPrep storedStepCode _ _ _ _
  · simp only [phaseStepPrep,params,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some]
    rw [run_listLength]
    simp only [historyEncode,List.length_map]
    rfl
  · exact storedStepCode_source M₁ M₂ O hO hE₁ hE₂ r N h h.length hn x
lemma phaseSampleCode_source (x : ChainIndex GS) :
    RealizesLaw O phaseSampleCode (fun v : PhaseSample n N => sampleEncode (observedSets n N v))
      (ctx,stateEncode x.val) (DrawTree.sample (canonicalStepTree n hn r O N h h.length) (N-1) x) := by
  apply law_precompose O phaseSamplePrep _ _ _ _ _
  · simp only [phaseSamplePrep,params,run_both,run_compose,run_fst,run_snd,run_ident,run_constant,Option.bind_some,Option.map_some]
    rw [run_natSub]
    rfl
  · apply law_recode O _ (mapEach snd) (fun v : PhaseSample n N => v.toList.map (fun y => (ctx,stateEncode y.val))) _ _ _
    · exact law_sample O (withContext phaseStepCode) (fun y : ChainIndex GS => (ctx,stateEncode y.val)) _
        (fun y => law_withContext O phaseStepCode _ ctx _ _
          (phaseStepCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn y)) (N-1) x
    · intro v
      rw [run_mapEach O snd Prod.snd (fun _ => rfl)]
      simp only [sampleEncode,observedSets,List.map_map]
      rfl
omit M₁ M₂ hO hE₁ hE₂ in
lemma positiveTest_source : run O positiveTest ctx=some (decide (rationalHistoryPositive n N h)) :=
  historyPositiveCode_source O h
lemma phaseCode_source :
    RealizesLaw O phaseCode (optionEncode (fun v : PhaseSample n N => sampleEncode (observedSets n N v))) ctx
      (canonicalPhaseTree n hn r O N L h) := by
  unfold phaseCode canonicalPhaseTree
  apply law_choose O positiveTest _ _ _ ctx _ (decide (rationalHistoryPositive n N h)) (positiveTest_source O r N L h)
  by_cases hh : rationalHistoryPositive n N h
  · simp only [hh,decide_true,ite_true]
    apply law_optionBind O (retainOption startCode) (someCode phaseSampleCode)
      (fun x : ChainIndex GS => (ctx,stateEncode x.val)) _ ctx _ _
    · exact law_retainOption O startCode _ ctx _ (startCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn)
    · intro x
      exact law_some O phaseSampleCode _ _ _ (phaseSampleCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn x)
  · simp only [hh,decide_false,Bool.false_eq_true,ite_false]
    exact law_none (a:=PhaseInput) O _ ctx
lemma witnessCode_source :
    RealizesLaw O witnessCode (optionEncode (fun x : PlainIndex GS => stateEncode x.val.val)) ctx
      (canonicalWitnessTree n hn r O N L h) := by
  unfold witnessCode canonicalWitnessTree
  apply law_choose O positiveTest _ _ _ ctx _ (decide (rationalHistoryPositive n N h)) (positiveTest_source O r N L h)
  by_cases hh : rationalHistoryPositive n N h
  · simp only [hh,decide_true,ite_true]
    exact phaseRestartCode_source M₁ M₂ O hO hE₁ hE₂ r N L h hn
  · simp only [hh,decide_false,Bool.false_eq_true,ite_false]
    exact law_none (a:=PhaseInput) O _ ctx
end

open Expression
namespace Expression
lemma run_mapWith_source {n : ℕ} (O : IndependenceOracle n) {X : Type*} {a b c}
    (p : Expression (.prod a c) b) (e : X → Value a) (f : X → Value b) (ctx : Value c)
    (hp : ∀ x,run O p (e x,ctx)=some (f x)) (xs : List X) :
    run O (mapWith p) (xs.map e,ctx)=some (xs.map f) := by
  have hs : ∀ x (acc : List (Value b)),run O (mapStep p) (e x,(acc,ctx))=some (f x::acc,ctx) := by
    intro x acc
    simp only [mapStep,run_both,run_compose,run_fst,run_snd,Option.bind_some,Option.map_some]
    rw [hp]
    rfl
  have hf : ∀ (ys : List X) (acc : List (Value b)),
      foldValue (run O (mapStep p)) (ys.map e) (acc,ctx)=some ((ys.map f).reverse++acc,ctx) := by
    intro ys
    induction ys with
    | nil => intro acc; rfl
    | cons x ys ih => intro acc; simp [foldValue,hs,ih,List.append_assoc]
  simp only [mapWith,run_both,run_compose,run_fst,run_snd,run_constant,Option.bind_some,Option.map_some]
  change (foldValue (run O (mapStep p)) (xs.map e) ([],ctx)).bind (fun z => run O listReverse z.1)=_
  rw [hf,Option.bind_some,run_listReverse]
  simp

def ratSumCode : Expression (.list NN) NN := both ident (constant (b:=NN) (0,1)) >>> fold ratAdd
def ratProductCode : Expression (.list NN) NN := both ident (constant (b:=NN) (1,1)) >>> fold ratMul
lemma run_ratSumCode {n : ℕ} (O : IndependenceOracle n) (xs : List ℚ) (hx : ∀ q∈xs,0≤q) :
    run O ratSumCode (xs.map rationalPair)=some (rationalPair xs.sum) := by
  have hf : ∀ (ys : List ℚ), (∀ q∈ys,0≤q) → ∀ q,0≤q →
      foldValue (run O ratAdd) (ys.map rationalPair) (rationalPair q)=some (rationalPair (q+ys.sum)) := by
    intro ys
    induction ys with
    | nil => intro hy q hq; simp [foldValue]
    | cons y ys ih =>
      intro hy q hq
      rw [List.map_cons,foldValue,run_ratAdd O y q (hy y (by simp)) hq,Option.bind_some]
      rw [ih (fun z hz => hy z (by simp [hz])) (y+q) (add_nonneg (hy y (by simp)) hq)]
      simp [add_left_comm,add_assoc]
  change foldValue (run O ratAdd) (xs.map rationalPair) (rationalPair 0)=_
  simpa using hf xs hx 0 (le_refl 0)
lemma run_ratProductCode {n : ℕ} (O : IndependenceOracle n) (xs : List ℚ) (hx : ∀ q∈xs,0≤q) :
    run O ratProductCode (xs.map rationalPair)=some (rationalPair xs.prod) := by
  have hf : ∀ (ys : List ℚ), (∀ q∈ys,0≤q) → ∀ q,0≤q →
      foldValue (run O ratMul) (ys.map rationalPair) (rationalPair q)=some (rationalPair (q*ys.prod)) := by
    intro ys
    induction ys with
    | nil => intro hy q hq; simp [foldValue]
    | cons y ys ih =>
      intro hy q hq
      rw [List.map_cons,foldValue,run_ratMul O y q (hy y (by simp)) hq,Option.bind_some]
      rw [ih (fun z hz => hy z (by simp [hz])) (y*q) (mul_nonneg (hy y (by simp)) hq)]
      simp [mul_left_comm,mul_assoc]
  change foldValue (run O ratMul) (xs.map rationalPair) (rationalPair 1)=_
  simpa using hf xs hx 1 (by norm_num)

def natRatCode : Expression .nat NN := both ident (constant 1) >>> normalizeRat
lemma run_natRatCode {n : ℕ} (O : IndependenceOracle n) (k : ℕ) :
    run O natRatCode k=some (rationalPair (k:ℚ)) := by
  change run O normalizeRat (k,1)=_
  simpa using run_normalizeRat_pair O k 1
end Expression

lemma bits_length_add_max (a b : ℕ) : (a+b).bits.length≤ max a.bits.length b.bits.length+1 := by
  simp only [Nat.size_eq_bits_len]
  apply Nat.size_le.mpr
  have ha := (Nat.lt_size_self a).trans_le (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_left a.size b.size))
  have hb := (Nat.lt_size_self b).trans_le (Nat.pow_le_pow_right (by decide : 1≤2) (Nat.le_max_right a.size b.size))
  rw [pow_succ]
  omega

def pairHeight (p : ℕ × ℕ) : ℕ := max 1 (max p.1.bits.length p.2.bits.length)
lemma pairHeight_pos (p : ℕ × ℕ) : 1≤pairHeight p := Nat.le_max_left _ _
lemma pairHeight_fst (p : ℕ × ℕ) : p.1.bits.length≤pairHeight p := (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
lemma pairHeight_snd (p : ℕ × ℕ) : p.2.bits.length≤pairHeight p := (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
lemma width_le_pairHeight (p : ℕ × ℕ) : width (a:=NN) p≤4*pairHeight p := by
  obtain ⟨a,b⟩ := p
  have h₀ := pairHeight_pos (a,b)
  have h₁ := pairHeight_fst (a,b)
  have h₂ := pairHeight_snd (a,b)
  dsimp only [Prod.fst,Prod.snd] at h₁ h₂
  rw [width_pair (a:=.nat) (b:=.nat),width_nat,width_nat]
  omega
lemma pairHeight_le_width (p : ℕ × ℕ) : pairHeight p≤width (a:=NN) p := by
  obtain ⟨a,b⟩ := p
  simp only [pairHeight,width_pair (a:=.nat) (b:=.nat),width_nat]
  omega
lemma pairHeight_normalize (a b : ℕ) : pairHeight (normalizePair a b)≤pairHeight (a,b) := by
  by_cases hb : b=0
  · subst b
    simp [normalizePair,pairHeight]
  · rw [normalizePair,if_neg hb]
    have h₁ := bits_length_mono (Nat.div_le_self a (Nat.gcd a b))
    have h₂ := bits_length_mono (Nat.div_le_self b (Nat.gcd a b))
    dsimp [pairHeight]
    omega
lemma pairHeight_ratAdd_raw (a b c d : ℕ) :
    pairHeight (normalizePair (a*d+c*b) (b*d))≤pairHeight (a,b)+pairHeight (c,d)+1 := by
  apply (pairHeight_normalize _ _).trans
  have h₁ := bits_length_mul a d
  have h₂ := bits_length_mul c b
  have h₃ := bits_length_mul b d
  have h₄ := bits_length_add_max (a*d) (c*b)
  have ha := pairHeight_fst (a,b)
  have hb := pairHeight_snd (a,b)
  have hc := pairHeight_fst (c,d)
  have hd := pairHeight_snd (c,d)
  dsimp only [pairHeight] at *
  omega
lemma pairHeight_ratMul_raw (a b c d : ℕ) :
    pairHeight (normalizePair (a*c) (b*d))≤pairHeight (a,b)+pairHeight (c,d) := by
  apply (pairHeight_normalize _ _).trans
  have h₁ := bits_length_mul a c
  have h₂ := bits_length_mul b d
  have ha := pairHeight_fst (a,b)
  have hb := pairHeight_snd (a,b)
  have hc := pairHeight_fst (c,d)
  have hd := pairHeight_snd (c,d)
  have hp := pairHeight_pos (a,b)
  dsimp only [pairHeight] at *
  omega
lemma run_ratAdd_height {n : ℕ} (O : IndependenceOracle n) (p q y : ℕ×ℕ)
    (hy : run O ratAdd (p,q)=some y) : pairHeight y≤ pairHeight p+pairHeight q+1 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  rw [run_ratAdd_raw] at hy
  cases hy
  exact pairHeight_ratAdd_raw _ _ _ _
lemma run_ratMul_height {n : ℕ} (O : IndependenceOracle n) (p q y : ℕ×ℕ)
    (hy : run O ratMul (p,q)=some y) : pairHeight y≤ pairHeight p+pairHeight q+1 := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,d⟩ := q
  rw [run_ratMul_raw] at hy
  cases hy
  have hh := pairHeight_ratMul_raw a b c d
  omega
lemma fold_pairHeight {n : ℕ} (O : IndependenceOracle n) (p : Expression (.prod NN NN) NN)
    (hp : ∀ x z y,run O p (x,z)=some y → pairHeight y≤pairHeight x+pairHeight z+1)
    (xs : List (ℕ×ℕ)) (z y : ℕ×ℕ) (hy : foldValue (run O p) xs z=some y) :
    pairHeight y≤pairHeight z+width (a:=.list NN) xs := by
  induction xs generalizing z with
  | nil => cases hy; simp
  | cons x xs ih =>
    rw [foldValue] at hy
    cases he : run O p (x,z) with
    | none => simp [he] at hy
    | some w =>
      simp only [he,Option.bind_some] at hy
      have hw := hp x z w he
      have hh := ih w hy
      have hx := pairHeight_le_width x
      rw [width_cons (a:=NN)]
      omega
lemma controlled_pairFold (p : Expression (.prod NN NN) NN) (hp : Controlled p)
    (hg : ∀ {n : ℕ} (O : IndependenceOracle n) (x z y : ℕ×ℕ),
      run O p (x,z)=some y → pairHeight y≤pairHeight x+pairHeight z+1) : Controlled (.fold p) := by
  apply controlled_fold p hp (.mul (.constant 4) .input)
  intro n O xs z pre post he y hy
  have hh := fold_pairHeight O p (hg O) pre z y hy
  have hb := width_le_pairHeight y
  have hz := pairHeight_le_width z
  have hpre : width (a:=.list NN) pre≤width (a:=.list NN) xs := by rw [he,width_list_append]; omega
  simp only [SizePolynomial.eval,width_pair (a:=.list NN) (b:=NN)]
  omega
lemma controlled_ratSum : Controlled ratSumCode := by
  unfold ratSumCode
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · exact controlled_pairFold ratAdd controlled_ratAdd run_ratAdd_height
lemma controlled_ratProduct : Controlled ratProductCode := by
  unfold ratProductCode
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
  · exact controlled_pairFold ratMul controlled_ratMul run_ratMul_height


lemma controlled_boolXor : Controlled boolXor := by unfold boolXor; repeat first
                                                                      | assumption
                                                                      | exact controlled_atomic _ trivial
                                                                      | exact controlled_wordRange
                                                                      | exact controlled_boolNot
                                                                      | exact controlled_boolAnd
                                                                      | exact controlled_boolOr
                                                                      | exact controlled_natEqual
                                                                      | exact controlled_natEqZero
                                                                      | exact controlled_natSub
                                                                      | exact controlled_natDiv
                                                                      | exact controlled_natMod
                                                                      | exact controlled_natDivRem
                                                                      | exact controlled_swap
                                                                      | exact controlled_listLength
                                                                      | exact controlled_wordLength
                                                                      | exact controlled_fromList
                                                                      | exact controlled_listReverse
                                                                      | exact controlled_listAppend
                                                                      | exact controlled_productCode
                                                                      | exact controlled_wordGet
                                                                      | exact controlled_wordNot
                                                                      | exact controlled_wordCount
                                                                      | exact controlled_deficiency
                                                                      | exact controlled_listAll
                                                                      | exact controlled_splitAt
                                                                      | exact controlled_take
                                                                      | exact controlled_drop
                                                                      | exact controlled_headD
                                                                      | exact controlled_getD
                                                                      | exact controlled_normalizeRat
                                                                      | exact controlled_ratAdd
                                                                      | exact controlled_ratMul
                                                                      | exact controlled_ratDiv
                                                                      | exact controlled_ratLess
                                                                      | exact controlled_ratMinOne
                                                                      | exact controlled_ratSum
                                                                      | exact controlled_ratProduct
                                                                      | apply controlled_mapWith
                                                                      | apply controlled_filterWith
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn
lemma controlled_singleAt : Controlled singleAt := by unfold singleAt boolXor; repeat first
                                                                                 | assumption
                                                                                 | exact controlled_atomic _ trivial
                                                                                 | exact controlled_wordRange
                                                                                 | exact controlled_boolNot
                                                                                 | exact controlled_boolAnd
                                                                                 | exact controlled_boolOr
                                                                                 | exact controlled_natEqual
                                                                                 | exact controlled_natEqZero
                                                                                 | exact controlled_natSub
                                                                                 | exact controlled_natDiv
                                                                                 | exact controlled_natMod
                                                                                 | exact controlled_natDivRem
                                                                                 | exact controlled_swap
                                                                                 | exact controlled_listLength
                                                                                 | exact controlled_wordLength
                                                                                 | exact controlled_fromList
                                                                                 | exact controlled_listReverse
                                                                                 | exact controlled_listAppend
                                                                                 | exact controlled_productCode
                                                                                 | exact controlled_wordGet
                                                                                 | exact controlled_wordNot
                                                                                 | exact controlled_wordCount
                                                                                 | exact controlled_deficiency
                                                                                 | exact controlled_listAll
                                                                                 | exact controlled_splitAt
                                                                                 | exact controlled_take
                                                                                 | exact controlled_drop
                                                                                 | exact controlled_headD
                                                                                 | exact controlled_getD
                                                                                 | exact controlled_normalizeRat
                                                                                 | exact controlled_ratAdd
                                                                                 | exact controlled_ratMul
                                                                                 | exact controlled_ratDiv
                                                                                 | exact controlled_ratLess
                                                                                 | exact controlled_ratMinOne
                                                                                 | exact controlled_ratSum
                                                                                 | exact controlled_ratProduct
                                                                                 | apply controlled_mapWith
                                                                                 | apply controlled_filterWith
                                                                                 | apply controlled_onLeft
                                                                                 | apply controlled_onRight
                                                                                 | apply controlled_letIn
                                                                                 | apply controlled_applyIf
                                                                                 | apply controlled_compose
                                                                                 | apply controlled_both
                                                                                 | apply controlled_branch
                                                                                 | apply controlled_compose
                                                                                 | apply controlled_both
                                                                                 | apply controlled_branch
                                                                                 | apply controlled_applyIf
                                                                                 | apply controlled_onLeft
                                                                                 | apply controlled_onRight
                                                                                 | apply controlled_letIn
lemma controlled_fullAt : Controlled fullAt := by unfold fullAt; repeat first
                                                                   | assumption
                                                                   | exact controlled_atomic _ trivial
                                                                   | exact controlled_wordRange
                                                                   | exact controlled_boolNot
                                                                   | exact controlled_boolAnd
                                                                   | exact controlled_boolOr
                                                                   | exact controlled_natEqual
                                                                   | exact controlled_natEqZero
                                                                   | exact controlled_natSub
                                                                   | exact controlled_natDiv
                                                                   | exact controlled_natMod
                                                                   | exact controlled_natDivRem
                                                                   | exact controlled_swap
                                                                   | exact controlled_listLength
                                                                   | exact controlled_wordLength
                                                                   | exact controlled_fromList
                                                                   | exact controlled_listReverse
                                                                   | exact controlled_listAppend
                                                                   | exact controlled_productCode
                                                                   | exact controlled_wordGet
                                                                   | exact controlled_wordNot
                                                                   | exact controlled_wordCount
                                                                   | exact controlled_deficiency
                                                                   | exact controlled_listAll
                                                                   | exact controlled_splitAt
                                                                   | exact controlled_take
                                                                   | exact controlled_drop
                                                                   | exact controlled_headD
                                                                   | exact controlled_getD
                                                                   | exact controlled_normalizeRat
                                                                   | exact controlled_ratAdd
                                                                   | exact controlled_ratMul
                                                                   | exact controlled_ratDiv
                                                                   | exact controlled_ratLess
                                                                   | exact controlled_ratMinOne
                                                                   | exact controlled_ratSum
                                                                   | exact controlled_ratProduct
                                                                   | apply controlled_mapWith
                                                                   | apply controlled_filterWith
                                                                   | apply controlled_onLeft
                                                                   | apply controlled_onRight
                                                                   | apply controlled_letIn
                                                                   | apply controlled_applyIf
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
                                                                   | apply controlled_compose
                                                                   | apply controlled_both
                                                                   | apply controlled_branch
                                                                   | apply controlled_applyIf
                                                                   | apply controlled_onLeft
                                                                   | apply controlled_onRight
                                                                   | apply controlled_letIn
lemma controlled_emptyAt : Controlled emptyAt := by unfold emptyAt; repeat first
                                                                      | assumption
                                                                      | exact controlled_atomic _ trivial
                                                                      | exact controlled_wordRange
                                                                      | exact controlled_boolNot
                                                                      | exact controlled_boolAnd
                                                                      | exact controlled_boolOr
                                                                      | exact controlled_natEqual
                                                                      | exact controlled_natEqZero
                                                                      | exact controlled_natSub
                                                                      | exact controlled_natDiv
                                                                      | exact controlled_natMod
                                                                      | exact controlled_natDivRem
                                                                      | exact controlled_swap
                                                                      | exact controlled_listLength
                                                                      | exact controlled_wordLength
                                                                      | exact controlled_fromList
                                                                      | exact controlled_listReverse
                                                                      | exact controlled_listAppend
                                                                      | exact controlled_productCode
                                                                      | exact controlled_wordGet
                                                                      | exact controlled_wordNot
                                                                      | exact controlled_wordCount
                                                                      | exact controlled_deficiency
                                                                      | exact controlled_listAll
                                                                      | exact controlled_splitAt
                                                                      | exact controlled_take
                                                                      | exact controlled_drop
                                                                      | exact controlled_headD
                                                                      | exact controlled_getD
                                                                      | exact controlled_normalizeRat
                                                                      | exact controlled_ratAdd
                                                                      | exact controlled_ratMul
                                                                      | exact controlled_ratDiv
                                                                      | exact controlled_ratLess
                                                                      | exact controlled_ratMinOne
                                                                      | exact controlled_ratSum
                                                                      | exact controlled_ratProduct
                                                                      | apply controlled_mapWith
                                                                      | apply controlled_filterWith
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_compose
                                                                      | apply controlled_both
                                                                      | apply controlled_branch
                                                                      | apply controlled_applyIf
                                                                      | apply controlled_onLeft
                                                                      | apply controlled_onRight
                                                                      | apply controlled_letIn
lemma controlled_plainCode : Controlled plainCode := by
  have hs := controlled_singleAt
  unfold plainCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_defectAt : Controlled defectAt := by
  have h₁ := controlled_singleAt
  have h₂ := controlled_fullAt
  have h₃ := controlled_emptyAt
  unfold defectAt
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_defectCode : Controlled defectCode := by
  have hd := controlled_defectAt
  unfold defectCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_countWith {a b : DataType} (p : Expression (.prod a b) .bool) (hp : Controlled p) :
    Controlled (countWith p) := by unfold countWith; repeat first
                                                       | assumption
                                                       | exact controlled_atomic _ trivial
                                                       | exact controlled_wordRange
                                                       | exact controlled_boolNot
                                                       | exact controlled_boolAnd
                                                       | exact controlled_boolOr
                                                       | exact controlled_natEqual
                                                       | exact controlled_natEqZero
                                                       | exact controlled_natSub
                                                       | exact controlled_natDiv
                                                       | exact controlled_natMod
                                                       | exact controlled_natDivRem
                                                       | exact controlled_swap
                                                       | exact controlled_listLength
                                                       | exact controlled_wordLength
                                                       | exact controlled_fromList
                                                       | exact controlled_listReverse
                                                       | exact controlled_listAppend
                                                       | exact controlled_productCode
                                                       | exact controlled_wordGet
                                                       | exact controlled_wordNot
                                                       | exact controlled_wordCount
                                                       | exact controlled_deficiency
                                                       | exact controlled_listAll
                                                       | exact controlled_splitAt
                                                       | exact controlled_take
                                                       | exact controlled_drop
                                                       | exact controlled_headD
                                                       | exact controlled_getD
                                                       | exact controlled_normalizeRat
                                                       | exact controlled_ratAdd
                                                       | exact controlled_ratMul
                                                       | exact controlled_ratDiv
                                                       | exact controlled_ratLess
                                                       | exact controlled_ratMinOne
                                                       | exact controlled_ratSum
                                                       | exact controlled_ratProduct
                                                       | apply controlled_mapWith
                                                       | apply controlled_filterWith
                                                       | apply controlled_onLeft
                                                       | apply controlled_onRight
                                                       | apply controlled_letIn
                                                       | apply controlled_applyIf
                                                       | apply controlled_compose
                                                       | apply controlled_both
                                                       | apply controlled_branch
                                                       | apply controlled_compose
                                                       | apply controlled_both
                                                       | apply controlled_branch
                                                       | apply controlled_applyIf
                                                       | apply controlled_onLeft
                                                       | apply controlled_onRight
                                                       | apply controlled_letIn
lemma controlled_countPlain : Controlled countPlainCode := by
  have hp := controlled_plainCode
  unfold countPlainCode
  apply controlled_compose
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | exact controlled_wordRange
      | exact controlled_boolNot
      | exact controlled_boolAnd
      | exact controlled_boolOr
      | exact controlled_natEqual
      | exact controlled_natEqZero
      | exact controlled_natSub
      | exact controlled_natDiv
      | exact controlled_natMod
      | exact controlled_natDivRem
      | exact controlled_swap
      | exact controlled_listLength
      | exact controlled_wordLength
      | exact controlled_fromList
      | exact controlled_listReverse
      | exact controlled_listAppend
      | exact controlled_productCode
      | exact controlled_wordGet
      | exact controlled_wordNot
      | exact controlled_wordCount
      | exact controlled_deficiency
      | exact controlled_listAll
      | exact controlled_splitAt
      | exact controlled_take
      | exact controlled_drop
      | exact controlled_headD
      | exact controlled_getD
      | exact controlled_normalizeRat
      | exact controlled_ratAdd
      | exact controlled_ratMul
      | exact controlled_ratDiv
      | exact controlled_ratLess
      | exact controlled_ratMinOne
      | exact controlled_ratSum
      | exact controlled_ratProduct
      | apply controlled_mapWith
      | apply controlled_filterWith
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn
      | apply controlled_applyIf
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_applyIf
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn
  · apply controlled_countWith; repeat first
                                  | assumption
                                  | exact controlled_atomic _ trivial
                                  | exact controlled_wordRange
                                  | exact controlled_boolNot
                                  | exact controlled_boolAnd
                                  | exact controlled_boolOr
                                  | exact controlled_natEqual
                                  | exact controlled_natEqZero
                                  | exact controlled_natSub
                                  | exact controlled_natDiv
                                  | exact controlled_natMod
                                  | exact controlled_natDivRem
                                  | exact controlled_swap
                                  | exact controlled_listLength
                                  | exact controlled_wordLength
                                  | exact controlled_fromList
                                  | exact controlled_listReverse
                                  | exact controlled_listAppend
                                  | exact controlled_productCode
                                  | exact controlled_wordGet
                                  | exact controlled_wordNot
                                  | exact controlled_wordCount
                                  | exact controlled_deficiency
                                  | exact controlled_listAll
                                  | exact controlled_splitAt
                                  | exact controlled_take
                                  | exact controlled_drop
                                  | exact controlled_headD
                                  | exact controlled_getD
                                  | exact controlled_normalizeRat
                                  | exact controlled_ratAdd
                                  | exact controlled_ratMul
                                  | exact controlled_ratDiv
                                  | exact controlled_ratLess
                                  | exact controlled_ratMinOne
                                  | exact controlled_ratSum
                                  | exact controlled_ratProduct
                                  | apply controlled_mapWith
                                  | apply controlled_filterWith
                                  | apply controlled_onLeft
                                  | apply controlled_onRight
                                  | apply controlled_letIn
                                  | apply controlled_applyIf
                                  | apply controlled_compose
                                  | apply controlled_both
                                  | apply controlled_branch
                                  | apply controlled_compose
                                  | apply controlled_both
                                  | apply controlled_branch
                                  | apply controlled_applyIf
                                  | apply controlled_onLeft
                                  | apply controlled_onRight
                                  | apply controlled_letIn
lemma controlled_countDefect : Controlled countDefectCode := by
  have hp := controlled_defectCode
  unfold countDefectCode
  apply controlled_countWith
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_learningRatio : Controlled learningRatioCode := by
  have h₁ := controlled_countPlain
  have h₂ := controlled_countDefect
  unfold learningRatioCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_weightStep : Controlled weightStep := by
  have h := controlled_learningRatio
  unfold weightStep
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma polySafe_indexPairs : PolySafe indexPairs (fun S x => x≤S) := by
  unfold indexPairs
  exact polySafe_post _ _ _ (polySafe_both _ _ _ polySafe_rangeCode polySafe_rangeCode) controlled_productCode
lemma controlled_wordIndexPairs : Controlled (wordLength >>> indexPairs) := by
  apply polySafe_controlled
  apply polySafe_compose _ _ _ (fun S k => k≤S)
    (polySafe_of_controlled _ controlled_wordLength _ .input (by intros; assumption)) polySafe_indexPairs
  intro n O S x hx y hy
  rw [run_wordLength] at hy
  cases hy
  exact hx
lemma controlled_defectPairs : Controlled defectPairsCode := by
  have h := controlled_wordIndexPairs
  have hd := controlled_defectCode
  unfold defectPairsCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_chainCode : Controlled chainCode := by
  have h₁ := controlled_plainCode
  have h₂ := controlled_defectPairs
  unfold chainCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_updateAt : Controlled updateAt := by unfold updateAt; repeat first
                                                                         | assumption
                                                                         | exact controlled_atomic _ trivial
                                                                         | exact controlled_wordRange
                                                                         | exact controlled_boolNot
                                                                         | exact controlled_boolAnd
                                                                         | exact controlled_boolOr
                                                                         | exact controlled_natEqual
                                                                         | exact controlled_natEqZero
                                                                         | exact controlled_natSub
                                                                         | exact controlled_natDiv
                                                                         | exact controlled_natMod
                                                                         | exact controlled_natDivRem
                                                                         | exact controlled_swap
                                                                         | exact controlled_listLength
                                                                         | exact controlled_wordLength
                                                                         | exact controlled_fromList
                                                                         | exact controlled_listReverse
                                                                         | exact controlled_listAppend
                                                                         | exact controlled_productCode
                                                                         | exact controlled_wordGet
                                                                         | exact controlled_wordNot
                                                                         | exact controlled_wordCount
                                                                         | exact controlled_deficiency
                                                                         | exact controlled_listAll
                                                                         | exact controlled_splitAt
                                                                         | exact controlled_take
                                                                         | exact controlled_drop
                                                                         | exact controlled_headD
                                                                         | exact controlled_getD
                                                                         | exact controlled_normalizeRat
                                                                         | exact controlled_ratAdd
                                                                         | exact controlled_ratMul
                                                                         | exact controlled_ratDiv
                                                                         | exact controlled_ratLess
                                                                         | exact controlled_ratMinOne
                                                                         | exact controlled_ratSum
                                                                         | exact controlled_ratProduct
                                                                         | apply controlled_mapWith
                                                                         | apply controlled_filterWith
                                                                         | apply controlled_onLeft
                                                                         | apply controlled_onRight
                                                                         | apply controlled_letIn
                                                                         | apply controlled_applyIf
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
                                                                         | apply controlled_applyIf
                                                                         | apply controlled_onLeft
                                                                         | apply controlled_onRight
                                                                         | apply controlled_letIn
lemma controlled_updateWord : Controlled updateWord := by
  have h := controlled_updateAt
  unfold updateWord
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_splitWord : Controlled splitWord := by unfold splitWord; repeat first
                                                                            | assumption
                                                                            | exact controlled_atomic _ trivial
                                                                            | exact controlled_wordRange
                                                                            | exact controlled_boolNot
                                                                            | exact controlled_boolAnd
                                                                            | exact controlled_boolOr
                                                                            | exact controlled_natEqual
                                                                            | exact controlled_natEqZero
                                                                            | exact controlled_natSub
                                                                            | exact controlled_natDiv
                                                                            | exact controlled_natMod
                                                                            | exact controlled_natDivRem
                                                                            | exact controlled_swap
                                                                            | exact controlled_listLength
                                                                            | exact controlled_wordLength
                                                                            | exact controlled_fromList
                                                                            | exact controlled_listReverse
                                                                            | exact controlled_listAppend
                                                                            | exact controlled_productCode
                                                                            | exact controlled_wordGet
                                                                            | exact controlled_wordNot
                                                                            | exact controlled_wordCount
                                                                            | exact controlled_deficiency
                                                                            | exact controlled_listAll
                                                                            | exact controlled_splitAt
                                                                            | exact controlled_take
                                                                            | exact controlled_drop
                                                                            | exact controlled_headD
                                                                            | exact controlled_getD
                                                                            | exact controlled_normalizeRat
                                                                            | exact controlled_ratAdd
                                                                            | exact controlled_ratMul
                                                                            | exact controlled_ratDiv
                                                                            | exact controlled_ratLess
                                                                            | exact controlled_ratMinOne
                                                                            | exact controlled_ratSum
                                                                            | exact controlled_ratProduct
                                                                            | apply controlled_mapWith
                                                                            | apply controlled_filterWith
                                                                            | apply controlled_onLeft
                                                                            | apply controlled_onRight
                                                                            | apply controlled_letIn
                                                                            | apply controlled_applyIf
                                                                            | apply controlled_compose
                                                                            | apply controlled_both
                                                                            | apply controlled_branch
                                                                            | apply controlled_compose
                                                                            | apply controlled_both
                                                                            | apply controlled_branch
                                                                            | apply controlled_applyIf
                                                                            | apply controlled_onLeft
                                                                            | apply controlled_onRight
                                                                            | apply controlled_letIn
lemma controlled_exchangeWord : Controlled exchangeWord := by
  have h := controlled_updateWord
  unfold exchangeWord
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_exchangeSet : Controlled exchangeSetCode := by
  have h₁ := controlled_exchangeWord
  have h₂ := controlled_splitWord
  unfold exchangeSetCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_membersCode : Controlled membersCode := by unfold membersCode; repeat first
                                                                                  | assumption
                                                                                  | exact controlled_atomic _ trivial
                                                                                  | exact controlled_wordRange
                                                                                  | exact controlled_boolNot
                                                                                  | exact controlled_boolAnd
                                                                                  | exact controlled_boolOr
                                                                                  | exact controlled_natEqual
                                                                                  | exact controlled_natEqZero
                                                                                  | exact controlled_natSub
                                                                                  | exact controlled_natDiv
                                                                                  | exact controlled_natMod
                                                                                  | exact controlled_natDivRem
                                                                                  | exact controlled_swap
                                                                                  | exact controlled_listLength
                                                                                  | exact controlled_wordLength
                                                                                  | exact controlled_fromList
                                                                                  | exact controlled_listReverse
                                                                                  | exact controlled_listAppend
                                                                                  | exact controlled_productCode
                                                                                  | exact controlled_wordGet
                                                                                  | exact controlled_wordNot
                                                                                  | exact controlled_wordCount
                                                                                  | exact controlled_deficiency
                                                                                  | exact controlled_listAll
                                                                                  | exact controlled_splitAt
                                                                                  | exact controlled_take
                                                                                  | exact controlled_drop
                                                                                  | exact controlled_headD
                                                                                  | exact controlled_getD
                                                                                  | exact controlled_normalizeRat
                                                                                  | exact controlled_ratAdd
                                                                                  | exact controlled_ratMul
                                                                                  | exact controlled_ratDiv
                                                                                  | exact controlled_ratLess
                                                                                  | exact controlled_ratMinOne
                                                                                  | exact controlled_ratSum
                                                                                  | exact controlled_ratProduct
                                                                                  | apply controlled_mapWith
                                                                                  | apply controlled_filterWith
                                                                                  | apply controlled_onLeft
                                                                                  | apply controlled_onRight
                                                                                  | apply controlled_letIn
                                                                                  | apply controlled_applyIf
                                                                                  | apply controlled_compose
                                                                                  | apply controlled_both
                                                                                  | apply controlled_branch
                                                                                  | apply controlled_compose
                                                                                  | apply controlled_both
                                                                                  | apply controlled_branch
                                                                                  | apply controlled_applyIf
                                                                                  | apply controlled_onLeft
                                                                                  | apply controlled_onRight
                                                                                  | apply controlled_letIn
lemma controlled_exchangePositions : Controlled exchangePositionsCode := by
  have h := controlled_membersCode
  unfold exchangePositionsCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn

lemma controlled_wordTake : Controlled wordTake := by unfold wordTake; repeat first
                                                                         | assumption
                                                                         | exact controlled_atomic _ trivial
                                                                         | exact controlled_wordRange
                                                                         | exact controlled_boolNot
                                                                         | exact controlled_boolAnd
                                                                         | exact controlled_boolOr
                                                                         | exact controlled_natEqual
                                                                         | exact controlled_natEqZero
                                                                         | exact controlled_natSub
                                                                         | exact controlled_natDiv
                                                                         | exact controlled_natMod
                                                                         | exact controlled_natDivRem
                                                                         | exact controlled_swap
                                                                         | exact controlled_listLength
                                                                         | exact controlled_wordLength
                                                                         | exact controlled_fromList
                                                                         | exact controlled_listReverse
                                                                         | exact controlled_listAppend
                                                                         | exact controlled_productCode
                                                                         | exact controlled_wordGet
                                                                         | exact controlled_wordNot
                                                                         | exact controlled_wordCount
                                                                         | exact controlled_deficiency
                                                                         | exact controlled_listAll
                                                                         | exact controlled_splitAt
                                                                         | exact controlled_take
                                                                         | exact controlled_drop
                                                                         | exact controlled_headD
                                                                         | exact controlled_getD
                                                                         | exact controlled_normalizeRat
                                                                         | exact controlled_ratAdd
                                                                         | exact controlled_ratMul
                                                                         | exact controlled_ratDiv
                                                                         | exact controlled_ratLess
                                                                         | exact controlled_ratMinOne
                                                                         | exact controlled_ratSum
                                                                         | exact controlled_ratProduct
                                                                         | apply controlled_mapWith
                                                                         | apply controlled_filterWith
                                                                         | apply controlled_onLeft
                                                                         | apply controlled_onRight
                                                                         | apply controlled_letIn
                                                                         | apply controlled_applyIf
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
                                                                         | apply controlled_applyIf
                                                                         | apply controlled_onLeft
                                                                         | apply controlled_onRight
                                                                         | apply controlled_letIn
lemma controlled_wordDrop : Controlled wordDrop := by unfold wordDrop; repeat first
                                                                         | assumption
                                                                         | exact controlled_atomic _ trivial
                                                                         | exact controlled_wordRange
                                                                         | exact controlled_boolNot
                                                                         | exact controlled_boolAnd
                                                                         | exact controlled_boolOr
                                                                         | exact controlled_natEqual
                                                                         | exact controlled_natEqZero
                                                                         | exact controlled_natSub
                                                                         | exact controlled_natDiv
                                                                         | exact controlled_natMod
                                                                         | exact controlled_natDivRem
                                                                         | exact controlled_swap
                                                                         | exact controlled_listLength
                                                                         | exact controlled_wordLength
                                                                         | exact controlled_fromList
                                                                         | exact controlled_listReverse
                                                                         | exact controlled_listAppend
                                                                         | exact controlled_productCode
                                                                         | exact controlled_wordGet
                                                                         | exact controlled_wordNot
                                                                         | exact controlled_wordCount
                                                                         | exact controlled_deficiency
                                                                         | exact controlled_listAll
                                                                         | exact controlled_splitAt
                                                                         | exact controlled_take
                                                                         | exact controlled_drop
                                                                         | exact controlled_headD
                                                                         | exact controlled_getD
                                                                         | exact controlled_normalizeRat
                                                                         | exact controlled_ratAdd
                                                                         | exact controlled_ratMul
                                                                         | exact controlled_ratDiv
                                                                         | exact controlled_ratLess
                                                                         | exact controlled_ratMinOne
                                                                         | exact controlled_ratSum
                                                                         | exact controlled_ratProduct
                                                                         | apply controlled_mapWith
                                                                         | apply controlled_filterWith
                                                                         | apply controlled_onLeft
                                                                         | apply controlled_onRight
                                                                         | apply controlled_letIn
                                                                         | apply controlled_applyIf
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
                                                                         | apply controlled_compose
                                                                         | apply controlled_both
                                                                         | apply controlled_branch
                                                                         | apply controlled_applyIf
                                                                         | apply controlled_onLeft
                                                                         | apply controlled_onRight
                                                                         | apply controlled_letIn
lemma controlled_clog : Controlled clogCode := by unfold clogCode; repeat first
                                                                     | assumption
                                                                     | exact controlled_atomic _ trivial
                                                                     | exact controlled_wordRange
                                                                     | exact controlled_boolNot
                                                                     | exact controlled_boolAnd
                                                                     | exact controlled_boolOr
                                                                     | exact controlled_natEqual
                                                                     | exact controlled_natEqZero
                                                                     | exact controlled_natSub
                                                                     | exact controlled_natDiv
                                                                     | exact controlled_natMod
                                                                     | exact controlled_natDivRem
                                                                     | exact controlled_swap
                                                                     | exact controlled_listLength
                                                                     | exact controlled_wordLength
                                                                     | exact controlled_fromList
                                                                     | exact controlled_listReverse
                                                                     | exact controlled_listAppend
                                                                     | exact controlled_productCode
                                                                     | exact controlled_wordGet
                                                                     | exact controlled_wordNot
                                                                     | exact controlled_wordCount
                                                                     | exact controlled_deficiency
                                                                     | exact controlled_listAll
                                                                     | exact controlled_splitAt
                                                                     | exact controlled_take
                                                                     | exact controlled_drop
                                                                     | exact controlled_headD
                                                                     | exact controlled_getD
                                                                     | exact controlled_normalizeRat
                                                                     | exact controlled_ratAdd
                                                                     | exact controlled_ratMul
                                                                     | exact controlled_ratDiv
                                                                     | exact controlled_ratLess
                                                                     | exact controlled_ratMinOne
                                                                     | exact controlled_ratSum
                                                                     | exact controlled_ratProduct
                                                                     | apply controlled_mapWith
                                                                     | apply controlled_filterWith
                                                                     | apply controlled_onLeft
                                                                     | apply controlled_onRight
                                                                     | apply controlled_letIn
                                                                     | apply controlled_applyIf
                                                                     | apply controlled_compose
                                                                     | apply controlled_both
                                                                     | apply controlled_branch
                                                                     | apply controlled_compose
                                                                     | apply controlled_both
                                                                     | apply controlled_branch
                                                                     | apply controlled_applyIf
                                                                     | apply controlled_onLeft
                                                                     | apply controlled_onRight
                                                                     | apply controlled_letIn
lemma controlled_rejectStep : Controlled rejectStep := by
  have h := controlled_wordTake
  unfold rejectStep
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma fold_reject_width {n : ℕ} (O : IndependenceOracle n) (xs : List Word)
    (v k : ℕ) (z : Bool×ℕ) (y : Value RejectState)
    (hy : foldValue (run O rejectStep) xs ((v,k),z)=some y) :
    y.1=(v,k) ∧ y.2.2.bits.length ≤ max z.2.bits.length v.bits.length := by
  induction xs generalizing z with
  | nil => cases hy; exact ⟨rfl,Nat.le_max_left _ _⟩
  | cons x xs ih =>
    rw [foldValue,run_rejectStep] at hy
    simp only [Option.bind_some] at hy
    split_ifs at hy with hh
    · have hi := ih _ hy
      refine ⟨hi.1,hi.2.trans ?_⟩
      have hb := bits_length_mono hh.le
      dsimp only [Prod.snd]
      exact max_le (hb.trans (Nat.le_max_right _ _)) (Nat.le_max_right _ _)
    · exact ih z hy
lemma controlled_rejectFold : Controlled (.fold rejectStep) := by
  apply controlled_fold rejectStep controlled_rejectStep (.mul (.constant 3) .input)
  intro n O xs z pre post he y hy
  obtain ⟨⟨v,k⟩,⟨b,u⟩⟩ := z
  change ℕ at v k u
  obtain ⟨⟨v',k'⟩,⟨b',u'⟩⟩ := y
  change ℕ at v' k' u'
  have hh := fold_reject_width O pre v k (b,u) ((v',k'),(b',u')) hy
  dsimp only [Prod.fst,Prod.snd] at hh
  rw [width_pair (a:=NN) (b:=Optional .nat),hh.1,width_pair (a:=.bool) (b:=.nat),width_bool,width_nat]
  simp only [SizePolynomial.eval,width_pair (a:=.list .word) (b:=RejectState),
    width_pair (a:=NN) (b:=Optional .nat),width_pair (a:=.bool) (b:=.nat),
    width_pair (a:=.nat) (b:=.nat),width_nat,width_bool] at *
  omega
lemma controlled_reject : Controlled rejectCode := by
  have h := controlled_rejectFold
  unfold rejectCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
namespace Effect
lemma controlled_pure {a b : DataType} (p : Expression a b) (hp : Controlled p) : Controlled (pure p) := by
  unfold pure; repeat first
                 | assumption
                 | exact controlled_atomic _ trivial
                 | exact controlled_wordRange
                 | exact controlled_boolNot
                 | exact controlled_boolAnd
                 | exact controlled_boolOr
                 | exact controlled_natEqual
                 | exact controlled_natEqZero
                 | exact controlled_natSub
                 | exact controlled_natDiv
                 | exact controlled_natMod
                 | exact controlled_natDivRem
                 | exact controlled_swap
                 | exact controlled_listLength
                 | exact controlled_wordLength
                 | exact controlled_fromList
                 | exact controlled_listReverse
                 | exact controlled_listAppend
                 | exact controlled_productCode
                 | exact controlled_wordGet
                 | exact controlled_wordNot
                 | exact controlled_wordCount
                 | exact controlled_deficiency
                 | exact controlled_listAll
                 | exact controlled_splitAt
                 | exact controlled_take
                 | exact controlled_drop
                 | exact controlled_headD
                 | exact controlled_getD
                 | exact controlled_normalizeRat
                 | exact controlled_ratAdd
                 | exact controlled_ratMul
                 | exact controlled_ratDiv
                 | exact controlled_ratLess
                 | exact controlled_ratMinOne
                 | exact controlled_ratSum
                 | exact controlled_ratProduct
                 | apply controlled_mapWith
                 | apply controlled_filterWith
                 | apply controlled_onLeft
                 | apply controlled_onRight
                 | apply controlled_letIn
                 | apply controlled_applyIf
                 | apply controlled_compose
                 | apply controlled_both
                 | apply controlled_branch
                 | apply controlled_compose
                 | apply controlled_both
                 | apply controlled_branch
                 | apply controlled_applyIf
                 | apply controlled_onLeft
                 | apply controlled_onRight
                 | apply controlled_letIn
lemma controlled_fail {a b : DataType} : Controlled (fail (a:=a) (b:=b)) := by unfold fail; repeat first
                                                                                              | assumption
                                                                                              | exact controlled_atomic _ trivial
                                                                                              | exact controlled_wordRange
                                                                                              | exact controlled_boolNot
                                                                                              | exact controlled_boolAnd
                                                                                              | exact controlled_boolOr
                                                                                              | exact controlled_natEqual
                                                                                              | exact controlled_natEqZero
                                                                                              | exact controlled_natSub
                                                                                              | exact controlled_natDiv
                                                                                              | exact controlled_natMod
                                                                                              | exact controlled_natDivRem
                                                                                              | exact controlled_swap
                                                                                              | exact controlled_listLength
                                                                                              | exact controlled_wordLength
                                                                                              | exact controlled_fromList
                                                                                              | exact controlled_listReverse
                                                                                              | exact controlled_listAppend
                                                                                              | exact controlled_productCode
                                                                                              | exact controlled_wordGet
                                                                                              | exact controlled_wordNot
                                                                                              | exact controlled_wordCount
                                                                                              | exact controlled_deficiency
                                                                                              | exact controlled_listAll
                                                                                              | exact controlled_splitAt
                                                                                              | exact controlled_take
                                                                                              | exact controlled_drop
                                                                                              | exact controlled_headD
                                                                                              | exact controlled_getD
                                                                                              | exact controlled_normalizeRat
                                                                                              | exact controlled_ratAdd
                                                                                              | exact controlled_ratMul
                                                                                              | exact controlled_ratDiv
                                                                                              | exact controlled_ratLess
                                                                                              | exact controlled_ratMinOne
                                                                                              | exact controlled_ratSum
                                                                                              | exact controlled_ratProduct
                                                                                              | apply controlled_mapWith
                                                                                              | apply controlled_filterWith
                                                                                              | apply controlled_onLeft
                                                                                              | apply controlled_onRight
                                                                                              | apply controlled_letIn
                                                                                              | apply controlled_applyIf
                                                                                              | apply controlled_compose
                                                                                              | apply controlled_both
                                                                                              | apply controlled_branch
                                                                                              | apply controlled_compose
                                                                                              | apply controlled_both
                                                                                              | apply controlled_branch
                                                                                              | apply controlled_applyIf
                                                                                              | apply controlled_onLeft
                                                                                              | apply controlled_onRight
                                                                                              | apply controlled_letIn
lemma controlled_bind {a b c : DataType} (p : Effect a b) (q : Effect b c)
    (hp : Controlled p) (hq : Controlled q) : Controlled (bind p q) := by unfold bind; repeat first
                                                                                         | assumption
                                                                                         | exact controlled_atomic _ trivial
                                                                                         | exact controlled_wordRange
                                                                                         | exact controlled_boolNot
                                                                                         | exact controlled_boolAnd
                                                                                         | exact controlled_boolOr
                                                                                         | exact controlled_natEqual
                                                                                         | exact controlled_natEqZero
                                                                                         | exact controlled_natSub
                                                                                         | exact controlled_natDiv
                                                                                         | exact controlled_natMod
                                                                                         | exact controlled_natDivRem
                                                                                         | exact controlled_swap
                                                                                         | exact controlled_listLength
                                                                                         | exact controlled_wordLength
                                                                                         | exact controlled_fromList
                                                                                         | exact controlled_listReverse
                                                                                         | exact controlled_listAppend
                                                                                         | exact controlled_productCode
                                                                                         | exact controlled_wordGet
                                                                                         | exact controlled_wordNot
                                                                                         | exact controlled_wordCount
                                                                                         | exact controlled_deficiency
                                                                                         | exact controlled_listAll
                                                                                         | exact controlled_splitAt
                                                                                         | exact controlled_take
                                                                                         | exact controlled_drop
                                                                                         | exact controlled_headD
                                                                                         | exact controlled_getD
                                                                                         | exact controlled_normalizeRat
                                                                                         | exact controlled_ratAdd
                                                                                         | exact controlled_ratMul
                                                                                         | exact controlled_ratDiv
                                                                                         | exact controlled_ratLess
                                                                                         | exact controlled_ratMinOne
                                                                                         | exact controlled_ratSum
                                                                                         | exact controlled_ratProduct
                                                                                         | apply controlled_mapWith
                                                                                         | apply controlled_filterWith
                                                                                         | apply controlled_onLeft
                                                                                         | apply controlled_onRight
                                                                                         | apply controlled_letIn
                                                                                         | apply controlled_applyIf
                                                                                         | apply controlled_compose
                                                                                         | apply controlled_both
                                                                                         | apply controlled_branch
                                                                                         | apply controlled_compose
                                                                                         | apply controlled_both
                                                                                         | apply controlled_branch
                                                                                         | apply controlled_applyIf
                                                                                         | apply controlled_onLeft
                                                                                         | apply controlled_onRight
                                                                                         | apply controlled_letIn
lemma controlled_keep {a b : DataType} (p : Effect a b) (hp : Controlled p) : Controlled (keep p) := by
  unfold keep; repeat first
                 | assumption
                 | exact controlled_atomic _ trivial
                 | exact controlled_wordRange
                 | exact controlled_boolNot
                 | exact controlled_boolAnd
                 | exact controlled_boolOr
                 | exact controlled_natEqual
                 | exact controlled_natEqZero
                 | exact controlled_natSub
                 | exact controlled_natDiv
                 | exact controlled_natMod
                 | exact controlled_natDivRem
                 | exact controlled_swap
                 | exact controlled_listLength
                 | exact controlled_wordLength
                 | exact controlled_fromList
                 | exact controlled_listReverse
                 | exact controlled_listAppend
                 | exact controlled_productCode
                 | exact controlled_wordGet
                 | exact controlled_wordNot
                 | exact controlled_wordCount
                 | exact controlled_deficiency
                 | exact controlled_listAll
                 | exact controlled_splitAt
                 | exact controlled_take
                 | exact controlled_drop
                 | exact controlled_headD
                 | exact controlled_getD
                 | exact controlled_normalizeRat
                 | exact controlled_ratAdd
                 | exact controlled_ratMul
                 | exact controlled_ratDiv
                 | exact controlled_ratLess
                 | exact controlled_ratMinOne
                 | exact controlled_ratSum
                 | exact controlled_ratProduct
                 | apply controlled_mapWith
                 | apply controlled_filterWith
                 | apply controlled_onLeft
                 | apply controlled_onRight
                 | apply controlled_letIn
                 | apply controlled_applyIf
                 | apply controlled_compose
                 | apply controlled_both
                 | apply controlled_branch
                 | apply controlled_compose
                 | apply controlled_both
                 | apply controlled_branch
                 | apply controlled_applyIf
                 | apply controlled_onLeft
                 | apply controlled_onRight
                 | apply controlled_letIn
lemma controlled_letIn {a b c : DataType} (p : Effect a b) (q : Effect (.prod a b) c)
    (hp : Controlled p) (hq : Controlled q) : Controlled (letIn p q) :=
  controlled_bind _ _ (controlled_keep _ hp) hq
lemma controlled_draw : Controlled draw := by
  have h₁ := controlled_reject
  have h₂ := controlled_clog
  unfold draw
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
end Effect

lemma controlled_optionMap {a b : DataType} (p : Expression a b) (hp : Controlled p) : Controlled (optionMapCode p) := by
  unfold optionMapCode; repeat first
                          | assumption
                          | exact controlled_atomic _ trivial
                          | exact controlled_wordRange
                          | exact controlled_boolNot
                          | exact controlled_boolAnd
                          | exact controlled_boolOr
                          | exact controlled_natEqual
                          | exact controlled_natEqZero
                          | exact controlled_natSub
                          | exact controlled_natDiv
                          | exact controlled_natMod
                          | exact controlled_natDivRem
                          | exact controlled_swap
                          | exact controlled_listLength
                          | exact controlled_wordLength
                          | exact controlled_fromList
                          | exact controlled_listReverse
                          | exact controlled_listAppend
                          | exact controlled_productCode
                          | exact controlled_wordGet
                          | exact controlled_wordNot
                          | exact controlled_wordCount
                          | exact controlled_deficiency
                          | exact controlled_listAll
                          | exact controlled_splitAt
                          | exact controlled_take
                          | exact controlled_drop
                          | exact controlled_headD
                          | exact controlled_getD
                          | exact controlled_normalizeRat
                          | exact controlled_ratAdd
                          | exact controlled_ratMul
                          | exact controlled_ratDiv
                          | exact controlled_ratLess
                          | exact controlled_ratMinOne
                          | exact controlled_ratSum
                          | exact controlled_ratProduct
                          | apply controlled_mapWith
                          | apply controlled_filterWith
                          | apply controlled_onLeft
                          | apply controlled_onRight
                          | apply controlled_letIn
                          | apply controlled_applyIf
                          | apply controlled_compose
                          | apply controlled_both
                          | apply controlled_branch
                          | apply controlled_compose
                          | apply controlled_both
                          | apply controlled_branch
                          | apply controlled_applyIf
                          | apply controlled_onLeft
                          | apply controlled_onRight
                          | apply controlled_letIn
lemma controlled_mapEach {a b : DataType} (p : Expression a b) (hp : Controlled p) : Controlled (mapEach p) := by
  unfold mapEach; repeat first
                    | assumption
                    | exact controlled_atomic _ trivial
                    | exact controlled_wordRange
                    | exact controlled_boolNot
                    | exact controlled_boolAnd
                    | exact controlled_boolOr
                    | exact controlled_natEqual
                    | exact controlled_natEqZero
                    | exact controlled_natSub
                    | exact controlled_natDiv
                    | exact controlled_natMod
                    | exact controlled_natDivRem
                    | exact controlled_swap
                    | exact controlled_listLength
                    | exact controlled_wordLength
                    | exact controlled_fromList
                    | exact controlled_listReverse
                    | exact controlled_listAppend
                    | exact controlled_productCode
                    | exact controlled_wordGet
                    | exact controlled_wordNot
                    | exact controlled_wordCount
                    | exact controlled_deficiency
                    | exact controlled_listAll
                    | exact controlled_splitAt
                    | exact controlled_take
                    | exact controlled_drop
                    | exact controlled_headD
                    | exact controlled_getD
                    | exact controlled_normalizeRat
                    | exact controlled_ratAdd
                    | exact controlled_ratMul
                    | exact controlled_ratDiv
                    | exact controlled_ratLess
                    | exact controlled_ratMinOne
                    | exact controlled_ratSum
                    | exact controlled_ratProduct
                    | apply controlled_mapWith
                    | apply controlled_filterWith
                    | apply controlled_onLeft
                    | apply controlled_onRight
                    | apply controlled_letIn
                    | apply controlled_applyIf
                    | apply controlled_compose
                    | apply controlled_both
                    | apply controlled_branch
                    | apply controlled_compose
                    | apply controlled_both
                    | apply controlled_branch
                    | apply controlled_applyIf
                    | apply controlled_onLeft
                    | apply controlled_onRight
                    | apply controlled_letIn
namespace Effect
lemma controlled_precompose {a b c : DataType} (p : Expression a b) (q : Effect b c)
    (hp : Controlled p) (hq : Controlled q) : Controlled (precompose p q) := by
  unfold precompose; repeat first
                       | assumption
                       | exact controlled_atomic _ trivial
                       | exact controlled_wordRange
                       | exact controlled_boolNot
                       | exact controlled_boolAnd
                       | exact controlled_boolOr
                       | exact controlled_natEqual
                       | exact controlled_natEqZero
                       | exact controlled_natSub
                       | exact controlled_natDiv
                       | exact controlled_natMod
                       | exact controlled_natDivRem
                       | exact controlled_swap
                       | exact controlled_listLength
                       | exact controlled_wordLength
                       | exact controlled_fromList
                       | exact controlled_listReverse
                       | exact controlled_listAppend
                       | exact controlled_productCode
                       | exact controlled_wordGet
                       | exact controlled_wordNot
                       | exact controlled_wordCount
                       | exact controlled_deficiency
                       | exact controlled_listAll
                       | exact controlled_splitAt
                       | exact controlled_take
                       | exact controlled_drop
                       | exact controlled_headD
                       | exact controlled_getD
                       | exact controlled_normalizeRat
                       | exact controlled_ratAdd
                       | exact controlled_ratMul
                       | exact controlled_ratDiv
                       | exact controlled_ratLess
                       | exact controlled_ratMinOne
                       | exact controlled_ratSum
                       | exact controlled_ratProduct
                       | apply controlled_mapWith
                       | apply controlled_filterWith
                       | apply controlled_onLeft
                       | apply controlled_onRight
                       | apply controlled_letIn
                       | apply controlled_applyIf
                       | apply controlled_compose
                       | apply controlled_both
                       | apply controlled_branch
                       | apply controlled_compose
                       | apply controlled_both
                       | apply controlled_branch
                       | apply controlled_applyIf
                       | apply controlled_onLeft
                       | apply controlled_onRight
                       | apply controlled_letIn
lemma controlled_map {a b c : DataType} (p : Effect a b) (q : Expression b c)
    (hp : Controlled p) (hq : Controlled q) : Controlled (map p q) :=
  controlled_bind p (pure q) hp (controlled_pure q hq)
lemma controlled_choose {a b : DataType} (test : Expression a .bool) (p q : Effect a b)
    (ht : Controlled test) (hp : Controlled p) (hq : Controlled q) : Controlled (choose test p q) := by
  unfold choose; repeat first
                   | assumption
                   | exact controlled_atomic _ trivial
                   | exact controlled_wordRange
                   | exact controlled_boolNot
                   | exact controlled_boolAnd
                   | exact controlled_boolOr
                   | exact controlled_natEqual
                   | exact controlled_natEqZero
                   | exact controlled_natSub
                   | exact controlled_natDiv
                   | exact controlled_natMod
                   | exact controlled_natDivRem
                   | exact controlled_swap
                   | exact controlled_listLength
                   | exact controlled_wordLength
                   | exact controlled_fromList
                   | exact controlled_listReverse
                   | exact controlled_listAppend
                   | exact controlled_productCode
                   | exact controlled_wordGet
                   | exact controlled_wordNot
                   | exact controlled_wordCount
                   | exact controlled_deficiency
                   | exact controlled_listAll
                   | exact controlled_splitAt
                   | exact controlled_take
                   | exact controlled_drop
                   | exact controlled_headD
                   | exact controlled_getD
                   | exact controlled_normalizeRat
                   | exact controlled_ratAdd
                   | exact controlled_ratMul
                   | exact controlled_ratDiv
                   | exact controlled_ratLess
                   | exact controlled_ratMinOne
                   | exact controlled_ratSum
                   | exact controlled_ratProduct
                   | apply controlled_mapWith
                   | apply controlled_filterWith
                   | apply controlled_onLeft
                   | apply controlled_onRight
                   | apply controlled_letIn
                   | apply controlled_applyIf
                   | apply controlled_compose
                   | apply controlled_both
                   | apply controlled_branch
                   | apply controlled_compose
                   | apply controlled_both
                   | apply controlled_branch
                   | apply controlled_applyIf
                   | apply controlled_onLeft
                   | apply controlled_onRight
                   | apply controlled_letIn
lemma controlled_withContext {a b c : DataType} (p : Effect (.prod c a) b) (hp : Controlled p) :
    Controlled (withContext p) := by
  unfold withContext
  apply controlled_letIn _ _ hp
  apply controlled_pure; repeat first
                           | assumption
                           | exact controlled_atomic _ trivial
                           | exact controlled_wordRange
                           | exact controlled_boolNot
                           | exact controlled_boolAnd
                           | exact controlled_boolOr
                           | exact controlled_natEqual
                           | exact controlled_natEqZero
                           | exact controlled_natSub
                           | exact controlled_natDiv
                           | exact controlled_natMod
                           | exact controlled_natDivRem
                           | exact controlled_swap
                           | exact controlled_listLength
                           | exact controlled_wordLength
                           | exact controlled_fromList
                           | exact controlled_listReverse
                           | exact controlled_listAppend
                           | exact controlled_productCode
                           | exact controlled_wordGet
                           | exact controlled_wordNot
                           | exact controlled_wordCount
                           | exact controlled_deficiency
                           | exact controlled_listAll
                           | exact controlled_splitAt
                           | exact controlled_take
                           | exact controlled_drop
                           | exact controlled_headD
                           | exact controlled_getD
                           | exact controlled_normalizeRat
                           | exact controlled_ratAdd
                           | exact controlled_ratMul
                           | exact controlled_ratDiv
                           | exact controlled_ratLess
                           | exact controlled_ratMinOne
                           | exact controlled_ratSum
                           | exact controlled_ratProduct
                           | apply controlled_mapWith
                           | apply controlled_filterWith
                           | apply controlled_onLeft
                           | apply controlled_onRight
                           | apply controlled_letIn
                           | apply controlled_applyIf
                           | apply controlled_compose
                           | apply controlled_both
                           | apply controlled_branch
                           | apply controlled_compose
                           | apply controlled_both
                           | apply controlled_branch
                           | apply controlled_applyIf
                           | apply controlled_onLeft
                           | apply controlled_onRight
                           | apply controlled_letIn
lemma controlled_retainOption {a b : DataType} (p : Effect a (Optional b)) (hp : Controlled p) :
    Controlled (retainOption p) := by
  unfold retainOption
  apply controlled_letIn _ _ hp
  apply controlled_pure; repeat first
                           | assumption
                           | exact controlled_atomic _ trivial
                           | exact controlled_wordRange
                           | exact controlled_boolNot
                           | exact controlled_boolAnd
                           | exact controlled_boolOr
                           | exact controlled_natEqual
                           | exact controlled_natEqZero
                           | exact controlled_natSub
                           | exact controlled_natDiv
                           | exact controlled_natMod
                           | exact controlled_natDivRem
                           | exact controlled_swap
                           | exact controlled_listLength
                           | exact controlled_wordLength
                           | exact controlled_fromList
                           | exact controlled_listReverse
                           | exact controlled_listAppend
                           | exact controlled_productCode
                           | exact controlled_wordGet
                           | exact controlled_wordNot
                           | exact controlled_wordCount
                           | exact controlled_deficiency
                           | exact controlled_listAll
                           | exact controlled_splitAt
                           | exact controlled_take
                           | exact controlled_drop
                           | exact controlled_headD
                           | exact controlled_getD
                           | exact controlled_normalizeRat
                           | exact controlled_ratAdd
                           | exact controlled_ratMul
                           | exact controlled_ratDiv
                           | exact controlled_ratLess
                           | exact controlled_ratMinOne
                           | exact controlled_ratSum
                           | exact controlled_ratProduct
                           | apply controlled_mapWith
                           | apply controlled_filterWith
                           | apply controlled_onLeft
                           | apply controlled_onRight
                           | apply controlled_letIn
                           | apply controlled_applyIf
                           | apply controlled_compose
                           | apply controlled_both
                           | apply controlled_branch
                           | apply controlled_compose
                           | apply controlled_both
                           | apply controlled_branch
                           | apply controlled_applyIf
                           | apply controlled_onLeft
                           | apply controlled_onRight
                           | apply controlled_letIn
lemma controlled_bernoulli : Controlled bernoulliCode := by unfold bernoulliCode; repeat first
                                                                                    | assumption
                                                                                    | exact controlled_atomic _ trivial
                                                                                    | exact Effect.controlled_draw
                                                                                    | apply Effect.controlled_precompose
                                                                                    | apply Effect.controlled_map
                                                                                    | apply Effect.controlled_bind
                                                                                    | apply Effect.controlled_letIn
                                                                                    | apply Effect.controlled_pure
                                                                                    | apply Effect.controlled_keep
                                                                                    | apply Effect.controlled_choose
                                                                                    | apply Effect.controlled_withContext
                                                                                    | apply Effect.controlled_retainOption
                                                                                    | apply controlled_optionMap
                                                                                    | apply controlled_mapEach
                                                                                    | exact controlled_wordRange
                                                                                    | exact controlled_boolNot
                                                                                    | exact controlled_boolAnd
                                                                                    | exact controlled_boolOr
                                                                                    | exact controlled_natEqual
                                                                                    | exact controlled_natEqZero
                                                                                    | exact controlled_natSub
                                                                                    | exact controlled_natDiv
                                                                                    | exact controlled_natMod
                                                                                    | exact controlled_natDivRem
                                                                                    | exact controlled_swap
                                                                                    | exact controlled_listLength
                                                                                    | exact controlled_wordLength
                                                                                    | exact controlled_fromList
                                                                                    | exact controlled_listReverse
                                                                                    | exact controlled_listAppend
                                                                                    | exact controlled_productCode
                                                                                    | exact controlled_wordGet
                                                                                    | exact controlled_wordNot
                                                                                    | exact controlled_wordCount
                                                                                    | exact controlled_deficiency
                                                                                    | exact controlled_listAll
                                                                                    | exact controlled_splitAt
                                                                                    | exact controlled_take
                                                                                    | exact controlled_drop
                                                                                    | exact controlled_headD
                                                                                    | exact controlled_getD
                                                                                    | exact controlled_normalizeRat
                                                                                    | exact controlled_ratAdd
                                                                                    | exact controlled_ratMul
                                                                                    | exact controlled_ratDiv
                                                                                    | exact controlled_ratLess
                                                                                    | exact controlled_ratMinOne
                                                                                    | exact controlled_ratSum
                                                                                    | exact controlled_ratProduct
                                                                                    | apply controlled_mapWith
                                                                                    | apply controlled_filterWith
                                                                                    | apply controlled_onLeft
                                                                                    | apply controlled_onRight
                                                                                    | apply controlled_letIn
                                                                                    | apply controlled_applyIf
                                                                                    | apply controlled_compose
                                                                                    | apply controlled_both
                                                                                    | apply controlled_branch
                                                                                    | apply controlled_compose
                                                                                    | apply controlled_both
                                                                                    | apply controlled_branch
                                                                                    | apply controlled_applyIf
                                                                                    | apply controlled_letIn
lemma controlled_uniformList {a : DataType} : Controlled (uniformList (a:=a)) := by unfold uniformList; repeat first
                                                                                                          | assumption
                                                                                                          | exact controlled_atomic _ trivial
                                                                                                          | exact Effect.controlled_draw
                                                                                                          | apply Effect.controlled_precompose
                                                                                                          | apply Effect.controlled_map
                                                                                                          | apply Effect.controlled_bind
                                                                                                          | apply Effect.controlled_letIn
                                                                                                          | apply Effect.controlled_pure
                                                                                                          | apply Effect.controlled_keep
                                                                                                          | apply Effect.controlled_choose
                                                                                                          | apply Effect.controlled_withContext
                                                                                                          | apply Effect.controlled_retainOption
                                                                                                          | apply controlled_optionMap
                                                                                                          | apply controlled_mapEach
                                                                                                          | exact controlled_wordRange
                                                                                                          | exact controlled_boolNot
                                                                                                          | exact controlled_boolAnd
                                                                                                          | exact controlled_boolOr
                                                                                                          | exact controlled_natEqual
                                                                                                          | exact controlled_natEqZero
                                                                                                          | exact controlled_natSub
                                                                                                          | exact controlled_natDiv
                                                                                                          | exact controlled_natMod
                                                                                                          | exact controlled_natDivRem
                                                                                                          | exact controlled_swap
                                                                                                          | exact controlled_listLength
                                                                                                          | exact controlled_wordLength
                                                                                                          | exact controlled_fromList
                                                                                                          | exact controlled_listReverse
                                                                                                          | exact controlled_listAppend
                                                                                                          | exact controlled_productCode
                                                                                                          | exact controlled_wordGet
                                                                                                          | exact controlled_wordNot
                                                                                                          | exact controlled_wordCount
                                                                                                          | exact controlled_deficiency
                                                                                                          | exact controlled_listAll
                                                                                                          | exact controlled_splitAt
                                                                                                          | exact controlled_take
                                                                                                          | exact controlled_drop
                                                                                                          | exact controlled_headD
                                                                                                          | exact controlled_getD
                                                                                                          | exact controlled_normalizeRat
                                                                                                          | exact controlled_ratAdd
                                                                                                          | exact controlled_ratMul
                                                                                                          | exact controlled_ratDiv
                                                                                                          | exact controlled_ratLess
                                                                                                          | exact controlled_ratMinOne
                                                                                                          | exact controlled_ratSum
                                                                                                          | exact controlled_ratProduct
                                                                                                          | apply controlled_mapWith
                                                                                                          | apply controlled_filterWith
                                                                                                          | apply controlled_onLeft
                                                                                                          | apply controlled_onRight
                                                                                                          | apply controlled_letIn
                                                                                                          | apply controlled_applyIf
                                                                                                          | apply controlled_compose
                                                                                                          | apply controlled_both
                                                                                                          | apply controlled_branch
                                                                                                          | apply controlled_compose
                                                                                                          | apply controlled_both
                                                                                                          | apply controlled_branch
                                                                                                          | apply controlled_applyIf
                                                                                                          | apply controlled_letIn
lemma controlled_proposal : Controlled proposal := by
  have h₁ := controlled_exchangePositions
  have h₂ := controlled_uniformList (a:=NN)
  unfold proposal; repeat first
                     | assumption
                     | exact controlled_atomic _ trivial
                     | exact Effect.controlled_draw
                     | apply Effect.controlled_precompose
                     | apply Effect.controlled_map
                     | apply Effect.controlled_bind
                     | apply Effect.controlled_letIn
                     | apply Effect.controlled_pure
                     | apply Effect.controlled_keep
                     | apply Effect.controlled_choose
                     | apply Effect.controlled_withContext
                     | apply Effect.controlled_retainOption
                     | apply controlled_optionMap
                     | apply controlled_mapEach
                     | exact controlled_wordRange
                     | exact controlled_boolNot
                     | exact controlled_boolAnd
                     | exact controlled_boolOr
                     | exact controlled_natEqual
                     | exact controlled_natEqZero
                     | exact controlled_natSub
                     | exact controlled_natDiv
                     | exact controlled_natMod
                     | exact controlled_natDivRem
                     | exact controlled_swap
                     | exact controlled_listLength
                     | exact controlled_wordLength
                     | exact controlled_fromList
                     | exact controlled_listReverse
                     | exact controlled_listAppend
                     | exact controlled_productCode
                     | exact controlled_wordGet
                     | exact controlled_wordNot
                     | exact controlled_wordCount
                     | exact controlled_deficiency
                     | exact controlled_listAll
                     | exact controlled_splitAt
                     | exact controlled_take
                     | exact controlled_drop
                     | exact controlled_headD
                     | exact controlled_getD
                     | exact controlled_normalizeRat
                     | exact controlled_ratAdd
                     | exact controlled_ratMul
                     | exact controlled_ratDiv
                     | exact controlled_ratLess
                     | exact controlled_ratMinOne
                     | exact controlled_ratSum
                     | exact controlled_ratProduct
                     | apply controlled_mapWith
                     | apply controlled_filterWith
                     | apply controlled_onLeft
                     | apply controlled_onRight
                     | apply controlled_letIn
                     | apply controlled_applyIf
                     | apply controlled_compose
                     | apply controlled_both
                     | apply controlled_branch
                     | apply controlled_compose
                     | apply controlled_both
                     | apply controlled_branch
                     | apply controlled_applyIf
                     | apply controlled_letIn
lemma controlled_someCode {a b : DataType} (p : Effect a b) (hp : Controlled p) : Controlled (someCode p) := by
  unfold someCode; repeat first
                     | assumption
                     | exact controlled_atomic _ trivial
                     | exact Effect.controlled_draw
                     | apply Effect.controlled_precompose
                     | apply Effect.controlled_map
                     | apply Effect.controlled_bind
                     | apply Effect.controlled_letIn
                     | apply Effect.controlled_pure
                     | apply Effect.controlled_keep
                     | apply Effect.controlled_choose
                     | apply Effect.controlled_withContext
                     | apply Effect.controlled_retainOption
                     | apply controlled_optionMap
                     | apply controlled_mapEach
                     | exact controlled_wordRange
                     | exact controlled_boolNot
                     | exact controlled_boolAnd
                     | exact controlled_boolOr
                     | exact controlled_natEqual
                     | exact controlled_natEqZero
                     | exact controlled_natSub
                     | exact controlled_natDiv
                     | exact controlled_natMod
                     | exact controlled_natDivRem
                     | exact controlled_swap
                     | exact controlled_listLength
                     | exact controlled_wordLength
                     | exact controlled_fromList
                     | exact controlled_listReverse
                     | exact controlled_listAppend
                     | exact controlled_productCode
                     | exact controlled_wordGet
                     | exact controlled_wordNot
                     | exact controlled_wordCount
                     | exact controlled_deficiency
                     | exact controlled_listAll
                     | exact controlled_splitAt
                     | exact controlled_take
                     | exact controlled_drop
                     | exact controlled_headD
                     | exact controlled_getD
                     | exact controlled_normalizeRat
                     | exact controlled_ratAdd
                     | exact controlled_ratMul
                     | exact controlled_ratDiv
                     | exact controlled_ratLess
                     | exact controlled_ratMinOne
                     | exact controlled_ratSum
                     | exact controlled_ratProduct
                     | apply controlled_mapWith
                     | apply controlled_filterWith
                     | apply controlled_onLeft
                     | apply controlled_onRight
                     | apply controlled_letIn
                     | apply controlled_applyIf
                     | apply controlled_compose
                     | apply controlled_both
                     | apply controlled_branch
                     | apply controlled_compose
                     | apply controlled_both
                     | apply controlled_branch
                     | apply controlled_applyIf
                     | apply controlled_letIn
lemma controlled_noneCode {a b : DataType} : Controlled (noneCode (a:=a) (b:=b)) := by unfold noneCode; repeat first
                                                                                                          | assumption
                                                                                                          | exact controlled_atomic _ trivial
                                                                                                          | exact Effect.controlled_draw
                                                                                                          | apply Effect.controlled_precompose
                                                                                                          | apply Effect.controlled_map
                                                                                                          | apply Effect.controlled_bind
                                                                                                          | apply Effect.controlled_letIn
                                                                                                          | apply Effect.controlled_pure
                                                                                                          | apply Effect.controlled_keep
                                                                                                          | apply Effect.controlled_choose
                                                                                                          | apply Effect.controlled_withContext
                                                                                                          | apply Effect.controlled_retainOption
                                                                                                          | apply controlled_optionMap
                                                                                                          | apply controlled_mapEach
                                                                                                          | exact controlled_wordRange
                                                                                                          | exact controlled_boolNot
                                                                                                          | exact controlled_boolAnd
                                                                                                          | exact controlled_boolOr
                                                                                                          | exact controlled_natEqual
                                                                                                          | exact controlled_natEqZero
                                                                                                          | exact controlled_natSub
                                                                                                          | exact controlled_natDiv
                                                                                                          | exact controlled_natMod
                                                                                                          | exact controlled_natDivRem
                                                                                                          | exact controlled_swap
                                                                                                          | exact controlled_listLength
                                                                                                          | exact controlled_wordLength
                                                                                                          | exact controlled_fromList
                                                                                                          | exact controlled_listReverse
                                                                                                          | exact controlled_listAppend
                                                                                                          | exact controlled_productCode
                                                                                                          | exact controlled_wordGet
                                                                                                          | exact controlled_wordNot
                                                                                                          | exact controlled_wordCount
                                                                                                          | exact controlled_deficiency
                                                                                                          | exact controlled_listAll
                                                                                                          | exact controlled_splitAt
                                                                                                          | exact controlled_take
                                                                                                          | exact controlled_drop
                                                                                                          | exact controlled_headD
                                                                                                          | exact controlled_getD
                                                                                                          | exact controlled_normalizeRat
                                                                                                          | exact controlled_ratAdd
                                                                                                          | exact controlled_ratMul
                                                                                                          | exact controlled_ratDiv
                                                                                                          | exact controlled_ratLess
                                                                                                          | exact controlled_ratMinOne
                                                                                                          | exact controlled_ratSum
                                                                                                          | exact controlled_ratProduct
                                                                                                          | apply controlled_mapWith
                                                                                                          | apply controlled_filterWith
                                                                                                          | apply controlled_onLeft
                                                                                                          | apply controlled_onRight
                                                                                                          | apply controlled_letIn
                                                                                                          | apply controlled_applyIf
                                                                                                          | apply controlled_compose
                                                                                                          | apply controlled_both
                                                                                                          | apply controlled_branch
                                                                                                          | apply controlled_compose
                                                                                                          | apply controlled_both
                                                                                                          | apply controlled_branch
                                                                                                          | apply controlled_applyIf
                                                                                                          | apply controlled_letIn
lemma controlled_optionBind {a b c : DataType} (p : Effect a (Optional b)) (q : Effect b (Optional c))
    (hp : Controlled p) (hq : Controlled q) : Controlled (optionBind p q) := by unfold optionBind; repeat first
                                                                                                     | assumption
                                                                                                     | exact controlled_atomic _ trivial
                                                                                                     | exact Effect.controlled_draw
                                                                                                     | apply Effect.controlled_precompose
                                                                                                     | apply Effect.controlled_map
                                                                                                     | apply Effect.controlled_bind
                                                                                                     | apply Effect.controlled_letIn
                                                                                                     | apply Effect.controlled_pure
                                                                                                     | apply Effect.controlled_keep
                                                                                                     | apply Effect.controlled_choose
                                                                                                     | apply Effect.controlled_withContext
                                                                                                     | apply Effect.controlled_retainOption
                                                                                                     | apply controlled_optionMap
                                                                                                     | apply controlled_mapEach
                                                                                                     | exact controlled_wordRange
                                                                                                     | exact controlled_boolNot
                                                                                                     | exact controlled_boolAnd
                                                                                                     | exact controlled_boolOr
                                                                                                     | exact controlled_natEqual
                                                                                                     | exact controlled_natEqZero
                                                                                                     | exact controlled_natSub
                                                                                                     | exact controlled_natDiv
                                                                                                     | exact controlled_natMod
                                                                                                     | exact controlled_natDivRem
                                                                                                     | exact controlled_swap
                                                                                                     | exact controlled_listLength
                                                                                                     | exact controlled_wordLength
                                                                                                     | exact controlled_fromList
                                                                                                     | exact controlled_listReverse
                                                                                                     | exact controlled_listAppend
                                                                                                     | exact controlled_productCode
                                                                                                     | exact controlled_wordGet
                                                                                                     | exact controlled_wordNot
                                                                                                     | exact controlled_wordCount
                                                                                                     | exact controlled_deficiency
                                                                                                     | exact controlled_listAll
                                                                                                     | exact controlled_splitAt
                                                                                                     | exact controlled_take
                                                                                                     | exact controlled_drop
                                                                                                     | exact controlled_headD
                                                                                                     | exact controlled_getD
                                                                                                     | exact controlled_normalizeRat
                                                                                                     | exact controlled_ratAdd
                                                                                                     | exact controlled_ratMul
                                                                                                     | exact controlled_ratDiv
                                                                                                     | exact controlled_ratLess
                                                                                                     | exact controlled_ratMinOne
                                                                                                     | exact controlled_ratSum
                                                                                                     | exact controlled_ratProduct
                                                                                                     | apply controlled_mapWith
                                                                                                     | apply controlled_filterWith
                                                                                                     | apply controlled_onLeft
                                                                                                     | apply controlled_onRight
                                                                                                     | apply controlled_letIn
                                                                                                     | apply controlled_applyIf
                                                                                                     | apply controlled_compose
                                                                                                     | apply controlled_both
                                                                                                     | apply controlled_branch
                                                                                                     | apply controlled_compose
                                                                                                     | apply controlled_both
                                                                                                     | apply controlled_branch
                                                                                                     | apply controlled_applyIf
                                                                                                     | apply controlled_letIn
end Effect

lemma bits_length_pow (a k : ℕ) : (a^k).bits.length≤k*a.bits.length+1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ]
    have h := bits_length_mul (a^k) a
    rw [Nat.add_mul,Nat.one_mul]
    omega
lemma powStep_iterate (a k : ℕ) : ((fun z : ℕ×ℕ => (z.1,z.1*z.2))^[k]) (a,1)=(a,a^k) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply',ih,pow_succ]; simp [mul_comm]
lemma controlled_powStep : Controlled powStepCode := by unfold powStepCode; repeat first
                                                                              | assumption
                                                                              | exact controlled_atomic _ trivial
                                                                              | apply controlled_compose
                                                                              | apply controlled_both
                                                                              | apply controlled_branch
lemma polySafe_powCode : PolySafe powCode (fun S x => x.1.bits.length≤S ∧ x.2≤S) := by
  let g : SizePolynomial := .mul (.constant 10) (.mul (.add .input (.constant 1)) (.add .input (.constant 1)))
  have hg (S : ℕ) : g.eval S=10*(S+1)^2 := by simp [g,SizePolynomial.eval,pow_two]
  let R : ℕ → Value (.prod .nat NN) → Prop := fun S x => x.1≤S ∧ x.2.1.bits.length≤S ∧ x.2.2=1
  have hi : PolySafe (iterateNat powStepCode) R := by
    refine polySafe_iterateNat powStepCode R (fun S z => width z≤g.eval S)
      (polySafe_of_controlled _ controlled_powStep _ g (by intros; assumption)) g ?_ ?_ ?_
    · intro S k z hx
      obtain ⟨a,v⟩ := z
      dsimp [R] at hx
      rcases hx with ⟨hk,ha,rfl⟩
      rw [hg,width_pair (a:=.nat) (b:=.nat),width_nat,width_nat]
      have h1 : (1:ℕ).bits.length=1 := rfl
      rw [h1]
      calc
        _ ≤ S+(2*S+1+1) := Nat.add_le_add hk (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1) 1)
        _ ≤ _ := by nlinarith
    · intro n O S k z hx j hj y hy
      obtain ⟨a,v⟩ := z
      dsimp [R] at hx
      rcases hx with ⟨hk,ha,rfl⟩
      rw [iterateM_total (run O powStepCode) (fun z : ℕ×ℕ => (z.1,z.1*z.2)) (fun _ => rfl),powStep_iterate] at hy
      cases hy
      rw [width_pair (a:=.nat) (b:=.nat),width_nat,width_nat,hg]
      have hh := bits_length_pow a j
      have hm : j*a.bits.length≤S*S := Nat.mul_le_mul (hj.trans hk) ha
      have hb := hh.trans (Nat.add_le_add_right hm 1)
      calc
        _ ≤ 2*S+1+(S*S+1) := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1) hb
        _ ≤ _ := by nlinarith
    · intro n O S k z hx j hj y hy
      obtain ⟨a,v⟩ := z
      dsimp [R] at hx
      rcases hx with ⟨hk,ha,rfl⟩
      rw [iterateM_total (run O powStepCode) (fun z : ℕ×ℕ => (z.1,z.1*z.2)) (fun _ => rfl),powStep_iterate] at hy
      cases hy
      rw [width_pair (a:=.nat) (b:=.nat),width_nat,width_nat,hg]
      have hh := bits_length_pow a j
      have hm : j*a.bits.length≤S*S := Nat.mul_le_mul (hj.le.trans hk) ha
      have hb := hh.trans (Nat.add_le_add_right hm 1)
      calc
        _ ≤ 2*S+1+(S*S+1) := Nat.add_le_add (Nat.add_le_add_right (Nat.mul_le_mul_left 2 ha) 1) hb
        _ ≤ _ := by nlinarith
  unfold powCode
  apply polySafe_compose _ _ _ R
    (polySafe_of_controlled _ (by repeat first
                                    | assumption
                                    | exact controlled_atomic _ trivial
                                    | apply controlled_compose
                                    | apply controlled_both
                                    | apply controlled_branch) _ (.add (.mul (.constant 3) .input) (.constant 1)) (by
      intro S x hx
      obtain ⟨a,k⟩ := x
      dsimp only [Prod.fst,Prod.snd] at hx
      rw [width_pair (a:=.nat) (b:=.nat),width_nat,width_nat]
      have hk : k.bits.length≤S := (bits_length_le_value k).trans hx.2
      dsimp [SizePolynomial.eval]
      omega)) (polySafe_post _ _ R hi (by repeat first
                                            | assumption
                                            | exact controlled_atomic _ trivial
                                            | apply controlled_compose
                                            | apply controlled_both
                                            | apply controlled_branch))
  intro n O S x hx y hy
  cases hy
  exact ⟨hx.2,hx.1,rfl⟩
lemma polySafe_ratPowCode : PolySafe ratPowCode (fun S x => width x.1≤S ∧ x.2≤S) := by
  have hwidth : ∀ S x,(width (a:=NN) x.1≤S ∧ x.2≤S) →
      width (a:=.prod NN .nat) x≤3*S+1 := by
    intro S x hx
    obtain ⟨q,k⟩ := x
    dsimp only [Prod.fst,Prod.snd] at hx
    rw [width_pair (a:=NN) (b:=.nat),width_nat]
    have hk : k.bits.length≤S := (bits_length_le_value k).trans hx.2
    omega
  unfold ratPowCode
  apply polySafe_post _ _ _ _ controlled_normalizeRat
  apply polySafe_both
  · apply polySafe_compose _ _ _ _
      (polySafe_of_controlled _ (by repeat first
                                      | assumption
                                      | exact controlled_atomic _ trivial
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch) _ (.add (.mul (.constant 3) .input) (.constant 1)) hwidth) polySafe_powCode
    intro n O S x hx y hy
    cases hy
    refine ⟨?_,hx.2⟩
    obtain ⟨⟨a,b⟩,k⟩ := x
    dsimp only [Prod.fst,Prod.snd] at hx ⊢
    rw [width_pair (a:=.nat) (b:=.nat),width_nat,width_nat] at hx
    omega
  · apply polySafe_compose _ _ _ _
      (polySafe_of_controlled _ (by repeat first
                                      | assumption
                                      | exact controlled_atomic _ trivial
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch) _ (.add (.mul (.constant 3) .input) (.constant 1)) hwidth) polySafe_powCode
    intro n O S x hx y hy
    cases hy
    refine ⟨?_,hx.2⟩
    obtain ⟨⟨a,b⟩,k⟩ := x
    dsimp only [Prod.fst,Prod.snd] at hx ⊢
    rw [width_pair (a:=.nat) (b:=.nat),width_nat,width_nat] at hx
    omega

lemma run_both_parts {n : ℕ} (O : IndependenceOracle n) {a b c : DataType}
    (p : Expression a b) (q : Expression a c) (x : Value a) (z : Value (.prod b c))
    (hz : run O (both p q) x=some z) : run O p x=some z.1 ∧ run O q x=some z.2 := by
  rw [run_both] at hz
  cases hp : run O p x with
  | none => simp [hp] at hz
  | some y =>
    simp only [hp,Option.bind_some] at hz
    cases hq : run O q x with
    | none => simp [hq] at hz
    | some w =>
      simp only [hq,Option.map_some,Option.some.injEq] at hz
      subst z
      exact ⟨rfl,rfl⟩
lemma width_fst {a b : DataType} (x : Value (.prod a b)) : width x.1≤width x := by
  obtain ⟨p,q⟩ := x; simp only [width_pair]; omega
lemma width_snd {a b : DataType} (x : Value (.prod a b)) : width x.2≤width x := by
  obtain ⟨p,q⟩ := x; simp only [width_pair]; omega
lemma polySafe_ratPowerAfter {a : DataType} (p : Expression a (.prod NN .nat))
    (R : ℕ → Value a → Prop) (hp : PolySafe p R) (g : SizePolynomial)
    (hg : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R S x → ∀ y,run O p x=some y → y.2≤g.eval S) :
    PolySafe (p >>> ratPowCode) R := by
  obtain ⟨f,hf⟩ := hp
  let t : SizePolynomial := .add f g
  apply polySafe_compose p ratPowCode R (fun S y => width y.1≤t.eval S ∧ y.2≤t.eval S)
    ⟨f,hf⟩ (polySafe_reparam _ _ polySafe_ratPowCode t)
  intro n O S x hx y hy
  have hh := (width_fst y).trans (safe_output (hf O S x hx) hy)
  exact ⟨hh.trans (Nat.le_add_right _ _),(hg O S x hx y hy).trans (Nat.le_add_left _ _)⟩
lemma polySafe_preControlled {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : ℕ → Value a → Prop) (Q : ℕ → Value b → Prop) (hp : Controlled p)
    (g : SizePolynomial) (hw : ∀ S x,R S x → width x≤g.eval S)
    (hq : PolySafe q Q)
    (hh : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R S x → ∀ y,run O p x=some y → Q S y) :
    PolySafe (p >>> q) R :=
  polySafe_compose _ _ _ _ (polySafe_of_controlled p hp R g hw) hq hh

lemma bankEval_rest_suffix {A : Type*} (t : DrawTree A) (bank : Bank) :
    ∃ pre,bank=pre++(bankEval t bank).2 := by
  induction t generalizing bank with
  | leaf a => exact ⟨[],rfl⟩
  | draw v k ih =>
    cases bank with
    | nil => exact ⟨[],rfl⟩
    | cons row bank =>
      simp only [bankEval]
      split
      · exact ⟨[row],rfl⟩
      · rename_i i hi
        obtain ⟨pre,hpre⟩ := ih ⟨i,rejectValue_lt _ _ _ hi⟩ bank
        exact ⟨row::pre,congrArg (List.cons row) hpre⟩
lemma bankEval_rest_width {A : Type*} (t : DrawTree A) (bank : Bank) :
    width (a:=BankData) (bankEval t bank).2≤width (a:=BankData) bank := by
  obtain ⟨pre,hpre⟩ := bankEval_rest_suffix t bank
  calc
    width (a:=BankData) (bankEval t bank).2 ≤ width (a:=BankData) (pre ++ (bankEval t bank).2) := by
      rw [width_list_append (a:=RandomRows)]; exact Nat.le_add_left _ _
    _ = width (a:=BankData) bank := congrArg (width (a:=BankData)) hpre.symm
namespace Effect
lemma RealizesLaw.outputs {n : ℕ} {O : IndependenceOracle n} {A : Type*} {a b : DataType}
    {p : Effect a b} {e : A → Value b} {x : Value a} {t : DrawTree A}
    (h : RealizesLaw O p e x t) (bank : Bank) :
    ∃ y : Option A,∃ rest : Bank,
      run O p (x,bank)=some (optionalValue b (y.map e),rest) ∧ width (a:=BankData) rest≤width (a:=BankData) bank := by
  obtain ⟨u,hu,hp⟩ := h
  exact ⟨(bankEval u bank).1,(bankEval u bank).2,hp bank,bankEval_rest_width u bank⟩
end Effect
lemma width_optionalValue {a : DataType} (x : Option (Value a)) (W : ℕ)
    (h : ∀ y,x=some y → width y≤W) : width (a:=Optional a) (optionalValue a x)≤width (zeroValue a)+W+3 := by
  cases x with
  | none => simp only [optionalValue,optionData,width_pair (a:=.bool) (b:=a),width_bool]; omega
  | some y =>
    have hh := h y rfl
    simp only [optionalValue,optionData,width_pair (a:=.bool) (b:=a),width_bool]
    omega
lemma width_optionEncode {A : Type*} {a : DataType} (e : A → Value a) (x : Option A) (W : ℕ)
    (h : ∀ y,width (e y)≤W) : width (optionEncode e x)≤width (zeroValue a)+W+3 := by
  apply width_optionalValue (x.map e) W
  intro y hy
  obtain ⟨z,hz,he⟩ := Option.map_eq_some_iff.mp hy
  subst y
  exact h z

open Expression
lemma learningRatio_height (xs : List (Word×Word)) (p r : ℕ) :
    pairHeight (rationalPair (learningRatio xs p r))≤width (a:=SampleData) xs+1 := by
  rw [learningRatio,rationalPair_div]
  apply (pairHeight_normalize _ _).trans
  have ha := bits_length_le_value (countPlainValue xs)
  have hb := bits_length_le_value (countDefectValue xs p r)
  have hc : countPlainValue xs≤xs.length := List.countP_le_length
  have hd : countDefectValue xs p r≤xs.length := List.countP_le_length
  have he := list_length_le_width (a:=StateData) xs
  dsimp only [pairHeight]
  omega
lemma run_weightStep_raw {n : ℕ} (O : IndependenceOracle n) (p r a b : ℕ) (xs : List (Word×Word)) :
    run O weightStep (xs,((p,r),(a,b)))=some ((p,r),
      if p=r then (a,b) else
      normalizePair (a*(rationalPair (learningRatio xs p r)).1)
        (b*(rationalPair (learningRatio xs p r)).2)) := by
  simp only [weightStep,run_both,run_compose,run_fst,run_snd,Option.bind_some,run_applyIf]
  rw [run_natEqual]
  by_cases h : p=r
  · simp [h]
  · simp only [h,decide_false,Option.bind_some,Bool.false_eq_true,ite_false,Option.map_some]
    rw [run_learningRatio]
    simp only [Option.bind_some,Option.map_some]
    rw [run_ratMul_raw]; rfl
lemma weightStep_height {n : ℕ} (O : IndependenceOracle n) (xs : Value SampleData)
    (z y : Value (.prod NN NN)) (hy : run O weightStep (xs,z)=some y) :
    y.1=z.1 ∧ pairHeight y.2≤pairHeight z.2+width xs+1 := by
  obtain ⟨⟨p,r⟩,⟨a,b⟩⟩ := z
  rw [run_weightStep_raw] at hy
  cases hy
  refine ⟨rfl,?_⟩
  split_ifs with h
  · omega
  · have hh := pairHeight_ratMul_raw a b (rationalPair (learningRatio xs p r)).1
      (rationalPair (learningRatio xs p r)).2
    have hl := learningRatio_height xs p r
    simpa only [Prod.eta,Prod.snd,Nat.add_assoc] using hh.trans (Nat.add_le_add_left hl (pairHeight (a,b)))
lemma fold_weight_height {n : ℕ} (O : IndependenceOracle n) (xs : Value HistoryData)
    (z y : Value (.prod NN NN)) (hy : foldValue (run O weightStep) xs z=some y) :
    y.1=z.1 ∧ pairHeight y.2≤pairHeight z.2+width xs := by
  induction xs generalizing z with
  | nil => cases hy; exact ⟨rfl,by simp⟩
  | cons x xs ih =>
    rw [foldValue] at hy
    cases he : run O weightStep (x,z) with
    | none => simp [he] at hy
    | some w =>
      simp only [he,Option.bind_some] at hy
      have h₁ := weightStep_height O x z w he
      have h₂ := ih w hy
      refine ⟨h₂.1.trans h₁.1,?_⟩
      rw [width_cons (a:=SampleData)]
      omega
lemma controlled_weightFold : Controlled (.fold weightStep) := by
  apply controlled_fold weightStep controlled_weightStep (.mul (.constant 6) .input)
  intro n O xs z pre post he y hy
  have hh := fold_weight_height O pre z y hy
  have hp : width (a:=HistoryData) pre≤width (a:=HistoryData) xs := by rw [he,width_list_append]; omega
  have hw := width_le_pairHeight y.2
  have hz := pairHeight_le_width z.2
  rw [width_pair (a:=NN) (b:=NN),hh.1]
  simp only [SizePolynomial.eval,width_pair (a:=HistoryData) (b:=.prod NN NN),width_pair (a:=NN) (b:=NN)]
  omega
lemma controlled_historyWeight : Controlled historyWeightCode := by
  have h := controlled_weightFold
  unfold historyWeightCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
lemma controlled_multiplier : Controlled multiplierCode := by
  have h₁ := controlled_historyWeight
  have h₂ := controlled_defectPairs
  have h₃ := controlled_plainCode
  unfold multiplierCode
  repeat first
    | assumption
    | exact controlled_atomic _ trivial
    | exact controlled_wordRange
    | exact controlled_boolNot
    | exact controlled_boolAnd
    | exact controlled_boolOr
    | exact controlled_natEqual
    | exact controlled_natEqZero
    | exact controlled_natSub
    | exact controlled_natDiv
    | exact controlled_natMod
    | exact controlled_natDivRem
    | exact controlled_swap
    | exact controlled_listLength
    | exact controlled_wordLength
    | exact controlled_fromList
    | exact controlled_listReverse
    | exact controlled_listAppend
    | exact controlled_productCode
    | exact controlled_wordGet
    | exact controlled_wordNot
    | exact controlled_wordCount
    | exact controlled_deficiency
    | exact controlled_listAll
    | exact controlled_splitAt
    | exact controlled_take
    | exact controlled_drop
    | exact controlled_headD
    | exact controlled_getD
    | exact controlled_normalizeRat
    | exact controlled_ratAdd
    | exact controlled_ratMul
    | exact controlled_ratDiv
    | exact controlled_ratLess
    | exact controlled_ratMinOne
    | exact controlled_ratSum
    | exact controlled_ratProduct
    | apply controlled_mapWith
    | apply controlled_filterWith
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn
    | apply controlled_applyIf
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_compose
    | apply controlled_both
    | apply controlled_branch
    | apply controlled_applyIf
    | apply controlled_onLeft
    | apply controlled_onRight
    | apply controlled_letIn

open Expression
lemma controlled_rho : Controlled rhoCode := by unfold rhoCode; repeat first
                                                                  | assumption
                                                                  | exact controlled_atomic _ trivial
                                                                  | exact controlled_wordRange
                                                                  | exact controlled_boolNot
                                                                  | exact controlled_boolAnd
                                                                  | exact controlled_boolOr
                                                                  | exact controlled_natEqual
                                                                  | exact controlled_natEqZero
                                                                  | exact controlled_natSub
                                                                  | exact controlled_natDiv
                                                                  | exact controlled_natMod
                                                                  | exact controlled_natDivRem
                                                                  | exact controlled_swap
                                                                  | exact controlled_listLength
                                                                  | exact controlled_wordLength
                                                                  | exact controlled_fromList
                                                                  | exact controlled_listReverse
                                                                  | exact controlled_listAppend
                                                                  | exact controlled_productCode
                                                                  | exact controlled_wordGet
                                                                  | exact controlled_wordNot
                                                                  | exact controlled_wordCount
                                                                  | exact controlled_deficiency
                                                                  | exact controlled_listAll
                                                                  | exact controlled_splitAt
                                                                  | exact controlled_take
                                                                  | exact controlled_drop
                                                                  | exact controlled_headD
                                                                  | exact controlled_getD
                                                                  | exact controlled_normalizeRat
                                                                  | exact controlled_ratAdd
                                                                  | exact controlled_ratMul
                                                                  | exact controlled_ratDiv
                                                                  | exact controlled_ratLess
                                                                  | exact controlled_ratMinOne
                                                                  | exact controlled_ratSum
                                                                  | exact controlled_ratProduct
                                                                  | apply controlled_mapWith
                                                                  | apply controlled_filterWith
                                                                  | apply controlled_onLeft
                                                                  | apply controlled_onRight
                                                                  | apply controlled_letIn
                                                                  | apply controlled_applyIf
                                                                  | apply controlled_compose
                                                                  | apply controlled_both
                                                                  | apply controlled_branch
                                                                  | apply controlled_compose
                                                                  | apply controlled_both
                                                                  | apply controlled_branch
                                                                  | apply controlled_applyIf
                                                                  | apply controlled_onLeft
                                                                  | apply controlled_onRight
                                                                  | apply controlled_letIn
lemma run_deficiency_le {n : ℕ} (O : IndependenceOracle n) (r : ℕ) (x y : Word) (z : ℕ)
    (hz : run O deficiencyCode (r,(x,y))=some z) : z≤x.length+r := by
  simp only [deficiencyCode,run_compose,run_both,run_fst,run_snd,Option.bind_some,Option.map_some] at hz
  rw [run_wordLength,run_wordCount,run_wordNot] at hz
  simp only [run,Option.bind_some,Option.map_some] at hz
  split_ifs at hz <;> simp_all only [Option.bind_none,Option.map_none,Option.bind_some,Option.map_some] <;> try contradiction
  rw [run_natSub] at hz
  cases hz
  exact Nat.sub_le _ _
def weightSmall (S : ℕ) (x : Value WeightInput) : Prop :=
  width x≤S ∧ x.1.1.1≤S ∧ x.1.1.2≤S
lemma polySafe_anneal : PolySafe annealCode weightSmall := by
  have hrho := controlled_rho
  have hi : PolySafe
      (both (snd >>> fst >>> wordLength >>> rhoCode) (fst >>> fst >>> snd) >>> ratPowCode) weightSmall := by
    apply polySafe_ratPowerAfter _ _
      (polySafe_of_controlled _ (by repeat first
                                      | assumption
                                      | exact controlled_atomic _ trivial
                                      | exact controlled_wordRange
                                      | exact controlled_boolNot
                                      | exact controlled_boolAnd
                                      | exact controlled_boolOr
                                      | exact controlled_natEqual
                                      | exact controlled_natEqZero
                                      | exact controlled_natSub
                                      | exact controlled_natDiv
                                      | exact controlled_natMod
                                      | exact controlled_natDivRem
                                      | exact controlled_swap
                                      | exact controlled_listLength
                                      | exact controlled_wordLength
                                      | exact controlled_fromList
                                      | exact controlled_listReverse
                                      | exact controlled_listAppend
                                      | exact controlled_productCode
                                      | exact controlled_wordGet
                                      | exact controlled_wordNot
                                      | exact controlled_wordCount
                                      | exact controlled_deficiency
                                      | exact controlled_listAll
                                      | exact controlled_splitAt
                                      | exact controlled_take
                                      | exact controlled_drop
                                      | exact controlled_headD
                                      | exact controlled_getD
                                      | exact controlled_normalizeRat
                                      | exact controlled_ratAdd
                                      | exact controlled_ratMul
                                      | exact controlled_ratDiv
                                      | exact controlled_ratLess
                                      | exact controlled_ratMinOne
                                      | exact controlled_ratSum
                                      | exact controlled_ratProduct
                                      | apply controlled_mapWith
                                      | apply controlled_filterWith
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn
                                      | apply controlled_applyIf
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_applyIf
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn) _ .input (by intro S x hx; exact hx.1)) .input
    intro n O S x hx y hy
    have hh := (run_both_parts O _ _ x y hy).2
    change some x.1.1.2=some y.2 at hh
    exact (Option.some.inj hh) ▸ hx.2.2
  unfold annealCode
  apply polySafe_ratPowerAfter _ _
    (polySafe_both _ _ _ hi (polySafe_of_controlled _ (by repeat first
                                                            | assumption
                                                            | exact controlled_atomic _ trivial
                                                            | exact controlled_wordRange
                                                            | exact controlled_boolNot
                                                            | exact controlled_boolAnd
                                                            | exact controlled_boolOr
                                                            | exact controlled_natEqual
                                                            | exact controlled_natEqZero
                                                            | exact controlled_natSub
                                                            | exact controlled_natDiv
                                                            | exact controlled_natMod
                                                            | exact controlled_natDivRem
                                                            | exact controlled_swap
                                                            | exact controlled_listLength
                                                            | exact controlled_wordLength
                                                            | exact controlled_fromList
                                                            | exact controlled_listReverse
                                                            | exact controlled_listAppend
                                                            | exact controlled_productCode
                                                            | exact controlled_wordGet
                                                            | exact controlled_wordNot
                                                            | exact controlled_wordCount
                                                            | exact controlled_deficiency
                                                            | exact controlled_listAll
                                                            | exact controlled_splitAt
                                                            | exact controlled_take
                                                            | exact controlled_drop
                                                            | exact controlled_headD
                                                            | exact controlled_getD
                                                            | exact controlled_normalizeRat
                                                            | exact controlled_ratAdd
                                                            | exact controlled_ratMul
                                                            | exact controlled_ratDiv
                                                            | exact controlled_ratLess
                                                            | exact controlled_ratMinOne
                                                            | exact controlled_ratSum
                                                            | exact controlled_ratProduct
                                                            | apply controlled_mapWith
                                                            | apply controlled_filterWith
                                                            | apply controlled_onLeft
                                                            | apply controlled_onRight
                                                            | apply controlled_letIn
                                                            | apply controlled_applyIf
                                                            | apply controlled_compose
                                                            | apply controlled_both
                                                            | apply controlled_branch
                                                            | apply controlled_compose
                                                            | apply controlled_both
                                                            | apply controlled_branch
                                                            | apply controlled_applyIf
                                                            | apply controlled_onLeft
                                                            | apply controlled_onRight
                                                            | apply controlled_letIn) _ .input (by intro S x hx; exact hx.1)))
    (.mul (.constant 2) .input)
  intro n O S x hx y hy
  have hh := (run_both_parts O _ _ x y hy).2
  change run O deficiencyCode (x.1.1.1,x.2)=some y.2 at hh
  have hb := run_deficiency_le O x.1.1.1 x.2.1 x.2.2 y.2 hh
  have hw : x.2.1.length≤S := (width_fst (a:=.word) (b:=.word) x.2).trans ((width_snd x).trans hx.1)
  dsimp only [SizePolynomial.eval]
  exact hb.trans ((Nat.add_le_add hw hx.2.1).trans_eq (by omega))
lemma polySafe_weight : PolySafe weightCode weightSmall := by
  have hm := controlled_multiplier
  unfold weightCode
  exact polySafe_post _ _ _ (polySafe_both _ _ _
    (polySafe_of_controlled _ (by repeat first
                                    | assumption
                                    | exact controlled_atomic _ trivial
                                    | exact controlled_wordRange
                                    | exact controlled_boolNot
                                    | exact controlled_boolAnd
                                    | exact controlled_boolOr
                                    | exact controlled_natEqual
                                    | exact controlled_natEqZero
                                    | exact controlled_natSub
                                    | exact controlled_natDiv
                                    | exact controlled_natMod
                                    | exact controlled_natDivRem
                                    | exact controlled_swap
                                    | exact controlled_listLength
                                    | exact controlled_wordLength
                                    | exact controlled_fromList
                                    | exact controlled_listReverse
                                    | exact controlled_listAppend
                                    | exact controlled_productCode
                                    | exact controlled_wordGet
                                    | exact controlled_wordNot
                                    | exact controlled_wordCount
                                    | exact controlled_deficiency
                                    | exact controlled_listAll
                                    | exact controlled_splitAt
                                    | exact controlled_take
                                    | exact controlled_drop
                                    | exact controlled_headD
                                    | exact controlled_getD
                                    | exact controlled_normalizeRat
                                    | exact controlled_ratAdd
                                    | exact controlled_ratMul
                                    | exact controlled_ratDiv
                                    | exact controlled_ratLess
                                    | exact controlled_ratMinOne
                                    | exact controlled_ratSum
                                    | exact controlled_ratProduct
                                    | apply controlled_mapWith
                                    | apply controlled_filterWith
                                    | apply controlled_onLeft
                                    | apply controlled_onRight
                                    | apply controlled_letIn
                                    | apply controlled_applyIf
                                    | apply controlled_compose
                                    | apply controlled_both
                                    | apply controlled_branch
                                    | apply controlled_compose
                                    | apply controlled_both
                                    | apply controlled_branch
                                    | apply controlled_applyIf
                                    | apply controlled_onLeft
                                    | apply controlled_onRight
                                    | apply controlled_letIn) _ .input (by intro S x hx; exact hx.1)) polySafe_anneal) controlled_ratMul

abbrev OraclePredicate (a : DataType) := (n : ℕ) → IndependenceOracle n → ℕ → Value a → Prop

def OracleSafe {a b : DataType} (p : Expression a b) (R : OraclePredicate a) : Prop :=
  ∃ f : SizePolynomial,∀ {n : ℕ} (O : IndependenceOracle n) S x,R n O S x → Safe O (f.eval S) p x
lemma oracleSafe_lift {a b : DataType} (p : Expression a b) (R : ℕ → Value a → Prop)
    (h : PolySafe p R) : OracleSafe p (fun _ _ => R) := h
lemma oracleSafe_controlled {a b : DataType} (p : Expression a b) (hp : Controlled p)
    (R : OraclePredicate a) (g : SizePolynomial)
    (hg : ∀ n O S x,R n O S x → width x≤g.eval S) : OracleSafe p R := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨f.subst g,fun O S x hx => ?_⟩
  apply safe_mono p x (hf O x)
  rw [SizePolynomial.eval_subst]
  exact f.monotone (hg _ O S x hx)
lemma oracleSafe_mono {a b : DataType} (p : Expression a b) {R Q : OraclePredicate a}
    (hp : OracleSafe p Q) (h : ∀ n O S x,R n O S x → Q n O S x) : OracleSafe p R := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f,fun O S x hx => hf O S x (h _ O S x hx)⟩
lemma oracleSafe_reparam {a b : DataType} (p : Expression a b) (R : OraclePredicate a)
    (hp : OracleSafe p R) (g : SizePolynomial) : OracleSafe p (fun n O S x => R n O (g.eval S) x) := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f.subst g,fun O S x hx => by rw [SizePolynomial.eval_subst]; exact hf O _ x hx⟩
lemma oracleSafe_compose {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : OraclePredicate a) (Q : OraclePredicate b) (hp : OracleSafe p R) (hq : OracleSafe q Q)
    (h : ∀ n O S x,R n O S x → ∀ y,run O p x=some y → Q n O S y) : OracleSafe (p >>> q) R := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add f g,fun O S x hx => ?_⟩
  apply safe_compose O p q x
  · exact safe_mono p x (hf O S x hx) (Nat.le_add_right _ _)
  · intro y hy
    exact safe_mono q y (hg O S y (h _ O S x hx y hy)) (Nat.le_add_left _ _)
lemma oracleSafe_both {a b c : DataType} (p : Expression a b) (q : Expression a c)
    (R : OraclePredicate a) (hp : OracleSafe p R) (hq : OracleSafe q R) : OracleSafe (both p q) R := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨g,hg⟩ := hq
  refine ⟨.add (.mul (.constant 3) (.add f g)) (.constant 1),fun O S x hx => ?_⟩
  apply safe_both O p q x
  · exact safe_mono p x (hf O S x hx) (Nat.le_add_right _ _)
  · exact safe_mono q x (hg O S x hx) (Nat.le_add_left _ _)
lemma oracleSafe_post {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : OraclePredicate a) (hp : OracleSafe p R) (hq : Controlled q) : OracleSafe (p >>> q) R := by
  obtain ⟨f,hf⟩ := hp
  apply oracleSafe_compose p q R (fun _ _ S y => width y≤f.eval S) ⟨f,hf⟩
    (oracleSafe_controlled q hq _ f (by intros; assumption))
  intro n O S x hx y hy
  exact safe_output (hf O S x hx) hy
lemma oracleSafe_pull {a b c : DataType} (p : Expression a b) (q : Expression b c)
    (R : OraclePredicate a) (Q : OraclePredicate b) (hp : Controlled p)
    (g : SizePolynomial) (hw : ∀ n O S x,R n O S x → width x≤g.eval S)
    (hq : OracleSafe q Q)
    (hh : ∀ n O S x,R n O S x → ∀ y,run O p x=some y → Q n O S y) : OracleSafe (p >>> q) R :=
  oracleSafe_compose p q R Q (oracleSafe_controlled p hp R g hw) hq hh
lemma oracleSafe_input_bound {a b : DataType} (p : Expression a b) (R : OraclePredicate a)
    (hp : OracleSafe p R) : ∃ f : SizePolynomial,∀ n O S x,R n O S x → width x≤f.eval S := by
  obtain ⟨f,hf⟩ := hp
  exact ⟨f,fun _ O S x hx => safe_input (hf O S x hx)⟩
lemma oracleSafe_applyIf {a b : DataType} (t : Expression a .bool) (p q : Expression a b)
    (R : OraclePredicate a) (ht : OracleSafe t R)
    (hp : OracleSafe p (fun n O S x => R n O S x ∧ run O t x=some false))
    (hq : OracleSafe q (fun n O S x => R n O S x ∧ run O t x=some true)) :
    OracleSafe (applyIf t p q) R := by
  have hid : OracleSafe (ident (a:=a)) R := by
    obtain ⟨f,hf⟩ := oracleSafe_input_bound t R ht
    exact oracleSafe_controlled _ (by repeat first
                                        | assumption
                                        | exact controlled_atomic _ trivial
                                        | exact controlled_wordRange
                                        | exact controlled_boolNot
                                        | exact controlled_boolAnd
                                        | exact controlled_boolOr
                                        | exact controlled_natEqual
                                        | exact controlled_natEqZero
                                        | exact controlled_natSub
                                        | exact controlled_natDiv
                                        | exact controlled_natMod
                                        | exact controlled_natDivRem
                                        | exact controlled_swap
                                        | exact controlled_listLength
                                        | exact controlled_wordLength
                                        | exact controlled_fromList
                                        | exact controlled_listReverse
                                        | exact controlled_listAppend
                                        | exact controlled_productCode
                                        | exact controlled_wordGet
                                        | exact controlled_wordNot
                                        | exact controlled_wordCount
                                        | exact controlled_deficiency
                                        | exact controlled_listAll
                                        | exact controlled_splitAt
                                        | exact controlled_take
                                        | exact controlled_drop
                                        | exact controlled_headD
                                        | exact controlled_getD
                                        | exact controlled_normalizeRat
                                        | exact controlled_ratAdd
                                        | exact controlled_ratMul
                                        | exact controlled_ratDiv
                                        | exact controlled_ratLess
                                        | exact controlled_ratMinOne
                                        | exact controlled_ratSum
                                        | exact controlled_ratProduct
                                        | apply controlled_mapWith
                                        | apply controlled_filterWith
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn
                                        | apply controlled_applyIf
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_compose
                                        | apply controlled_both
                                        | apply controlled_branch
                                        | apply controlled_applyIf
                                        | apply controlled_onLeft
                                        | apply controlled_onRight
                                        | apply controlled_letIn) R f hf
  have hboth := oracleSafe_both t ident R ht hid
  obtain ⟨f,hf⟩ := hboth
  obtain ⟨g,hg⟩ := hp
  obtain ⟨k,hk⟩ := hq
  unfold applyIf
  apply oracleSafe_compose (both t ident) (branch p q) R
    (fun n O S z => width z≤f.eval S ∧ R n O S z.2 ∧ run O t z.2=some z.1) ⟨f,hf⟩
  · refine ⟨.add f (.add g k),fun O S z hz => ?_⟩
    obtain ⟨v,x⟩ := z
    refine ⟨hz.1.trans (Nat.le_add_right _ _),?_,?_⟩
    · intro y hy
      cases v
      · exact (safe_output (hg O S x ⟨hz.2.1,hz.2.2⟩) hy).trans (by dsimp [SizePolynomial.eval]; omega)
      · exact (safe_output (hk O S x ⟨hz.2.1,hz.2.2⟩) hy).trans (by dsimp [SizePolynomial.eval]; omega)
    · cases v
      · exact safe_mono p x (hg O S x ⟨hz.2.1,hz.2.2⟩) (by dsimp [SizePolynomial.eval]; omega)
      · exact safe_mono q x (hk O S x ⟨hz.2.1,hz.2.2⟩) (by dsimp [SizePolynomial.eval]; omega)
  · intro n O S x hx z hz
    have hh := run_both_parts O t ident x z hz
    have he : x=z.2 := Option.some.inj hh.2
    exact ⟨safe_output (hf O S x hx) hz,he ▸ hx,he ▸ hh.1⟩

lemma oracleSafe_fold {a b : DataType} (p : Expression (.prod a b) b)
    (R : OraclePredicate (.prod (.list a) b)) (Q : OraclePredicate (.prod a b))
    (hp : OracleSafe p Q) (g : SizePolynomial)
    (hinput : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R n O S x → width x≤g.eval S)
    (hacc : ∀ {n : ℕ} (O : IndependenceOracle n) S xs z,R n O S (xs,z) →
      ∀ pre post,xs=pre++post → ∀ y,foldValue (run O p) pre z=some y → width y≤g.eval S)
    (hstep : ∀ {n : ℕ} (O : IndependenceOracle n) S xs z,R n O S (xs,z) →
      ∀ pre x post,xs=pre++x::post → ∀ y,foldValue (run O p) pre z=some y → Q n O S (x,y)) :
    OracleSafe (.fold p) R := by
  obtain ⟨f,hf⟩ := hp
  refine ⟨.add f g,fun O S x hx => ?_⟩
  obtain ⟨xs,z⟩ := x
  refine ⟨(hinput O S (xs,z) hx).trans (Nat.le_add_left _ _),?_,?_⟩
  · intro y hy
    exact (hacc O S xs z hx xs [] (by simp) y hy).trans (Nat.le_add_left _ _)
  · apply foldSafe_prefix
    intro pre x post he y hy
    exact safe_mono p (x,y) (hf O S (x,y) (hstep O S xs z hx pre x post he y hy))
      (Nat.le_add_right _ _)

lemma oracleSafe_iterateNat {a : DataType} (p : Expression a a)
    (R : OraclePredicate (.prod .nat a)) (Q : OraclePredicate a)
    (hp : OracleSafe p Q) (g : SizePolynomial)
    (hinput : ∀ {n : ℕ} (O : IndependenceOracle n) S k z,R n O S (k,z) → k+width (a:=a) z≤g.eval S)
    (hacc : ∀ {n : ℕ} (O : IndependenceOracle n) S k z,R n O S (k,z) →
      ∀ j,j≤k → ∀ y,iterateM (run O p) j z=some y → width (a:=a) y≤g.eval S)
    (hbody : ∀ {n : ℕ} (O : IndependenceOracle n) S k z,R n O S (k,z) →
      ∀ j,j<k → ∀ y,iterateM (run O p) j z=some y → Q n O S y) :
    OracleSafe (iterateNat p) R := by
  let T : SizePolynomial := .add (.mul (.constant 12) g) (.constant 4)
  have hnatwidth : ∀ {n : ℕ} (O : IndependenceOracle n) S x,R n O S x → width x≤T.eval S := by
    intro n O S x hx
    obtain ⟨k,z⟩ := x
    have hh : k+width (a:=a) z≤g.eval S := hinput O S k z hx
    have hb := bits_length_le_value k
    rw [width_pair (a:=.nat) (b:=a),width_nat]
    dsimp [T,SizePolynomial.eval]
    have h₁ := Nat.mul_le_mul_left 2 hh
    omega
  have hu : OracleSafe (onLeft (c:=a) unary) R := by
    unfold onLeft
    apply oracleSafe_both
    · apply oracleSafe_compose _ _ R (fun _ _ S k => k≤g.eval S)
        (oracleSafe_controlled Expression.fst (by repeat first
                                                    | assumption
                                                    | exact controlled_atomic _ trivial
                                                    | apply controlled_compose
                                                    | apply controlled_both
                                                    | apply controlled_branch) R T (fun n O => hnatwidth O))
        (oracleSafe_reparam unary (fun _ _ S k => k≤S) (oracleSafe_lift _ _ polySafe_unary) g)
      intro n O S x hx y hy
      obtain ⟨k,z⟩ := x
      simp only [run_fst, Option.some.injEq] at hy
      subst y
      have hh : k+width (a:=a) z≤g.eval S := hinput O S k z hx
      exact (Nat.le_add_right k (width (a:=a) z)).trans hh
    · exact oracleSafe_controlled Expression.snd (by repeat first
                                                       | assumption
                                                       | exact controlled_atomic _ trivial
                                                       | apply controlled_compose
                                                       | apply controlled_both
                                                       | apply controlled_branch) R T (fun n O => hnatwidth O)
  let Rw : OraclePredicate (.prod .word a) := fun n O S x => R n O S (x.1.length,x.2)
  let Rl : OraclePredicate (.prod (.list .bool) a) := fun n O S x => R n O S (x.1.length,x.2)
  have hw : ∀ {n : ℕ} (O : IndependenceOracle n) S x,Rw n O S x → width x≤T.eval S := by
    intro n O S x hx
    obtain ⟨w,z⟩ := x
    have hh : w.length+width (a:=a) z≤g.eval S := hinput O S w.length z hx
    rw [width_pair (a:=.word) (b:=a),width_word]
    dsimp [T,SizePolynomial.eval]
    omega
  have hfold : OracleSafe (.fold (snd >>> p)) Rl := by
    refine oracleSafe_fold (Expression.snd (a:=.bool) >>> p) Rl
      (fun n O S x => width x≤T.eval S ∧ Q n O S x.2) ?_ T ?_ ?_ ?_
    · apply oracleSafe_compose _ _ _ Q
        (oracleSafe_controlled Expression.snd (by repeat first
                                                    | assumption
                                                    | exact controlled_atomic _ trivial
                                                    | apply controlled_compose
                                                    | apply controlled_both
                                                    | apply controlled_branch) _ T (by intro n O S x hx; exact hx.1)) hp
      intro n O S x hx y hy
      cases hy
      exact hx.2
    · intro n O S x hx
      obtain ⟨xs,z⟩ := x
      have hh : xs.length+width (a:=a) z≤g.eval S := hinput O S xs.length z hx
      rw [width_pair (a:=.list .bool) (b:=a),width_list_bool]
      dsimp [T,SizePolynomial.eval]
      omega
    · intro n O S xs z hx pre post he y hy
      rw [foldValue_iterateM] at hy
      have hj : pre.length≤xs.length := by rw [he,List.length_append]; omega
      have hh := hacc O S xs.length z hx pre.length hj y hy
      dsimp [T,SizePolynomial.eval]
      omega
    · intro n O S xs z hx pre b post he y hy
      rw [foldValue_iterateM] at hy
      have hj : pre.length<xs.length := by rw [he,List.length_append,List.length_cons]; omega
      have hh := hacc O S xs.length z hx pre.length hj.le y hy
      refine ⟨?_,hbody O S xs.length z hx pre.length hj y hy⟩
      rw [width_pair (a:=.bool) (b:=a),width_bool]
      dsimp [T,SizePolynomial.eval]
      omega
  unfold iterateNat iterateWord
  apply oracleSafe_compose _ _ R Rw hu
  · apply oracleSafe_compose _ _ Rw Rl
      (oracleSafe_controlled _ (by unfold onLeft; repeat first
                                                    | assumption
                                                    | exact controlled_atomic _ trivial
                                                    | apply controlled_compose
                                                    | apply controlled_both
                                                    | apply controlled_branch) Rw T (fun n O => hw O)) hfold
    intro n O S x hx y hy
    cases hy
    exact hx
  · intro n O S x hx y hy
    obtain ⟨k,z⟩ := x
    obtain ⟨w,hw,hk⟩ := run_unary O k
    simp only [onLeft,run_both,run_compose,run_fst,run_snd,Option.bind_some,hw,Option.map_some] at hy
    cases hy
    change R n O S (w.length,z)
    rwa [hk]

namespace Effect
def bankScope {a : DataType} (R : OraclePredicate a) : OraclePredicate (.prod a BankData) :=
  fun n O S x => R n O S x.1 ∧ width (a:=BankData) x.2≤S
lemma scope_width {a b : DataType} (p : Expression a b) (R : OraclePredicate a)
    (hp : OracleSafe p R) : ∃ f : SizePolynomial,∀ n O S x,bankScope R n O S x → width x≤f.eval S := by
  obtain ⟨f,hf⟩ := oracleSafe_input_bound p R hp
  refine ⟨.add (.mul (.constant 2) f) (.add .input (.constant 1)),?_⟩
  intro n O S x hx
  have hh := hf n O S x.1 hx.1
  have hb : width (a:=BankData) x.2≤S := hx.2
  rw [width_pair (a:=a) (b:=BankData)]
  dsimp only [SizePolynomial.eval]
  omega
lemma safe_scope_fst {a b : DataType} (p : Expression a b) (R : OraclePredicate a)
    (hp : OracleSafe p R) : OracleSafe (fst (b:=BankData) >>> p) (bankScope R) := by
  obtain ⟨f,hf⟩ := scope_width p R hp
  apply oracleSafe_pull _ _ _ R (by repeat first
                                      | assumption
                                      | exact controlled_atomic _ trivial
                                      | exact controlled_wordRange
                                      | exact controlled_boolNot
                                      | exact controlled_boolAnd
                                      | exact controlled_boolOr
                                      | exact controlled_natEqual
                                      | exact controlled_natEqZero
                                      | exact controlled_natSub
                                      | exact controlled_natDiv
                                      | exact controlled_natMod
                                      | exact controlled_natDivRem
                                      | exact controlled_swap
                                      | exact controlled_listLength
                                      | exact controlled_wordLength
                                      | exact controlled_fromList
                                      | exact controlled_listReverse
                                      | exact controlled_listAppend
                                      | exact controlled_productCode
                                      | exact controlled_wordGet
                                      | exact controlled_wordNot
                                      | exact controlled_wordCount
                                      | exact controlled_deficiency
                                      | exact controlled_listAll
                                      | exact controlled_splitAt
                                      | exact controlled_take
                                      | exact controlled_drop
                                      | exact controlled_headD
                                      | exact controlled_getD
                                      | exact controlled_normalizeRat
                                      | exact controlled_ratAdd
                                      | exact controlled_ratMul
                                      | exact controlled_ratDiv
                                      | exact controlled_ratLess
                                      | exact controlled_ratMinOne
                                      | exact controlled_ratSum
                                      | exact controlled_ratProduct
                                      | apply controlled_mapWith
                                      | apply controlled_filterWith
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn
                                      | apply controlled_applyIf
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_compose
                                      | apply controlled_both
                                      | apply controlled_branch
                                      | apply controlled_applyIf
                                      | apply controlled_onLeft
                                      | apply controlled_onRight
                                      | apply controlled_letIn) f hf hp
  intro n O S x hx y hy
  cases hy
  exact hx.1
lemma safe_scope_controlled {a b c : DataType} (p : Expression a b) (q : Expression (.prod a BankData) c)
    (R : OraclePredicate a) (hp : OracleSafe p R) (hq : Controlled q) : OracleSafe q (bankScope R) := by
  obtain ⟨f,hf⟩ := scope_width p R hp
  exact oracleSafe_controlled q hq _ f hf
lemma oracleSafe_pure {a b : DataType} (p : Expression a b) (R : OraclePredicate a)
    (hp : OracleSafe p R) : OracleSafe (pure p) (bankScope R) := by
  unfold pure
  apply oracleSafe_both
  · apply oracleSafe_both
    · exact safe_scope_controlled p _ R hp (by repeat first
                                                 | assumption
                                                 | exact controlled_atomic _ trivial
                                                 | exact controlled_wordRange
                                                 | exact controlled_boolNot
                                                 | exact controlled_boolAnd
                                                 | exact controlled_boolOr
                                                 | exact controlled_natEqual
                                                 | exact controlled_natEqZero
                                                 | exact controlled_natSub
                                                 | exact controlled_natDiv
                                                 | exact controlled_natMod
                                                 | exact controlled_natDivRem
                                                 | exact controlled_swap
                                                 | exact controlled_listLength
                                                 | exact controlled_wordLength
                                                 | exact controlled_fromList
                                                 | exact controlled_listReverse
                                                 | exact controlled_listAppend
                                                 | exact controlled_productCode
                                                 | exact controlled_wordGet
                                                 | exact controlled_wordNot
                                                 | exact controlled_wordCount
                                                 | exact controlled_deficiency
                                                 | exact controlled_listAll
                                                 | exact controlled_splitAt
                                                 | exact controlled_take
                                                 | exact controlled_drop
                                                 | exact controlled_headD
                                                 | exact controlled_getD
                                                 | exact controlled_normalizeRat
                                                 | exact controlled_ratAdd
                                                 | exact controlled_ratMul
                                                 | exact controlled_ratDiv
                                                 | exact controlled_ratLess
                                                 | exact controlled_ratMinOne
                                                 | exact controlled_ratSum
                                                 | exact controlled_ratProduct
                                                 | apply controlled_mapWith
                                                 | apply controlled_filterWith
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn
                                                 | apply controlled_applyIf
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_compose
                                                 | apply controlled_both
                                                 | apply controlled_branch
                                                 | apply controlled_applyIf
                                                 | apply controlled_onLeft
                                                 | apply controlled_onRight
                                                 | apply controlled_letIn)
    · exact safe_scope_fst p R hp
  · exact safe_scope_controlled p _ R hp (by repeat first
                                               | assumption
                                               | exact controlled_atomic _ trivial
                                               | exact controlled_wordRange
                                               | exact controlled_boolNot
                                               | exact controlled_boolAnd
                                               | exact controlled_boolOr
                                               | exact controlled_natEqual
                                               | exact controlled_natEqZero
                                               | exact controlled_natSub
                                               | exact controlled_natDiv
                                               | exact controlled_natMod
                                               | exact controlled_natDivRem
                                               | exact controlled_swap
                                               | exact controlled_listLength
                                               | exact controlled_wordLength
                                               | exact controlled_fromList
                                               | exact controlled_listReverse
                                               | exact controlled_listAppend
                                               | exact controlled_productCode
                                               | exact controlled_wordGet
                                               | exact controlled_wordNot
                                               | exact controlled_wordCount
                                               | exact controlled_deficiency
                                               | exact controlled_listAll
                                               | exact controlled_splitAt
                                               | exact controlled_take
                                               | exact controlled_drop
                                               | exact controlled_headD
                                               | exact controlled_getD
                                               | exact controlled_normalizeRat
                                               | exact controlled_ratAdd
                                               | exact controlled_ratMul
                                               | exact controlled_ratDiv
                                               | exact controlled_ratLess
                                               | exact controlled_ratMinOne
                                               | exact controlled_ratSum
                                               | exact controlled_ratProduct
                                               | apply controlled_mapWith
                                               | apply controlled_filterWith
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn
                                               | apply controlled_applyIf
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_compose
                                               | apply controlled_both
                                               | apply controlled_branch
                                               | apply controlled_applyIf
                                               | apply controlled_onLeft
                                               | apply controlled_onRight
                                               | apply controlled_letIn)
lemma oracleSafe_precompose {a b c : DataType} (p : Expression a b) (q : Effect b c)
    (R : OraclePredicate a) (Q : OraclePredicate b) (hp : OracleSafe p R)
    (hq : OracleSafe q (bankScope Q))
    (h : ∀ n O S x,R n O S x → ∀ y,run O p x=some y → Q n O S y) :
    OracleSafe (precompose p q) (bankScope R) := by
  unfold precompose onLeft
  apply oracleSafe_compose _ _ _ (bankScope Q)
    (oracleSafe_both _ _ _ (safe_scope_fst p R hp) (safe_scope_controlled p _ R hp (by repeat first
                                                                                         | assumption
                                                                                         | exact controlled_atomic _ trivial
                                                                                         | exact controlled_wordRange
                                                                                         | exact controlled_boolNot
                                                                                         | exact controlled_boolAnd
                                                                                         | exact controlled_boolOr
                                                                                         | exact controlled_natEqual
                                                                                         | exact controlled_natEqZero
                                                                                         | exact controlled_natSub
                                                                                         | exact controlled_natDiv
                                                                                         | exact controlled_natMod
                                                                                         | exact controlled_natDivRem
                                                                                         | exact controlled_swap
                                                                                         | exact controlled_listLength
                                                                                         | exact controlled_wordLength
                                                                                         | exact controlled_fromList
                                                                                         | exact controlled_listReverse
                                                                                         | exact controlled_listAppend
                                                                                         | exact controlled_productCode
                                                                                         | exact controlled_wordGet
                                                                                         | exact controlled_wordNot
                                                                                         | exact controlled_wordCount
                                                                                         | exact controlled_deficiency
                                                                                         | exact controlled_listAll
                                                                                         | exact controlled_splitAt
                                                                                         | exact controlled_take
                                                                                         | exact controlled_drop
                                                                                         | exact controlled_headD
                                                                                         | exact controlled_getD
                                                                                         | exact controlled_normalizeRat
                                                                                         | exact controlled_ratAdd
                                                                                         | exact controlled_ratMul
                                                                                         | exact controlled_ratDiv
                                                                                         | exact controlled_ratLess
                                                                                         | exact controlled_ratMinOne
                                                                                         | exact controlled_ratSum
                                                                                         | exact controlled_ratProduct
                                                                                         | apply controlled_mapWith
                                                                                         | apply controlled_filterWith
                                                                                         | apply controlled_onLeft
                                                                                         | apply controlled_onRight
                                                                                         | apply controlled_letIn
                                                                                         | apply controlled_applyIf
                                                                                         | apply controlled_compose
                                                                                         | apply controlled_both
                                                                                         | apply controlled_branch
                                                                                         | apply controlled_compose
                                                                                         | apply controlled_both
                                                                                         | apply controlled_branch
                                                                                         | apply controlled_applyIf
                                                                                         | apply controlled_onLeft
                                                                                         | apply controlled_onRight
                                                                                         | apply controlled_letIn))) hq
  intro n O S x hx y hy
  have hh := run_both_parts O (fst >>> p) snd x y hy
  have hp' : run O p x.1=some y.1 := hh.1

  have hb : x.2=y.2 := Option.some.inj hh.2
  exact ⟨h n O S x.1 hx.1 y.1 hp',hb ▸ hx.2⟩
lemma oracleSafe_keep {a b : DataType} (p : Effect a b) (R : OraclePredicate (.prod a BankData))
    (hp : OracleSafe p R) : OracleSafe (keep p) R := by
  obtain ⟨f,hf⟩ := oracleSafe_input_bound p R hp
  unfold keep Expression.letIn
  apply oracleSafe_post
  · exact oracleSafe_both _ _ _ (oracleSafe_controlled _ (by repeat first
                                                               | assumption
                                                               | exact controlled_atomic _ trivial
                                                               | exact controlled_wordRange
                                                               | exact controlled_boolNot
                                                               | exact controlled_boolAnd
                                                               | exact controlled_boolOr
                                                               | exact controlled_natEqual
                                                               | exact controlled_natEqZero
                                                               | exact controlled_natSub
                                                               | exact controlled_natDiv
                                                               | exact controlled_natMod
                                                               | exact controlled_natDivRem
                                                               | exact controlled_swap
                                                               | exact controlled_listLength
                                                               | exact controlled_wordLength
                                                               | exact controlled_fromList
                                                               | exact controlled_listReverse
                                                               | exact controlled_listAppend
                                                               | exact controlled_productCode
                                                               | exact controlled_wordGet
                                                               | exact controlled_wordNot
                                                               | exact controlled_wordCount
                                                               | exact controlled_deficiency
                                                               | exact controlled_listAll
                                                               | exact controlled_splitAt
                                                               | exact controlled_take
                                                               | exact controlled_drop
                                                               | exact controlled_headD
                                                               | exact controlled_getD
                                                               | exact controlled_normalizeRat
                                                               | exact controlled_ratAdd
                                                               | exact controlled_ratMul
                                                               | exact controlled_ratDiv
                                                               | exact controlled_ratLess
                                                               | exact controlled_ratMinOne
                                                               | exact controlled_ratSum
                                                               | exact controlled_ratProduct
                                                               | apply controlled_mapWith
                                                               | apply controlled_filterWith
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn
                                                               | apply controlled_applyIf
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_compose
                                                               | apply controlled_both
                                                               | apply controlled_branch
                                                               | apply controlled_applyIf
                                                               | apply controlled_onLeft
                                                               | apply controlled_onRight
                                                               | apply controlled_letIn) R f hf) hp
  · repeat first
      | assumption
      | exact controlled_atomic _ trivial
      | exact controlled_wordRange
      | exact controlled_boolNot
      | exact controlled_boolAnd
      | exact controlled_boolOr
      | exact controlled_natEqual
      | exact controlled_natEqZero
      | exact controlled_natSub
      | exact controlled_natDiv
      | exact controlled_natMod
      | exact controlled_natDivRem
      | exact controlled_swap
      | exact controlled_listLength
      | exact controlled_wordLength
      | exact controlled_fromList
      | exact controlled_listReverse
      | exact controlled_listAppend
      | exact controlled_productCode
      | exact controlled_wordGet
      | exact controlled_wordNot
      | exact controlled_wordCount
      | exact controlled_deficiency
      | exact controlled_listAll
      | exact controlled_splitAt
      | exact controlled_take
      | exact controlled_drop
      | exact controlled_headD
      | exact controlled_getD
      | exact controlled_normalizeRat
      | exact controlled_ratAdd
      | exact controlled_ratMul
      | exact controlled_ratDiv
      | exact controlled_ratLess
      | exact controlled_ratMinOne
      | exact controlled_ratSum
      | exact controlled_ratProduct
      | apply controlled_mapWith
      | apply controlled_filterWith
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn
      | apply controlled_applyIf
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_compose
      | apply controlled_both
      | apply controlled_branch
      | apply controlled_applyIf
      | apply controlled_onLeft
      | apply controlled_onRight
      | apply controlled_letIn
lemma oracleSafe_bind {a b c : DataType} (p : Effect a b) (q : Effect b c)
    (R : OraclePredicate a) (Q : OraclePredicate b)
    (hp : OracleSafe p (bankScope R)) (hq : OracleSafe q (bankScope Q))
    (h : ∀ n O S x bank,R n O S x → width (a:=BankData) bank≤S → ∀ y rest,
      run O p (x,bank)=some ((true,y),rest) → Q n O S y ∧ width (a:=BankData) rest≤S) :
    OracleSafe (bind p q) (bankScope R) := by
  obtain ⟨f,hf⟩ := hp
  let T : OraclePredicate (.prod (Optional b) BankData) := fun n O S z =>
    ∃ x bank,bankScope R n O S (x,bank) ∧ run O p (x,bank)=some z
  have hw : ∀ n O S z,T n O S z → width z≤f.eval S := by
    intro n O S z hz
    obtain ⟨x,bank,hx,he⟩ := hz
    exact safe_output (hf O S (x,bank) hx) he
  unfold bind
  apply oracleSafe_compose p _ (bankScope R) T ⟨f,hf⟩
  · apply oracleSafe_applyIf _ _ _ T
    · exact oracleSafe_controlled _ (by repeat first
                                          | assumption
                                          | exact controlled_atomic _ trivial
                                          | exact controlled_wordRange
                                          | exact controlled_boolNot
                                          | exact controlled_boolAnd
                                          | exact controlled_boolOr
                                          | exact controlled_natEqual
                                          | exact controlled_natEqZero
                                          | exact controlled_natSub
                                          | exact controlled_natDiv
                                          | exact controlled_natMod
                                          | exact controlled_natDivRem
                                          | exact controlled_swap
                                          | exact controlled_listLength
                                          | exact controlled_wordLength
                                          | exact controlled_fromList
                                          | exact controlled_listReverse
                                          | exact controlled_listAppend
                                          | exact controlled_productCode
                                          | exact controlled_wordGet
                                          | exact controlled_wordNot
                                          | exact controlled_wordCount
                                          | exact controlled_deficiency
                                          | exact controlled_listAll
                                          | exact controlled_splitAt
                                          | exact controlled_take
                                          | exact controlled_drop
                                          | exact controlled_headD
                                          | exact controlled_getD
                                          | exact controlled_normalizeRat
                                          | exact controlled_ratAdd
                                          | exact controlled_ratMul
                                          | exact controlled_ratDiv
                                          | exact controlled_ratLess
                                          | exact controlled_ratMinOne
                                          | exact controlled_ratSum
                                          | exact controlled_ratProduct
                                          | apply controlled_mapWith
                                          | apply controlled_filterWith
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn
                                          | apply controlled_applyIf
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_applyIf
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn) T f hw
    · exact oracleSafe_controlled _ (by repeat first
                                          | assumption
                                          | exact controlled_atomic _ trivial
                                          | exact controlled_wordRange
                                          | exact controlled_boolNot
                                          | exact controlled_boolAnd
                                          | exact controlled_boolOr
                                          | exact controlled_natEqual
                                          | exact controlled_natEqZero
                                          | exact controlled_natSub
                                          | exact controlled_natDiv
                                          | exact controlled_natMod
                                          | exact controlled_natDivRem
                                          | exact controlled_swap
                                          | exact controlled_listLength
                                          | exact controlled_wordLength
                                          | exact controlled_fromList
                                          | exact controlled_listReverse
                                          | exact controlled_listAppend
                                          | exact controlled_productCode
                                          | exact controlled_wordGet
                                          | exact controlled_wordNot
                                          | exact controlled_wordCount
                                          | exact controlled_deficiency
                                          | exact controlled_listAll
                                          | exact controlled_splitAt
                                          | exact controlled_take
                                          | exact controlled_drop
                                          | exact controlled_headD
                                          | exact controlled_getD
                                          | exact controlled_normalizeRat
                                          | exact controlled_ratAdd
                                          | exact controlled_ratMul
                                          | exact controlled_ratDiv
                                          | exact controlled_ratLess
                                          | exact controlled_ratMinOne
                                          | exact controlled_ratSum
                                          | exact controlled_ratProduct
                                          | apply controlled_mapWith
                                          | apply controlled_filterWith
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn
                                          | apply controlled_applyIf
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_compose
                                          | apply controlled_both
                                          | apply controlled_branch
                                          | apply controlled_applyIf
                                          | apply controlled_onLeft
                                          | apply controlled_onRight
                                          | apply controlled_letIn) _ f (by intro n O S z hz; exact hw n O S z hz.1)
    · apply oracleSafe_pull _ q _ (bankScope Q) (by repeat first
                                                      | assumption
                                                      | exact controlled_atomic _ trivial
                                                      | exact controlled_wordRange
                                                      | exact controlled_boolNot
                                                      | exact controlled_boolAnd
                                                      | exact controlled_boolOr
                                                      | exact controlled_natEqual
                                                      | exact controlled_natEqZero
                                                      | exact controlled_natSub
                                                      | exact controlled_natDiv
                                                      | exact controlled_natMod
                                                      | exact controlled_natDivRem
                                                      | exact controlled_swap
                                                      | exact controlled_listLength
                                                      | exact controlled_wordLength
                                                      | exact controlled_fromList
                                                      | exact controlled_listReverse
                                                      | exact controlled_listAppend
                                                      | exact controlled_productCode
                                                      | exact controlled_wordGet
                                                      | exact controlled_wordNot
                                                      | exact controlled_wordCount
                                                      | exact controlled_deficiency
                                                      | exact controlled_listAll
                                                      | exact controlled_splitAt
                                                      | exact controlled_take
                                                      | exact controlled_drop
                                                      | exact controlled_headD
                                                      | exact controlled_getD
                                                      | exact controlled_normalizeRat
                                                      | exact controlled_ratAdd
                                                      | exact controlled_ratMul
                                                      | exact controlled_ratDiv
                                                      | exact controlled_ratLess
                                                      | exact controlled_ratMinOne
                                                      | exact controlled_ratSum
                                                      | exact controlled_ratProduct
                                                      | apply controlled_mapWith
                                                      | apply controlled_filterWith
                                                      | apply controlled_onLeft
                                                      | apply controlled_onRight
                                                      | apply controlled_letIn
                                                      | apply controlled_applyIf
                                                      | apply controlled_compose
                                                      | apply controlled_both
                                                      | apply controlled_branch
                                                      | apply controlled_compose
                                                      | apply controlled_both
                                                      | apply controlled_branch
                                                      | apply controlled_applyIf
                                                      | apply controlled_onLeft
                                                      | apply controlled_onRight
                                                      | apply controlled_letIn) f
        (by intro n O S z hz; exact hw n O S z hz.1) hq
      intro n O S z hz y hy
      obtain ⟨⟨flag,v⟩,rest⟩ := z
      have hv : flag=true := Option.some.inj hz.2
      subst flag
      have hy' : (v,rest)=y := Option.some.inj hy
      subst y
      obtain ⟨x,bank,hx,he⟩ := hz.1
      exact h n O S x bank hx.1 hx.2 v rest he
  · intro n O S x hx z hz
    exact ⟨x.1,x.2,hx,hz⟩
lemma RealizesLaw.output_some {n : ℕ} {O : IndependenceOracle n} {A : Type*} {a b : DataType}
    {p : Effect a b} {e : A → Value b} {x : Value a} {t : DrawTree A}
    (h : RealizesLaw O p e x t) (bank : Bank) (y : Value b) (rest : Bank)
    (hy : run O p (x,bank)=some ((true,y),rest)) : ∃ v,y=e v ∧ width (a:=BankData) rest≤width (a:=BankData) bank := by
  obtain ⟨v,r,he,hw⟩ := h.outputs bank
  rw [hy] at he
  have he' := Option.some.inj he
  cases v with
  | none => cases (congrArg (fun z => z.1.1) he')
  | some v =>
    have hry : rest=r := congrArg Prod.snd he'
    have hyy : y=e v := congrArg (fun z => z.1.2) he'
    exact ⟨v,hyy,hry ▸ hw⟩
end Effect
end MachineCode

namespace DrawTree
lemma All.mono {A : Type*} {t : DrawTree A} {P Q : A → Prop}
    (h : All P t) (hq : ∀ x,P x → Q x) : All Q t := by
  induction t with
  | leaf x => exact hq x h
  | draw v k ih => exact fun i => ih i (h i)
lemma all_bind_of_all {A B : Type*} (t : DrawTree A) (f : A → DrawTree B)
    (P : A → Prop) (Q : B → Prop) (ht : All P t)
    (hf : ∀ x,P x → All Q (f x)) : All Q (t.bind f) := by
  induction t with
  | leaf x => exact hf x ht
  | draw v k ih => exact fun i => ih i (ht i)
lemma all_map_of_all {A B : Type*} (t : DrawTree A) (f : A → B)
    (P : A → Prop) (Q : B → Prop) (ht : All P t)
    (hf : ∀ x,P x → Q (f x)) : All Q (t.map f) :=
  all_bind_of_all t _ P Q ht hf
end DrawTree


