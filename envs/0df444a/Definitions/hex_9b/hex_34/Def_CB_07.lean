-- Prove2me | Definitions.hex_9b.hex_34.Def_CB_07
-- name    : CB_07
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:19:11.207823+00:00
-- url     : https://prove2.me/theorems/9b34b203-4728-58ee-b84e-4b2660382c50
-- title:
--   Coordinating Boundaries library, part 07
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LAX.Interp`, `Solutions.LAX.Size`, `Solutions.LAX.Arith`, `Solutions.LAX.Poly`, `Solutions.LAX.Main`, `Solutions.Iface.Lax`, `Solutions.BM.Defs`, `Solutions.BM.Correct`, `Solutions.BM.Poly`, `Solutions.MRG.Levels`, `Solutions.LM2.Prod`, `Solutions.TOP.Tz`, `Solutions.LM3.Lists`, `Solutions.COR.Alg` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Definitions.hex_c2.hex_c0.Def_EdgeSublinearMWIS_Main_NativeWordRAM
import Definitions.hex_e2.hex_c7.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_e6.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Nat_Bits
import Definitions.hex_a1.hex_1a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Bool
import Definitions.hex_07.hex_e0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Unary
import Definitions.hex_24.hex_7e.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_Binary
import Definitions.hex_a0.hex_0c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat_BinaryDiv
import Definitions.hex_92.hex_7b.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Nat
import Definitions.hex_5b.hex_db.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_List
import Definitions.hex_f4.hex_b9.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Option
import Definitions.hex_5b.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Iteration
import Definitions.hex_00.hex_a0.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Plain
import Mathlib
import Definitions.hex_18.hex_75.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_List_Size
import Definitions.hex_fe.hex_bd.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Length
import Definitions.hex_c3.hex_10.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime
import Definitions.hex_53.hex_1d.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Internal_PolyTimeLoops
import Definitions.hex_26.hex_1c.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Membership
import Definitions.hex_13.hex_55.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Length
import Definitions.hex_9d.hex_ff.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Complexity_PolyTime_Basic
import Definitions.hex_e0.hex_79.Def_CoordBoundaries_Throughput_Partition
import Definitions.hex_45.hex_72.Def_CoordBoundaries_Throughput_Problem

section
namespace CoordBoundaries.Throughput.LaxBridge
open Lax808846.Ram
abbrev PS := ℕ × List (ℕ × ℕ) × List ℕ × List ℕ × Bool
abbrev PP := ℕ × ℕ × List ℕ
def lk (m : List (ℕ × ℕ)) (a : ℕ) : ℕ := ((m.filter (fun e => e.1 == a)).map Prod.snd).headD 0
def pc (s : PS) : ℕ := s.1
def mem (s : PS) : List (ℕ × ℕ) := s.2.1
def inp (s : PS) : List ℕ := s.2.2.1
def out (s : PS) : List ℕ := s.2.2.2.1
def hlt (s : PS) : Bool := s.2.2.2.2
def rd (q : PP) (s : PS) (a : ℕ) : ℕ := lk (mem s) (a % q.2.1)
def wr (q : PP) (s : PS) (a v : ℕ) : PS :=
  (pc s + 1, (a % q.2.1, v % q.2.1) :: mem s, inp s, out s, hlt s)
def setH (s : PS) : PS := (pc s, mem s, inp s, out s, true)
def eff (q : PP) (s : PS) : Instr → PS
  | .set a n => wr q s a n
  | .load a b => wr q s a (lk (mem s) (rd q s b % q.2.1))
  | .store a b => wr q s (rd q s a) (rd q s b)
  | .add a b c => wr q s a (rd q s b + rd q s c)
  | .sub a b c => wr q s a (rd q s b - rd q s c)
  | .mul a b c => wr q s a (rd q s b * rd q s c)
  | .div a b c => wr q s a (rd q s b / rd q s c)
  | .and a b c => wr q s a (rd q s b &&& rd q s c)
  | .shiftl a b c => wr q s a (rd q s b * 2 ^ (min q.1 (rd q s c)))
  | .not a b => wr q s a (q.2.1 - 1 - rd q s b)
  | .jump l => (l, mem s, inp s, out s, hlt s)
  | .jzero a l => (if rd q s a = 0 then l else pc s + 1, mem s, inp s, out s, hlt s)
  | .jeof l => (if (inp s).isEmpty then l else pc s + 1, mem s, inp s, out s, hlt s)
  | .inputLength a => wr q s a q.2.2.length
  | .inputLoad a b => wr q s a (q.2.2.getD (rd q s b % q.2.1) 0)
  | .halt => setH s
  | .read a => if (inp s).isEmpty then setH s else
      ((wr q s a ((inp s).headD 0)).1, (wr q s a ((inp s).headD 0)).2.1, (inp s).tail, out s, hlt s)
  | .write a => (pc s + 1, mem s, inp s, out s ++ [rd q s a % q.2.1], hlt s)
def disp (q : PP) : List Instr → ℕ → PS → PS
  | [], _, s => setH s
  | i :: is, off, s => if pc s = off then eff q s i else disp q is (off + 1) s
def pstep (p : Program) (q : PP) (s : PS) : PS := if hlt s then s else disp q p 0 s
def absS (q : PP) (s : PS) : State := ⟨pc s, fun b => lk (mem s) b, q.2.2, inp s, out s⟩
theorem lk_cons (a v : ℕ) (m : List (ℕ × ℕ)) (b : ℕ) :
    lk ((a, v) :: m) b = if b = a then v else lk m b := by
  unfold lk
  by_cases h : b = a
  · subst h; simp
  · have : ((a, v).1 == b) = false := by simp; exact Ne.symm h
    simp [List.filter_cons, this, h]
theorem lk_nil (b : ℕ) : lk [] b = 0 := rfl
theorem setCell_eq (w : ℕ) (m : List (ℕ × ℕ)) (a v : ℕ) :
    setCell w (fun b => lk m b) a v = fun b => lk ((a % 2 ^ w, v % 2 ^ w) :: m) b := by
  funext b; simp only [setCell, lk_cons]
theorem disp_eq (q : PP) : ∀ (p : Program) (off : ℕ) (s : PS), off ≤ pc s →
    disp q p off s = match p[pc s - off]? with | none => setH s | some i => eff q s i
  | [], off, s, _ => by simp [disp]
  | i :: is, off, s, h => by
    simp only [disp]
    by_cases hp : pc s = off
    · subst hp; simp
    · rw [if_neg hp, disp_eq q is (off + 1) s (by omega)]
      have : pc s - off = (pc s - (off + 1)) + 1 := by omega
      rw [this]; simp
theorem shift_mod (x k w : ℕ) : x * 2 ^ (min w k) % 2 ^ w = x * 2 ^ k % 2 ^ w := by
  rw [min_comm]
  rcases le_total k w with h | h
  · rw [min_eq_left h]
  · rw [min_eq_right h]
    have h1 : 2 ^ w ∣ x * 2 ^ w := Dvd.intro_left _ rfl
    have h2 : 2 ^ w ∣ x * 2 ^ k := Dvd.dvd.mul_left (pow_dvd_pow 2 h) x
    rw [Nat.mod_eq_zero_of_dvd h1, Nat.mod_eq_zero_of_dvd h2]
section Sim
variable (w : ℕ) (x : List ℕ)
def qOf : PP := (w, 2 ^ w, x)
theorem eff_sim (i : Instr) (s : PS) (hs : hlt s = false) :
    match Instr.effect w i (absS (qOf w x) s) with
    | none => eff (qOf w x) s i = setH s
    | some σ' => hlt (eff (qOf w x) s i) = false ∧ absS (qOf w x) (eff (qOf w x) s i) = σ' := by
  obtain ⟨pc0, m0, inp0, out0, h0⟩ := s
  simp only [hlt] at hs; subst hs
  cases i
  case read a =>
    cases inp0 <;> simp [Instr.effect, eff, absS, wr, rd, qOf, setCell_eq, pc, mem, inp, out, hlt, setH]
  case jzero a l =>
    simp only [Instr.effect, eff, absS, qOf, rd, pc, mem, inp, out, hlt]
    refine ⟨trivial, ?_⟩; congr 1
  all_goals simp [Instr.effect, eff, absS, wr, rd, qOf, setCell_eq, pc, mem, inp, out, hlt, setH, shift_mod]
theorem pstep_sim (p : Program) (s : PS) (hs : hlt s = false) :
    match step w p (absS (qOf w x) s) with
    | none => pstep p (qOf w x) s = setH s
    | some σ' => hlt (pstep p (qOf w x) s) = false ∧ absS (qOf w x) (pstep p (qOf w x) s) = σ' := by
  have hd := disp_eq (qOf w x) p 0 s (Nat.zero_le _)
  simp only [Nat.sub_zero] at hd
  unfold pstep step
  rw [if_neg (by simp [hs]), hd]
  have hpc : (absS (qOf w x) s).pc = pc s := rfl
  rw [hpc]
  cases p[pc s]? with
  | none => simp
  | some i => simpa using eff_sim w x i s hs
theorem setH_hlt (s : PS) : hlt (setH s) = true := rfl
theorem setH_out (s : PS) : out (setH s) = out s := rfl
theorem iter_halted (p : Program) (s : PS) (hs : hlt s = true) (n : ℕ) :
    (pstep p (qOf w x))^[n] s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply, show pstep p (qOf w x) s = s by simp [pstep, hs], ih]
theorem run_sim (p : Program) : ∀ (k : ℕ) (s : PS) (σ' : State), hlt s = false →
    run w p k (absS (qOf w x) s) = some σ' →
    hlt ((pstep p (qOf w x))^[k] s) = false ∧ absS (qOf w x) ((pstep p (qOf w x))^[k] s) = σ'
  | 0, s, σ', hs, h => by simp only [run, Option.some.injEq] at h; exact ⟨hs, h⟩
  | k + 1, s, σ', hs, h => by
    have hps := pstep_sim w x p s hs
    simp only [run] at h
    revert hps h
    cases step w p (absS (qOf w x) s) with
    | none => intro h _; simp at h
    | some σ1 =>
      intro h hps
      simp only [Option.bind_some] at h
      rw [Function.iterate_succ_apply]
      rw [← hps.2] at h
      exact run_sim p k _ σ' hps.1 h
def s0 (x : List ℕ) : PS := (0, [], x, [], false)
theorem abs_s0 : absS (qOf w x) (s0 x) = initState x := by
  simp only [absS, s0, qOf, initState, pc, mem, inp, out]
  congr
theorem interp_out (p : Program) (y : List ℕ) (t : ℕ) (hR : RunsTo w p x y t) (N : ℕ) (hN : t + 1 ≤ N) :
    out ((pstep p (qOf w x))^[N] (s0 x)) = y := by
  obtain ⟨k, s, hrun, hstep, hout, ht⟩ := hR
  rw [← abs_s0] at hrun
  obtain ⟨h1, h2⟩ := run_sim w x p k (s0 x) s rfl hrun
  have hps := pstep_sim w x p _ h1
  rw [h2, hstep] at hps
  have hk : N = (N - (k + 1)) + 1 + k := by omega
  rw [hk, Function.iterate_add_apply, Function.iterate_succ_apply, hps,
    iter_halted w x p _ (setH_hlt _), setH_out, ← hout, ← h2]
  rfl
end Sim
end CoordBoundaries.Throughput.LaxBridge
end
section
namespace CoordBoundaries.Throughput.LaxBridge
open Turing Turing.MultiTapeTM Lax808846.Ram
abbrev encS : PS ↪ List Bool :=
  encPair encNat (encPair (encList (encPair encNat encNat))
    (encPair (encList encNat) (encPair (encList encNat) encBool)))
abbrev encQ : PP ↪ List Bool := encPair encUnary (encPair encNat (encList encNat))
theorem len_encNat (n : ℕ) : (encNat n).length = n.size := by
  rw [encNat_apply, Nat.size_eq_bits_len]
theorem len_encList {α : Type} (e : α ↪ List Bool) (l : List α) :
    (encList e l).length = (l.map (fun a => 2 * (e a).length + 1)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.length_append, length_frame, ih]
theorem len_encS (s : PS) : (encS s).length =
    2 * (pc s).size + 1 + (2 * (encList (encPair encNat encNat) (mem s)).length + 1 +
      (2 * (encList encNat (inp s)).length + 1 + (2 * (encList encNat (out s)).length + 1 + 1))) := by
  simp only [length_encPair, len_encNat, encBool_apply, List.length_singleton, pc, mem, inp, out]
def lab : Instr → ℕ
  | .jump l => l
  | .jzero _ l => l
  | .jeof l => l
  | _ => 0
def labB (p : Program) : ℕ := (p.map lab).sum
theorem size_succ_le (n : ℕ) : (n + 1).size ≤ n.size + 1 := by
  rw [Nat.size_le]
  have := Nat.lt_size_self n
  rw [pow_succ]; omega
theorem size_mod_le (v w : ℕ) : (v % 2 ^ w).size ≤ w :=
  Nat.size_le.mpr (Nat.mod_lt _ (by positivity))
theorem size_le_self' (n : ℕ) : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
theorem wr_growth (w : ℕ) (x : List ℕ) (s : PS) (a v : ℕ) :
    (encS (wr (qOf w x) s a v)).length ≤ (encS s).length + 12 * w + 8 := by
  rw [len_encS, len_encS]
  simp only [wr, qOf, pc, mem, inp, out, encList_cons, List.length_append, length_frame,
    length_encPair, len_encNat]
  have h1 := size_succ_le s.1
  have h2 := size_mod_le a w
  have h3 := size_mod_le v w
  omega
theorem len_tail_le (l : List ℕ) : (encList encNat l.tail).length ≤ (encList encNat l).length := by
  cases l <;> simp
theorem eff_growth (w : ℕ) (x : List ℕ) (s : PS) (i : Instr) :
    (encS (eff (qOf w x) s i)).length ≤ (encS s).length + 12 * w + 2 * lab i + 8 := by
  cases i
  case jump l =>
    simp only [eff, lab]; rw [len_encS, len_encS]
    simp only [pc, mem, inp, out]; have := size_le_self' l; omega
  case jzero a l =>
    simp only [eff, lab]; rw [len_encS, len_encS]
    simp only [pc, mem, inp, out]
    have := size_le_self' l; have := size_succ_le s.1
    split_ifs <;> omega
  case jeof l =>
    simp only [eff, lab]
    have := size_le_self' l; have := size_succ_le s.1
    by_cases hb : (inp s).isEmpty = true
    · rw [if_pos hb, len_encS, len_encS]; simp only [pc, mem, inp, out]; omega
    · rw [if_neg hb, len_encS, len_encS]; simp only [pc, mem, inp, out]; omega
  case halt =>
    simp only [eff, setH]; rw [len_encS, len_encS]; simp only [pc, mem, inp, out]; omega
  case read a =>
    simp only [eff]
    split_ifs
    · simp only [setH]; rw [len_encS, len_encS]; simp only [pc, mem, inp, out]; omega
    · have h := wr_growth w x s a ((inp s).headD 0)
      rw [len_encS] at h ⊢
      simp only [pc, mem, inp, out] at h ⊢
      have := len_tail_le s.2.2.1
      simp only [wr, pc, mem, inp, out] at h ⊢
      omega
  case write a =>
    simp only [eff]; rw [len_encS, len_encS]
    simp only [pc, mem, inp, out, qOf, List.map_append, List.sum_append, len_encList] at *
    have := size_succ_le s.1
    have := size_mod_le (rd (w, 2 ^ w, x) s a) w
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, len_encNat]
    omega
  all_goals (simp only [eff, lab]; have := wr_growth w x s; grind)
theorem disp_growth (w : ℕ) (x : List ℕ) : ∀ (p : Program) (off : ℕ) (s : PS),
    (encS (disp (qOf w x) p off s)).length ≤ (encS s).length + 12 * w + 2 * labB p + 8
  | [], off, s => by
    simp only [disp, setH]; rw [len_encS, len_encS]; simp only [pc, mem, inp, out]; omega
  | i :: is, off, s => by
    simp only [disp, labB, List.map_cons, List.sum_cons]
    split_ifs
    · have := eff_growth w x s i; omega
    · have := disp_growth w x is (off + 1) s; simp only [labB] at *; omega
theorem pstep_growth (w : ℕ) (x : List ℕ) (p : Program) (s : PS) :
    (encS (pstep p (qOf w x) s)).length ≤ (encS s).length + (12 * w + 2 * labB p + 8) := by
  unfold pstep; split_ifs
  · omega
  · have := disp_growth w x p 0 s; omega
theorem iter_growth (w : ℕ) (x : List ℕ) (p : Program) (s : PS) (i : ℕ) :
    (encS ((pstep p (qOf w x))^[i] s)).length ≤ (encS s).length + i * (12 * w + 2 * labB p + 8) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have := pstep_growth w x p ((pstep p (qOf w x))^[i] s)
    rw [Nat.succ_mul]; omega
end CoordBoundaries.Throughput.LaxBridge
end
section
namespace CoordBoundaries.Throughput.LaxBridge
open Turing Turing.MultiTapeTM
theorem peval_mono (p : Polynomial ℕ) {a b : ℕ} (h : a ≤ b) : p.eval a ≤ p.eval b := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [Polynomial.eval_add]; omega
  | monomial n c =>
    simp only [Polynomial.eval_monomial]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h n)
theorem bitSize_le (x : List ℕ) :
    Lax759944.BinaryWordEncoding.bitSize x ≤ (encList encNat x).length := by
  induction x with
  | nil => simp [Lax759944.BinaryWordEncoding.bitSize, Lax759944.BinaryWordEncoding.encode]
  | cons a x ih =>
    simp only [Lax759944.BinaryWordEncoding.bitSize, Lax759944.BinaryWordEncoding.encode,
      List.flatMap_cons, List.length_append, Lax759944.BinaryWordEncoding.encodeNat,
      List.length_cons, List.length_map, encList_cons, length_frame, encNat_apply] at ih ⊢
    omega
end CoordBoundaries.Throughput.LaxBridge
end
section
namespace CoordBoundaries.Throughput.LaxBridge
open Turing Turing.MultiTapeTM Lax808846.Ram
local notation "CT" => ComputableTidilyInPolyTime
abbrev encM : List (ℕ × ℕ) ↪ List Bool := encList (encPair encNat encNat)
theorem lk_pt : CT (fun z : List (ℕ × ℕ) × ℕ => lk z.1 z.2) (encPair encM encNat) encNat := by
  unfold lk
  fun_prop
@[fun_prop] theorem lk_pt' {γ : Type} {encIn : γ ↪ List Bool} {m : γ → List (ℕ × ℕ)} {a : γ → ℕ}
    (hm : CT m encIn encM) (ha : CT a encIn encNat) : CT (fun z => lk (m z) (a z)) encIn encNat :=
  lk_pt.comp (hm.prod ha)
abbrev encZ : PP × PS ↪ List Bool := encPair encQ encS
theorem and_pt : CT (fun p : ℕ × ℕ => p.1 &&& p.2) (encPair encNat encNat) encNat :=
  ComputableInPolyTime.binary_and.tidy
@[fun_prop] theorem and_pt' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : CT a encIn encNat) (hb : CT b encIn encNat) : CT (fun z => a z &&& b z) encIn encNat :=
  and_pt.comp (ha.prod hb)
@[fun_prop] theorem min_pt' {γ : Type} {encIn : γ ↪ List Bool} {a b : γ → ℕ}
    (ha : CT a encIn encUnary) (hb : CT b encIn encNat) : CT (fun z => min (a z) (b z)) encIn encUnary :=
  ComputableInPolyTime.binary_min_unary.tidy.comp (ha.prod hb)
@[fun_prop] theorem two_pow_pt' {γ : Type} {encIn : γ ↪ List Bool} {a : γ → ℕ}
    (ha : CT a encIn encUnary) : CT (fun z => 2 ^ (a z)) encIn encNat :=
  ComputableTidilyInPolyTime.binary_two_pow.comp ha
@[fun_prop] theorem getD_pt' {γ : Type} {encIn : γ ↪ List Bool} {l : γ → List ℕ} {i : γ → ℕ}
    (hl : CT l encIn (encList encNat)) (hi : CT i encIn encNat) :
    CT (fun z => (l z).getD (i z) 0) encIn encNat :=
  ComputableTidilyInPolyTime.listGetD_binary 0 hl hi
theorem eff_pt (i : Instr) : CT (fun z : PP × PS => eff z.1 z.2 i) encZ encS := by
  cases i <;> simp only [eff, wr, rd, setH, pc, mem, inp, out, hlt] <;> fun_prop
theorem disp_pt : ∀ (p : Program) (off : ℕ), CT (fun z : PP × PS => disp z.1 p off z.2) encZ encS
  | [], off => by simp only [disp, setH, pc, mem, inp, out]; fun_prop
  | i :: is, off => by
    simp only [disp]
    have h1 := eff_pt i
    have h2 := disp_pt is (off + 1)
    simp only [pc]
    fun_prop
theorem pstep_pt (p : Program) : CT (fun z : PP × PS => pstep p z.1 z.2) encZ encS := by
  simp only [pstep, hlt]
  have := disp_pt p 0
  fun_prop
end CoordBoundaries.Throughput.LaxBridge
end
section
namespace CoordBoundaries.Throughput.LaxBridge
open Turing Turing.MultiTapeTM Lax808846.Ram
local notation "CT" => ComputableTidilyInPolyTime
section
variable (p : Program) (wb tb : Polynomial ℕ)
def wL (x : List ℕ) : ℕ := wb.eval (encList encNat x).length
def parL (x : List ℕ) : PP := qOf (wL wb x) (x.length :: x)
def cntL (x : List ℕ) : ℕ := tb.eval (encList encNat x).length + 1
def runL (x : List ℕ) : PS := (pstep p (parL wb x))^[cntL tb x] (s0 (x.length :: x))
theorem wL_pt : CT (wL wb) (encList encNat) encUnary := by
  unfold wL
  exact (ComputableTidilyInPolyTime.unary_eval wb).comp
    (ComputableTidilyInPolyTime.encoding_length (encList encNat))
theorem parL_pt : CT (parL wb) (encList encNat) encQ := by
  unfold parL qOf
  have h := wL_pt wb
  have hl : CT (fun x : List ℕ => x.length) (encList encNat) encNat :=
    ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.length_list encNat)
  fun_prop
theorem cntL_pt : CT (cntL tb) (encList encNat) encUnary := by
  unfold cntL
  have := (ComputableTidilyInPolyTime.unary_eval tb).comp
    (ComputableTidilyInPolyTime.encoding_length (encList encNat))
  fun_prop
theorem runL_pt : CT (runL p wb tb) (encList encNat) encS := by
  unfold runL
  have hinit : CT (fun x : List ℕ => s0 (x.length :: x)) (encList encNat) encS := by
    unfold s0
    have hl : CT (fun x : List ℕ => x.length) (encList encNat) encNat :=
      ComputableTidilyInPolyTime.unary_to_binary.comp (ComputableTidilyInPolyTime.length_list encNat)
    fun_prop
  have hg : CT (fun x : List ℕ => 12 * wL wb x + 2 * labB p + 8) (encList encNat) encUnary := by
    have := wL_pt wb
    fun_prop
  exact ComputableTidilyInPolyTime.iterateWith_of_bounded_growth (parL_pt wb) (cntL_pt tb) hinit
    (pstep_pt p) hg.polyBounded (fun x s => pstep_growth (wL wb x) (x.length :: x) p s)
theorem outL_pt : CT (fun x => out (runL p wb tb x)) (encList encNat) (encList encNat) := by
  have := runL_pt p wb tb
  simp only [out]
  fun_prop
end
theorem ramPolytime_computable (f : List ℕ → List ℕ) (hf : Lax759944.RamPolytime.RamPolytime f) :
    ComputableInPolyTime f (encList encNat) (encList encNat) := by
  obtain ⟨p, wb, tb, hp⟩ := hf
  have heq : (fun x => out (runL p wb tb x)) = f := by
    funext x
    obtain ⟨_, hrun⟩ := hp x
    have hb := bitSize_le x
    obtain ⟨t, ht, hR⟩ := hrun (wL wb x) (peval_mono wb hb)
    exact interp_out (wL wb x) (x.length :: x) p (f x) t hR _
      (by have := peval_mono tb hb; unfold cntL; omega)
  rw [← heq]
  exact (outL_pt p wb tb).computableInPolyTime
end CoordBoundaries.Throughput.LaxBridge
end
section

end
section
namespace CoordBoundaries.Throughput.BM
def matchedL (M : List (ℕ × ℕ)) (l : ℕ) : Bool := M.any (fun f => f.1 == l)
def labeledR (lab : List (ℕ × ℕ)) (v : ℕ) : Bool := lab.any (fun p => p.1 == v)
def inZL (M lab : List (ℕ × ℕ)) (l : ℕ) : Bool :=
  !(matchedL M l) || M.any (fun f => f.1 == l && labeledR lab f.2)
def expTest (M lab : List (ℕ × ℕ)) (e : ℕ × ℕ) : Bool := inZL M lab e.1 && !(labeledR lab e.2)
def expand1 (E M lab : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if (E.find? (expTest M lab)).isSome then
    lab ++ [(((E.find? (expTest M lab)).getD (0, 0)).2, ((E.find? (expTest M lab)).getD (0, 0)).1)]
  else lab
def labels (E M : List (ℕ × ℕ)) : List (ℕ × ℕ) := (expand1 E M)^[E.length] []
def predOf (lab : List (ℕ × ℕ)) (w : ℕ) : ℕ :=
  ((lab.find? (fun p => p.1 == w)).getD (0, 0)).2
def augStep (lab : List (ℕ × ℕ)) (st : ℕ × List (ℕ × ℕ) × Bool) : ℕ × List (ℕ × ℕ) × Bool :=
  if st.2.2 then st else
  if (st.2.1.find? (fun f => f.1 == predOf lab st.1)).isSome then
    (((st.2.1.find? (fun f => f.1 == predOf lab st.1)).getD (0, 0)).2,
      st.2.1.filter (fun g => !(g.1 == predOf lab st.1)) ++ [(predOf lab st.1, st.1)], false)
  else (st.1, st.2.1 ++ [(predOf lab st.1, st.1)], true)
def freeTest (M : List (ℕ × ℕ)) (p : ℕ × ℕ) : Bool := !(M.any (fun f => f.2 == p.1))
def augRun (M lab : List (ℕ × ℕ)) : ℕ × List (ℕ × ℕ) × Bool :=
  (augStep lab)^[lab.length + 1] (((lab.find? (freeTest M)).getD (0, 0)).1, M, false)
def phase (E M : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  if (labels E M |>.find? (freeTest M)).isSome && (augRun M (labels E M)).2.2 then
    (augRun M (labels E M)).2.1
  else M
def maxMatch (E : List (ℕ × ℕ)) : List (ℕ × ℕ) := (phase E)^[E.length] []
end CoordBoundaries.Throughput.BM
end
section
namespace CoordBoundaries.Throughput.BM
def IsMat (E M : List (ℕ × ℕ)) : Prop :=
  (∀ e ∈ M, e ∈ E) ∧ (M.map Prod.fst).Nodup ∧ (M.map Prod.snd).Nodup
theorem left_unique {M : List (ℕ × ℕ)} (h : (M.map Prod.fst).Nodup) {a b : ℕ × ℕ}
    (ha : a ∈ M) (hb : b ∈ M) (e : a.1 = b.1) : a = b :=
  List.inj_on_of_nodup_map h ha hb e
theorem right_unique {M : List (ℕ × ℕ)} (h : (M.map Prod.snd).Nodup) {a b : ℕ × ℕ}
    (ha : a ∈ M) (hb : b ∈ M) (e : a.2 = b.2) : a = b :=
  List.inj_on_of_nodup_map h ha hb e
theorem matchedL_iff (M : List (ℕ × ℕ)) (l : ℕ) : matchedL M l = true ↔ ∃ v, (l, v) ∈ M := by
  simp only [matchedL, List.any_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨f, hf, rfl⟩; exact ⟨f.2, hf⟩
  · rintro ⟨v, hv⟩; exact ⟨_, hv, rfl⟩
theorem labeledR_iff (lab : List (ℕ × ℕ)) (v : ℕ) : labeledR lab v = true ↔ v ∈ lab.map Prod.fst := by
  simp only [labeledR, List.any_eq_true, beq_iff_eq, List.mem_map]
theorem inZL_iff (M lab : List (ℕ × ℕ)) (l : ℕ) :
    inZL M lab l = true ↔ (∀ v, (l, v) ∉ M) ∨ ∃ v, (l, v) ∈ M ∧ v ∈ lab.map Prod.fst := by
  simp only [inZL, Bool.or_eq_true, Bool.not_eq_true', List.any_eq_true, Bool.and_eq_true,
    beq_iff_eq, labeledR_iff]
  constructor
  · rintro (h | ⟨f, hf, rfl, h2⟩)
    · left; intro v hv
      have : matchedL M l = true := (matchedL_iff M l).2 ⟨v, hv⟩
      simp [this] at h
    · right; exact ⟨f.2, hf, h2⟩
  · rintro (h | ⟨v, hv, h2⟩)
    · left
      cases hm : matchedL M l
      · rfl
      · obtain ⟨v, hv⟩ := (matchedL_iff M l).1 hm; exact absurd hv (h v)
    · right; exact ⟨(l, v), hv, rfl, h2⟩
structure LabInv (E M lab : List (ℕ × ℕ)) : Prop where
  nd : (lab.map Prod.fst).Nodup
  edge : ∀ p ∈ lab, (p.2, p.1) ∈ E
  reach : ∀ i (hi : i < lab.length), (∀ v, ((lab[i]).2, v) ∉ M) ∨
    ∃ j, ∃ hj : j < i, ((lab[i]).2, (lab[j]'(by omega)).1) ∈ M
theorem labInv_nil (E M : List (ℕ × ℕ)) : LabInv E M [] :=
  ⟨List.nodup_nil, by simp, by simp⟩
theorem expand1_cases (E M lab : List (ℕ × ℕ)) :
    (expand1 E M lab = lab ∧ ∀ e ∈ E, expTest M lab e = false) ∨
    ∃ e ∈ E, expTest M lab e = true ∧ expand1 E M lab = lab ++ [(e.2, e.1)] := by
  unfold expand1
  cases h : E.find? (expTest M lab) with
  | none =>
    left; refine ⟨by simp, fun e he => ?_⟩
    have := List.find?_eq_none.1 h e he
    simpa using this
  | some e =>
    right
    exact ⟨e, List.mem_of_find?_eq_some h, List.find?_some h, by simp⟩
theorem labInv_expand1 {E M lab : List (ℕ × ℕ)} (h : LabInv E M lab) :
    LabInv E M (expand1 E M lab) := by
  rcases expand1_cases E M lab with ⟨he, -⟩ | ⟨e, heE, ht, he⟩
  · rw [he]; exact h
  rw [he]
  simp only [expTest, Bool.and_eq_true, Bool.not_eq_true', inZL_iff] at ht
  obtain ⟨hz, hlab⟩ := ht
  have hlab' : e.2 ∉ lab.map Prod.fst := by
    intro hm; rw [← labeledR_iff] at hm; simp [hm] at hlab
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.nodup_append]
    refine ⟨h.nd, by simp, ?_⟩
    simp only [List.map_cons, List.map_nil, List.mem_singleton]
    rintro a ha b rfl rfl; exact hlab' ha
  · intro p hp
    rcases List.mem_append.1 hp with hp | hp
    · exact h.edge p hp
    · simp only [List.mem_singleton] at hp; subst hp; simpa using heE
  · intro i hi
    rw [List.length_append, List.length_singleton] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · rw [List.getElem_append_left hi]
      rcases h.reach i hi with h1 | ⟨j, hj, h2⟩
      · exact Or.inl h1
      · right; refine ⟨j, hj, ?_⟩
        rw [List.getElem_append_left (by omega)]; exact h2
    · subst hi
      rw [List.getElem_append_right (le_refl _)]
      simp only [Nat.sub_self, List.getElem_cons_zero]
      rcases hz with h1 | ⟨v, hv, hvl⟩
      · exact Or.inl h1
      · right
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hvl
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 hp
        refine ⟨j, hj, ?_⟩
        rw [List.getElem_append_left hj]; exact hv
theorem LabInv.length_le {E M lab : List (ℕ × ℕ)} (h : LabInv E M lab) : lab.length ≤ E.length := by
  have hsub : lab.map Prod.fst ⊆ E.map Prod.snd := by
    intro v hv
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hv
    exact List.mem_map.2 ⟨_, h.edge p hp, rfl⟩
  have := List.Nodup.length_le_of_subset h.nd hsub
  simpa using this
theorem labInv_iter (E M : List (ℕ × ℕ)) (t : ℕ) : LabInv E M ((expand1 E M)^[t] []) := by
  induction t with
  | zero => exact labInv_nil E M
  | succ t ih => rw [Function.iterate_succ_apply']; exact labInv_expand1 ih
theorem iter_fix_or_len (E M : List (ℕ × ℕ)) (t : ℕ) :
    expand1 E M ((expand1 E M)^[t] []) = (expand1 E M)^[t] [] ∨
      ((expand1 E M)^[t] []).length = t := by
  induction t with
  | zero => right; rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    rcases ih with ih | ih
    · left; rw [ih, ih]
    · rcases expand1_cases E M ((expand1 E M)^[t] []) with ⟨he, -⟩ | ⟨e, -, -, he⟩
      · left; rw [he, he]
      · right; rw [he, List.length_append, ih]; rfl
theorem labels_fix (E M : List (ℕ × ℕ)) : expand1 E M (labels E M) = labels E M := by
  unfold labels
  rcases iter_fix_or_len E M E.length with h | h
  · exact h
  · rcases expand1_cases E M ((expand1 E M)^[E.length] []) with ⟨he, -⟩ | ⟨e, -, -, he⟩
    · exact he
    · exfalso
      have h1 := (labInv_expand1 (labInv_iter E M E.length)).length_le
      rw [he, List.length_append, h] at h1
      simp at h1
theorem labels_inv (E M : List (ℕ × ℕ)) : LabInv E M (labels E M) := labInv_iter E M _
theorem labels_closed (E M : List (ℕ × ℕ)) (e : ℕ × ℕ) (he : e ∈ E)
    (hz : (∀ v, (e.1, v) ∉ M) ∨ ∃ v, (e.1, v) ∈ M ∧ v ∈ (labels E M).map Prod.fst) :
    e.2 ∈ (labels E M).map Prod.fst := by
  rcases expand1_cases E M (labels E M) with ⟨-, hall⟩ | ⟨e', -, -, he'⟩
  · have := hall e he
    simp only [expTest, Bool.and_eq_false_iff, Bool.not_eq_false'] at this
    rcases this with h | h
    · rw [← Bool.not_eq_true, inZL_iff] at h; exact absurd hz h
    · exact (labeledR_iff _ _).1 h
  · have := labels_fix E M
    rw [he'] at this
    have := congrArg List.length this
    simp at this
theorem konig {E M : List (ℕ × ℕ)} (hM : IsMat E M)
    (hfree : ∀ p ∈ labels E M, ∃ f ∈ M, f.2 = p.1) (M' : List (ℕ × ℕ)) (hM' : IsMat E M') :
    M'.length ≤ M.length := by
  classical
  set lab := labels E M
  let Z : ℕ → Prop := fun l => (∀ v, (l, v) ∉ M) ∨ ∃ v, (l, v) ∈ M ∧ v ∈ lab.map Prod.fst
  have himg : ∀ e ∈ M', ∃ f ∈ M, (Z e.1 ∧ f.2 = e.2) ∨ (¬ Z e.1 ∧ f.1 = e.1) := by
    intro e he
    by_cases hz : Z e.1
    · have hl := labels_closed E M e (hM'.1 e he) hz
      obtain ⟨p, hp, hpe⟩ := List.mem_map.1 hl
      obtain ⟨f, hf, hfp⟩ := hfree p hp
      exact ⟨f, hf, Or.inl ⟨hz, hfp.trans hpe⟩⟩
    · have : ∃ v, (e.1, v) ∈ M := by
        by_contra hc; push Not at hc; exact hz (Or.inl hc)
      obtain ⟨v, hv⟩ := this
      exact ⟨_, hv, Or.inr ⟨hz, rfl⟩⟩
  choose! φ hφM hφ using himg
  have hinj : ∀ a ∈ M', ∀ b ∈ M', φ a = φ b → a = b := by
    intro a ha b hb hab
    have key : ∀ a ∈ M', ∀ b ∈ M', φ a = φ b → Z a.1 → φ a = φ a ∧ ¬ (¬ Z b.1 ∧ (φ b).1 = b.1) := by
      intro a ha b hb hab hza
      refine ⟨rfl, ?_⟩
      rintro ⟨hzb, hb1⟩
      apply hzb
      rcases hφ a ha with ⟨-, h2⟩ | ⟨h, -⟩
      · right
        refine ⟨(φ b).2, ?_, ?_⟩
        · have := hφM b hb; rw [← hb1]; exact this
        · rw [← hab, h2]
          have hl := labels_closed E M a (hM'.1 a ha) hza
          exact hl
      · exact absurd hza h
    rcases hφ a ha with ⟨hza, h2a⟩ | ⟨hza, h1a⟩ <;> rcases hφ b hb with ⟨hzb, h2b⟩ | ⟨hzb, h1b⟩
    · exact right_unique hM'.2.2 ha hb (by rw [← h2a, ← h2b, hab])
    · exact absurd ⟨hzb, h1b⟩ (key a ha b hb hab hza).2
    · exact absurd ⟨hza, h1a⟩ (key b hb a ha hab.symm hzb).2
    · exact left_unique hM'.2.1 ha hb (by rw [← h1a, ← h1b, hab])
  have hnd' : M'.Nodup := List.Nodup.of_map _ hM'.2.1
  have hnd : M.Nodup := List.Nodup.of_map _ hM.2.1
  have h1 : (M'.map φ).Nodup := List.Nodup.map_on hinj hnd'
  have h2 : M'.map φ ⊆ M := by
    intro x hx; obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx; exact hφM a ha
  have := List.Nodup.length_le_of_subset h1 h2
  simpa using this
theorem predOf_eq {lab : List (ℕ × ℕ)} (hnd : (lab.map Prod.fst).Nodup) {p : ℕ × ℕ} (hp : p ∈ lab) :
    predOf lab p.1 = p.2 := by
  unfold predOf
  cases h : lab.find? (fun q => q.1 == p.1) with
  | none =>
    have := List.find?_eq_none.1 h p hp; simp at this
  | some q =>
    have hq := List.mem_of_find?_eq_some h
    have hq1 := List.find?_some h
    simp only [beq_iff_eq] at hq1
    have := left_unique hnd hq hp hq1
    simp [this]
theorem augStep_done (lab : List (ℕ × ℕ)) (w : ℕ) (Mc : List (ℕ × ℕ)) (n : ℕ) :
    (augStep lab)^[n] (w, Mc, true) = (w, Mc, true) :=
  Function.iterate_fixed (by simp [augStep]) n
structure AugInv (E M lab Mc : List (ℕ × ℕ)) (i : ℕ) (hi : i < lab.length) : Prop where
  mat : IsMat E Mc
  len : Mc.length = M.length
  free : ∀ f ∈ Mc, f.2 ≠ (lab[i]).1
  agree : ∀ k (hk : k ≤ i) v, ((lab[k]'(by omega)).2, v) ∈ Mc ↔ ((lab[k]'(by omega)).2, v) ∈ M
theorem filter_one {Mc : List (ℕ × ℕ)} (hnd : (Mc.map Prod.fst).Nodup) {f : ℕ × ℕ} (hf : f ∈ Mc) :
    (Mc.filter (fun g => !(g.1 == f.1))).length + 1 = Mc.length := by
  have h1 := List.length_eq_length_filter_add (l := Mc) (fun g => (g.1 == f.1))
  have h2 : (Mc.filter (fun g => g.1 == f.1)).length = 1 := by
    have hs : Mc.filter (fun g => g.1 == f.1) ⊆ [f] := by
      intro x hx
      rw [List.mem_filter, beq_iff_eq] at hx
      simp [left_unique hnd hx.1 hf hx.2]
    have hn : (Mc.filter (fun g => g.1 == f.1)).Nodup := (List.Nodup.of_map _ hnd).filter _
    have hle := List.Nodup.length_le_of_subset hn hs
    have hpos : 0 < (Mc.filter (fun g => g.1 == f.1)).length :=
      List.length_pos_of_mem (List.mem_filter.2 ⟨hf, by simp⟩)
    simp at hle; omega
  omega
theorem aug_run {E M lab : List (ℕ × ℕ)} (hL : LabInv E M lab) (hM : IsMat E M) :
    ∀ fuel i (hi : i < lab.length) Mc, AugInv E M lab Mc i hi → i < fuel →
      ((augStep lab)^[fuel] ((lab[i]).1, Mc, false)).2.2 = true ∧
      IsMat E ((augStep lab)^[fuel] ((lab[i]).1, Mc, false)).2.1 ∧
      ((augStep lab)^[fuel] ((lab[i]).1, Mc, false)).2.1.length = M.length + 1 := by
  intro fuel
  induction fuel with
  | zero => intro i hi Mc _ h; omega
  | succ n ih =>
    intro i hi Mc hA hif
    rw [Function.iterate_succ_apply]
    have hpred : predOf lab (lab[i]).1 = (lab[i]).2 := predOf_eq hL.nd (List.getElem_mem hi)
    have hE : ((lab[i]).2, (lab[i]).1) ∈ E := hL.edge _ (List.getElem_mem hi)
    cases hfind : Mc.find? (fun f => f.1 == (lab[i]).2) with
    | none =>
      have hstep : augStep lab ((lab[i]).1, Mc, false) =
          ((lab[i]).1, Mc ++ [((lab[i]).2, (lab[i]).1)], true) := by
        simp [augStep, hpred, hfind]
      rw [hstep, augStep_done]
      have hnl : ∀ f ∈ Mc, f.1 ≠ (lab[i]).2 := by
        intro f hf h
        have := List.find?_eq_none.1 hfind f hf
        simp [h] at this
      refine ⟨rfl, ⟨?_, ?_, ?_⟩, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hA.mat.1 e he
        · simp only [List.mem_singleton] at he; rw [he]; exact hE
      · rw [List.map_append, List.nodup_append]
        refine ⟨hA.mat.2.1, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨f, hf, hfe⟩ := List.mem_map.1 ha
        exact hnl f hf hfe
      · rw [List.map_append, List.nodup_append]
        refine ⟨hA.mat.2.2, by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨f, hf, hfe⟩ := List.mem_map.1 ha
        exact hA.free f hf hfe
      · simp [hA.len]
    | some f =>
      have hfM : f ∈ Mc := List.mem_of_find?_eq_some hfind
      have hf1 : f.1 = (lab[i]).2 := by simpa using List.find?_some hfind
      have hfM' : f ∈ M := by
        have := (hA.agree i le_rfl f.2).1 (by rw [← hf1]; exact hfM)
        rwa [← hf1] at this
      obtain ⟨j, hj, hjM⟩ : ∃ j, ∃ hj : j < i, ((lab[i]).2, (lab[j]'(by omega)).1) ∈ M := by
        rcases hL.reach i hi with h | h
        · exact absurd (by rw [← hf1]; exact hfM') (h f.2)
        · exact h
      have hf2 : f.2 = (lab[j]'(by omega)).1 := by
        have := left_unique hM.2.1 hfM' hjM (by simp [hf1])
        rw [this]
      have hstep : augStep lab ((lab[i]).1, Mc, false) =
          ((lab[j]'(by omega)).1, Mc.filter (fun g => !(g.1 == (lab[i]).2)) ++
            [((lab[i]).2, (lab[i]).1)], false) := by
        simp [augStep, hpred, hfind, hf2]
      rw [hstep]
      have hji : j < lab.length := by omega
      refine ih j hji _ ?_ (by omega)
      have hnd2 : ((lab.map Prod.fst)).Nodup := hL.nd
      have hneq : (lab[i]).1 ≠ (lab[j]'hji).1 := by
        intro h
        have := (List.Nodup.getElem_inj_iff (l := lab.map Prod.fst) hL.nd
          (i := i) (j := j) (hi := by simpa using hi) (hj := by simpa using hji)).1 (by simpa using h)
        omega
      refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
      · intro e he
        rcases List.mem_append.1 he with he | he
        · exact hA.mat.1 e (List.mem_filter.1 he).1
        · simp only [List.mem_singleton] at he; rw [he]; exact hE
      · rw [List.map_append, List.nodup_append]
        refine ⟨(hA.mat.2.1.sublist (List.Sublist.map _ List.filter_sublist)), by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨g, hg, hge⟩ := List.mem_map.1 ha
        have := (List.mem_filter.1 hg).2
        simp [hge] at this
      · rw [List.map_append, List.nodup_append]
        refine ⟨(hA.mat.2.2.sublist (List.Sublist.map _ List.filter_sublist)), by simp, ?_⟩
        simp only [List.map_cons, List.map_nil, List.mem_singleton]
        rintro a ha b rfl rfl
        obtain ⟨g, hg, hge⟩ := List.mem_map.1 ha
        exact hA.free g (List.mem_filter.1 hg).1 hge
      · have := filter_one hA.mat.2.1 hfM
        rw [hf1] at this
        have := hA.len
        simp only [List.length_append, List.length_singleton]
        omega
      · intro g hg
        rcases List.mem_append.1 hg with hg | hg
        · intro h
          have hg' := List.mem_filter.1 hg
          have : g = f := right_unique hA.mat.2.2 hg'.1 hfM (by rw [h, hf2])
          rw [this, hf1] at hg'
          simp at hg'
        · simp only [List.mem_singleton] at hg; rw [hg]; exact hneq
      · intro k hk v
        have hkl : (lab[k]'(by omega)).2 ≠ (lab[i]).2 := by
          intro h
          rcases hL.reach k (by omega) with h1 | ⟨j', hj', h2⟩
          · rw [h] at h1; exact h1 _ hjM
          · rw [h] at h2
            have := left_unique hM.2.1 h2 hjM rfl
            simp only [Prod.mk.injEq, true_and] at this
            have := (List.Nodup.getElem_inj_iff (l := lab.map Prod.fst) hL.nd
              (i := j') (j := j) (hi := by simp; omega) (hj := by simpa using hji)).1 (by simpa using this)
            omega
        rw [← hA.agree k (by omega) v]
        simp only [List.mem_append, List.mem_filter, List.mem_singleton, Prod.mk.injEq]
        constructor
        · rintro (⟨h, -⟩ | ⟨h, -⟩)
          · exact h
          · exact absurd h hkl
        · intro h; left; exact ⟨h, by simpa using hkl⟩
def IsMax (E M : List (ℕ × ℕ)) : Prop := ∀ M', IsMat E M' → M'.length ≤ M.length
theorem phase_spec {E M : List (ℕ × ℕ)} (hM : IsMat E M) :
    IsMat E (phase E M) ∧ ((phase E M).length = M.length + 1 ∨ (phase E M = M ∧ IsMax E M)) := by
  have hL := labels_inv E M
  cases hfind : (labels E M).find? (freeTest M) with
  | none =>
    have hph : phase E M = M := by simp [phase, hfind]
    rw [hph]
    refine ⟨hM, Or.inr ⟨rfl, fun M' hM' => konig hM ?_ M' hM'⟩⟩
    intro p hp
    have := List.find?_eq_none.1 hfind p hp
    simpa [freeTest] using this
  | some p =>
    have hp := List.mem_of_find?_eq_some hfind
    have hpf := List.find?_some hfind
    simp only [freeTest, Bool.not_eq_true', List.any_eq_false, beq_iff_eq] at hpf
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hp
    have hA : AugInv E M (labels E M) M i hi :=
      ⟨hM, rfl, fun f hf h => hpf f hf h, fun _ _ _ => Iff.rfl⟩
    have h := aug_run hL hM ((labels E M).length + 1) i hi M hA (by omega)
    have hrun : augRun M (labels E M) =
        (augStep (labels E M))^[(labels E M).length + 1] (((labels E M)[i]).1, M, false) := by
      simp [augRun, hfind]
    have hc : (((labels E M).find? (freeTest M)).isSome && (augRun M (labels E M)).2.2) = true := by
      rw [hfind, hrun]; simpa using h.1
    have hph : phase E M = (augRun M (labels E M)).2.1 := by
      unfold phase; rw [if_pos hc]
    rw [hph, hrun]
    exact ⟨h.2.1, Or.inl h.2.2⟩
theorem maxMatch_spec (E : List (ℕ × ℕ)) : IsMat E (maxMatch E) ∧ IsMax E (maxMatch E) := by
  have key : ∀ t, IsMat E ((phase E)^[t] []) ∧
      (IsMax E ((phase E)^[t] []) ∨ t ≤ ((phase E)^[t] []).length) := by
    intro t
    induction t with
    | zero => exact ⟨⟨by simp, by simp, by simp⟩, Or.inr (by simp)⟩
    | succ t ih =>
      rw [Function.iterate_succ_apply']
      obtain ⟨hM, hor⟩ := ih
      obtain ⟨hM', h'⟩ := phase_spec hM
      refine ⟨hM', ?_⟩
      rcases h' with h' | ⟨h', hmax⟩
      · rcases hor with hor | hor
        · left; intro M' hM''; have := hor M' hM''; omega
        · right; omega
      · left; rw [h']; exact hmax
  obtain ⟨hM, hor⟩ := key E.length
  refine ⟨hM, ?_⟩
  rcases hor with h | h
  · exact h
  · intro M' hM'
    have h1 := List.Nodup.length_le_of_subset (List.Nodup.of_map _ hM'.2.1) hM'.1
    unfold maxMatch; omega
end CoordBoundaries.Throughput.BM
end
section
open Turing.MultiTapeTM
namespace CoordBoundaries.Throughput.BM
abbrev encE : (ℕ × ℕ) ↪ List Bool := encPair encNat encNat
abbrev encLP : List (ℕ × ℕ) ↪ List Bool := encList encE
section Basic
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem matchedL_poly {M : γ → List (ℕ × ℕ)} {l : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun x => matchedL (M x) (l x)) encIn encBool := by
  unfold matchedL; exact ComputableInPolyTime.anyWithInput (test := fun x f => f.1 == l x) hM (by fun_prop)
@[fun_prop] theorem labeledR_poly {M : γ → List (ℕ × ℕ)} {l : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun x => labeledR (M x) (l x)) encIn encBool := by
  unfold labeledR; exact ComputableInPolyTime.anyWithInput (test := fun x f => f.1 == l x) hM (by fun_prop)
@[fun_prop] theorem inZL_poly {M lab : γ → List (ℕ × ℕ)} {l : γ → ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP)
    (hl : ComputableInPolyTime l encIn encNat) :
    ComputableInPolyTime (fun x => inZL (M x) (lab x) (l x)) encIn encBool := by
  unfold inZL
  have : ComputableInPolyTime (fun x => (M x).any (fun f => f.1 == l x && labeledR (lab x) f.2))
      encIn encBool :=
    ComputableInPolyTime.anyWithInput (test := fun x f => f.1 == l x && labeledR (lab x) f.2) hM
      (by fun_prop)
  fun_prop
@[fun_prop] theorem expTest_poly {M lab : γ → List (ℕ × ℕ)} {e : γ → ℕ × ℕ}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP)
    (he : ComputableInPolyTime e encIn encE) :
    ComputableInPolyTime (fun x => expTest (M x) (lab x) (e x)) encIn encBool := by
  unfold expTest; fun_prop
def expFind (E M lab : List (ℕ × ℕ)) : Option (ℕ × ℕ) := E.find? (expTest M lab)
@[fun_prop] theorem expFind_poly {E M lab : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E encIn encLP) (hM : ComputableInPolyTime M encIn encLP)
    (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => expFind (E x) (M x) (lab x)) encIn (encOption encE) :=
  ComputableInPolyTime.findWithInput (test := fun x e => expTest (M x) (lab x) e) hE (by fun_prop)
@[fun_prop] theorem expand1_poly {E M lab : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E encIn encLP) (hM : ComputableInPolyTime M encIn encLP)
    (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => expand1 (E x) (M x) (lab x)) encIn encLP := by
  have e : (fun x => expand1 (E x) (M x) (lab x)) = fun x =>
      if (expFind (E x) (M x) (lab x)).isSome then
        lab x ++ [(((expFind (E x) (M x) (lab x)).getD (0, 0)).2,
          ((expFind (E x) (M x) (lab x)).getD (0, 0)).1)]
      else lab x := rfl
  rw [e]; fun_prop
end Basic
section Sizes
theorem size_mem {α : Type} (enc : α ↪ List Bool) {l : List α} {a : α} (h : a ∈ l) :
    (enc a).length ≤ (encList enc l).length := by
  have h1 := sum_length_le_length_encList enc l
  have h2 : (enc a).length ≤ (l.map fun a => (enc a).length).sum :=
    List.le_sum_of_mem (List.mem_map.2 ⟨a, h, rfl⟩)
  omega
theorem length_le_size {α : Type} (enc : α ↪ List Bool) (l : List α) :
    l.length ≤ (encList enc l).length := by
  rw [length_encList]
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons, List.sum_cons, List.length_cons]; omega
theorem size_fst (p : ℕ × ℕ) : (encNat p.1).length ≤ (encE p).length := by
  rw [length_encPair]; omega
theorem size_snd (p : ℕ × ℕ) : (encNat p.2).length ≤ (encE p).length := by
  rw [length_encPair]; omega
theorem size_pair (a b : ℕ) : (encE (a, b)).length = 2 * (encNat a).length + 1 + (encNat b).length := by
  rw [length_encPair]
end Sizes
theorem labels_poly : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => labels x.1 x.2)
    (encPair encLP encLP) encLP := by
  refine ComputableInPolyTime.iterateWith (par := fun x => x) (count := fun x => x.1.length)
    (init := fun _ => ([] : List (ℕ × ℕ))) (step := fun p lab => expand1 p.1 p.2 lab)
    (bound := fun x => 8 * ((encPair encLP encLP x).length + 1) ^ 2)
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    (PolyBounded.of_forall_le 8 2 (fun _ => le_rfl)) ?_
  intro x i _
  have hL := labInv_iter x.1 x.2 i
  set lab := (expand1 x.1 x.2)^[i] []
  set S := (encPair encLP encLP x).length
  have hB : (encList encE x.1).length ≤ S := length_le_encPair_left encLP encLP x
  have hel : ∀ p ∈ lab, (encE p).length ≤ 3 * S := by
    intro p hp
    have h1 := size_mem encE (hL.edge p hp)
    have h2 := size_fst (p.2, p.1)
    have h3 := size_snd (p.2, p.1)
    have h4 := size_pair p.2 p.1
    rw [size_pair]
    simp only at h2 h3
    omega
  have hlen : lab.length ≤ S := by
    have := hL.length_le; have := length_le_size encE x.1; omega
  have := length_encList_le encE lab hel
  calc (encLP lab).length ≤ lab.length * (2 * (3 * S) + 1) := this
    _ ≤ S * (2 * (3 * S) + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ 8 * (S + 1) ^ 2 := by nlinarith
abbrev encSt : (ℕ × List (ℕ × ℕ) × Bool) ↪ List Bool := encPair encNat (encPair encLP encBool)
def predFind (lab : List (ℕ × ℕ)) (w : ℕ) : Option (ℕ × ℕ) := lab.find? (fun p => p.1 == w)
def findL (Mc : List (ℕ × ℕ)) (l : ℕ) : Option (ℕ × ℕ) := Mc.find? (fun f => f.1 == l)
def filterL (Mc : List (ℕ × ℕ)) (l : ℕ) : List (ℕ × ℕ) := Mc.filter (fun g => !(g.1 == l))
def freeFind (M lab : List (ℕ × ℕ)) : Option (ℕ × ℕ) := lab.find? (freeTest M)
section Basic2
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem predFind_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => predFind (lab x) (w x)) encIn (encOption encE) := by
  unfold predFind; exact ComputableInPolyTime.findWithInput (test := fun x p => p.1 == w x) hlab (by fun_prop)
@[fun_prop] theorem findL_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => findL (lab x) (w x)) encIn (encOption encE) := by
  unfold findL; exact ComputableInPolyTime.findWithInput (test := fun x p => p.1 == w x) hlab (by fun_prop)
@[fun_prop] theorem filterL_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => filterL (lab x) (w x)) encIn encLP := by
  unfold filterL; exact ComputableInPolyTime.filterWithInput (test := fun x g => !(g.1 == w x)) hlab (by fun_prop)
@[fun_prop] theorem freeFind_poly {M lab : γ → List (ℕ × ℕ)}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => freeFind (M x) (lab x)) encIn (encOption encE) := by
  have ht : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => freeTest (M p.1) p.2)
      (encPair encIn encE) encBool := by
    have h1 : ComputableInPolyTime (fun p : γ × (ℕ × ℕ) => (M p.1).any (fun f => f.2 == p.2.1))
        (encPair encIn encE) encBool :=
      ComputableInPolyTime.anyWithInput (test := fun (p : γ × (ℕ × ℕ)) (f : ℕ × ℕ) => f.2 == p.2.1)
        (list := fun p => M p.1) (by fun_prop) (by fun_prop)
    unfold freeTest; fun_prop
  unfold freeFind
  exact ComputableInPolyTime.findWithInput (test := fun x p => freeTest (M x) p) hlab ht
@[fun_prop] theorem predOf_poly {lab : γ → List (ℕ × ℕ)} {w : γ → ℕ}
    (hlab : ComputableInPolyTime lab encIn encLP) (hw : ComputableInPolyTime w encIn encNat) :
    ComputableInPolyTime (fun x => predOf (lab x) (w x)) encIn encNat := by
  have e : (fun x => predOf (lab x) (w x)) = fun x => ((predFind (lab x) (w x)).getD (0, 0)).2 := rfl
  rw [e]; fun_prop
end Basic2
theorem augStep_poly : ComputableInPolyTime
    (fun p : List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ) × Bool) => augStep p.1 p.2)
    (encPair encLP encSt) encSt := by
  have e : (fun p : List (ℕ × ℕ) × (ℕ × List (ℕ × ℕ) × Bool) => augStep p.1 p.2) = fun p =>
      if p.2.2.2 then p.2 else
      if (findL p.2.2.1 (predOf p.1 p.2.1)).isSome then
        (((findL p.2.2.1 (predOf p.1 p.2.1)).getD (0, 0)).2,
          filterL p.2.2.1 (predOf p.1 p.2.1) ++ [(predOf p.1 p.2.1, p.2.1)], false)
      else (p.2.1, p.2.2.1 ++ [(predOf p.1 p.2.1, p.2.1)], true) := rfl
  rw [e]; fun_prop
theorem sizes_in (x : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    (encList encE x.1).length ≤ (encPair encLP encLP x).length ∧
      (encList encE x.2).length ≤ (encPair encLP encLP x).length := by
  constructor <;>
  · show _ ≤ (encPair (encList encE) (encList encE) x).length
    rw [length_encPair]; omega
theorem num_in {l : List (ℕ × ℕ)} {S : ℕ} (hS : (encList encE l).length ≤ S) {f : ℕ × ℕ}
    (hf : f ∈ l) : (encNat f.1).length ≤ S ∧ (encNat f.2).length ≤ S := by
  have := size_mem encE hf
  exact ⟨(size_fst f).trans (this.trans hS), (size_snd f).trans (this.trans hS)⟩
def GoodSt (S : ℕ) (st : ℕ × List (ℕ × ℕ) × Bool) : Prop :=
  (encNat st.1).length ≤ S ∧ ∀ f ∈ st.2.1, (encNat f.1).length ≤ S ∧ (encNat f.2).length ≤ S
theorem predOf_small {lab : List (ℕ × ℕ)} {S : ℕ} (hS : (encList encE lab).length ≤ S) (w : ℕ) :
    (encNat (predOf lab w)).length ≤ S := by
  unfold predOf
  cases h : lab.find? (fun p => p.1 == w) with
  | none => show (encNat 0).length ≤ S; exact Nat.zero_le _
  | some p => exact (num_in hS (List.mem_of_find?_eq_some h)).2
theorem augStep_good {lab : List (ℕ × ℕ)} {S : ℕ} (hS : (encList encE lab).length ≤ S)
    {st : ℕ × List (ℕ × ℕ) × Bool} (hg : GoodSt S st) :
    GoodSt S (augStep lab st) ∧ (augStep lab st).2.1.length ≤ st.2.1.length + 1 := by
  obtain ⟨w, Mc, b⟩ := st
  obtain ⟨hw, hMc⟩ := hg
  have hp := predOf_small hS w
  unfold augStep
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte]
    cases h : Mc.find? (fun f => f.1 == predOf lab w) with
    | none =>
      simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, List.length_append,
        List.length_singleton, le_refl, and_true]
      refine ⟨hw, fun f hf => ?_⟩
      rcases List.mem_append.1 hf with hf | hf
      · exact hMc f hf
      · simp only [List.mem_singleton] at hf; subst hf; exact ⟨hp, hw⟩
    | some g =>
      simp only [Option.isSome_some, ↓reduceIte, Option.getD_some, List.length_append,
        List.length_singleton]
      have hg := List.mem_of_find?_eq_some h
      refine ⟨⟨(hMc g hg).2, fun f hf => ?_⟩, ?_⟩
      · rcases List.mem_append.1 hf with hf | hf
        · exact hMc f (List.mem_filter.1 hf).1
        · simp only [List.mem_singleton] at hf; subst hf; exact ⟨hp, hw⟩
      · have := List.length_filter_le (fun g => !(g.1 == predOf lab w)) Mc
        omega
  · simp only [↓reduceIte]; exact ⟨⟨hw, hMc⟩, by omega⟩
theorem goodSt_size {S L : ℕ} {st : ℕ × List (ℕ × ℕ) × Bool} (hg : GoodSt S st)
    (hL : st.2.1.length ≤ L) :
    (encSt st).length ≤ 2 * S + 3 + 2 * (L * (2 * (3 * S + 1) + 1)) := by
  obtain ⟨w, Mc, b⟩ := st
  obtain ⟨hw, hMc⟩ := hg
  have hel : ∀ f ∈ Mc, (encE f).length ≤ 3 * S + 1 := by
    intro f hf
    have := size_pair f.1 f.2
    have h := hMc f hf
    simp only [Prod.mk.eta] at this
    omega
  have h1 := length_encList_le encE Mc hel
  have h2 : Mc.length * (2 * (3 * S + 1) + 1) ≤ L * (2 * (3 * S + 1) + 1) :=
    Nat.mul_le_mul_right _ hL
  show (encPair encNat (encPair (encList encE) encBool) (w, Mc, b)).length ≤ _
  rw [length_encPair, length_encPair]
  have : (encBool b).length = 1 := by simp
  simp only at hw h1 ⊢
  omega
theorem augRun_poly : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => augRun x.1 x.2)
    (encPair encLP encLP) encSt := by
  have e : (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => augRun x.1 x.2) = fun x =>
      (augStep x.2)^[x.2.length + 1] (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false) := rfl
  rw [e]
  have hpar : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => x.2)
      (encPair encLP encLP) encLP := by fun_prop
  have hcount : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => x.2.length + 1)
      (encPair encLP encLP) encUnary := by fun_prop
  have hinit : ComputableInPolyTime
      (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false))
      (encPair encLP encLP) encSt := by fun_prop
  refine ComputableInPolyTime.iterateWith hpar hcount hinit augStep_poly
    (bound := fun x => 100 * ((encPair encLP encLP x).length + 1) ^ 2)
    (PolyBounded.of_forall_le 100 2 (fun _ => le_rfl)) ?_
  intro x i hi
  set S := (encPair encLP encLP x).length
  obtain ⟨h1, h2⟩ := sizes_in x
  have key : ∀ j, GoodSt S ((augStep x.2)^[j] (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false)) ∧
      ((augStep x.2)^[j] (((freeFind x.1 x.2).getD (0, 0)).1, x.1, false)).2.1.length ≤
        x.1.length + j := by
    intro j
    induction j with
    | zero =>
      refine ⟨⟨?_, fun f hf => num_in h1 hf⟩, by simp⟩
      unfold freeFind
      cases h : x.2.find? (freeTest x.1) with
      | none => exact Nat.zero_le _
      | some p => exact (num_in h2 (List.mem_of_find?_eq_some h)).1
    | succ j ih =>
      rw [Function.iterate_succ_apply']
      have := augStep_good h2 ih.1
      exact ⟨this.1, by omega⟩
  obtain ⟨hg, hl⟩ := key i
  have hL1 := length_le_size encE x.1
  have hL2 := length_le_size encE x.2
  have hs := goodSt_size hg (L := 2 * S + 1) (by omega)
  calc _ ≤ 2 * S + 3 + 2 * ((2 * S + 1) * (2 * (3 * S + 1) + 1)) := hs
    _ ≤ 100 * (S + 1) ^ 2 := by nlinarith
section Wrap
variable {γ : Type} {encIn : γ ↪ List Bool}
@[fun_prop] theorem labels_poly' {E M : γ → List (ℕ × ℕ)}
    (hE : ComputableInPolyTime E encIn encLP) (hM : ComputableInPolyTime M encIn encLP) :
    ComputableInPolyTime (fun x => labels (E x) (M x)) encIn encLP := by
  have h : ComputableInPolyTime (fun x => (E x, M x)) encIn (encPair encLP encLP) := by fun_prop
  have h2 := labels_poly.comp h
  exact h2
@[fun_prop] theorem augRun_poly' {M lab : γ → List (ℕ × ℕ)}
    (hM : ComputableInPolyTime M encIn encLP) (hlab : ComputableInPolyTime lab encIn encLP) :
    ComputableInPolyTime (fun x => augRun (M x) (lab x)) encIn encSt := by
  have h : ComputableInPolyTime (fun x => (M x, lab x)) encIn (encPair encLP encLP) := by fun_prop
  have h2 := augRun_poly.comp h
  exact h2
end Wrap
theorem phase_poly : ComputableInPolyTime (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => phase x.1 x.2)
    (encPair encLP encLP) encLP := by
  have e : (fun x : List (ℕ × ℕ) × List (ℕ × ℕ) => phase x.1 x.2) = fun x =>
      if (freeFind x.2 (labels x.1 x.2)).isSome && (augRun x.2 (labels x.1 x.2)).2.2 then
        (augRun x.2 (labels x.1 x.2)).2.1 else x.2 := rfl
  rw [e]; fun_prop
theorem phase_iter_mat (E : List (ℕ × ℕ)) (t : ℕ) : IsMat E ((phase E)^[t] []) := by
  induction t with
  | zero => exact ⟨by simp, by simp, by simp⟩
  | succ t ih => rw [Function.iterate_succ_apply']; exact (phase_spec ih).1
theorem maxMatch_poly : ComputableInPolyTime maxMatch encLP encLP := by
  have e : maxMatch = fun E => (phase ((fun E => E) E))^[E.length] ((fun _ => ([] : List (ℕ × ℕ))) E) := rfl
  rw [e]
  have hpar : ComputableInPolyTime (fun E : List (ℕ × ℕ) => E) encLP encLP := by fun_prop
  have hcount : ComputableInPolyTime (fun E : List (ℕ × ℕ) => E.length) encLP encUnary := by fun_prop
  have hinit : ComputableInPolyTime (fun _ : List (ℕ × ℕ) => ([] : List (ℕ × ℕ))) encLP encLP := by
    fun_prop
  refine ComputableInPolyTime.iterateWith hpar hcount hinit phase_poly
    (bound := fun E => 8 * ((encLP E).length + 1) ^ 2)
    (PolyBounded.of_forall_le 8 2 (fun _ => le_rfl)) ?_
  intro E i _
  have hM := phase_iter_mat E i
  set M := (phase E)^[i] []
  set S := (encList encE E).length
  have hel : ∀ f ∈ M, (encE f).length ≤ S := fun f hf => size_mem encE (hM.1 f hf)
  have hlen : M.length ≤ S := by
    have h1 := List.Nodup.length_le_of_subset (List.Nodup.of_map _ hM.2.1) hM.1
    have h2 := length_le_size encE E
    omega
  have h := length_encList_le encE M hel
  show (encList encE M).length ≤ 8 * (S + 1) ^ 2
  calc (encList encE M).length ≤ M.length * (2 * S + 1) := h
    _ ≤ S * (2 * S + 1) := Nat.mul_le_mul_right _ hlen
    _ ≤ 8 * (S + 1) ^ 2 := by nlinarith
end CoordBoundaries.Throughput.BM
end
section
open Classical
namespace CoordBoundaries.Throughput
namespace MRG
end MRG
namespace Partition
section PartFacts
variable {I : Instance} (P : Partition I.T)
theorem mrg_pt_le {a b : Fin (P.len + 1)} (h : a ≤ b) : P.pt a ≤ P.pt b := P.pt_mono.monotone h
theorem mrg_lo_lt_hi (k : Fin P.len) : P.lo k < P.hi k := by
  unfold Partition.lo Partition.hi
  exact P.pt_mono (Fin.castSucc_lt_succ)
theorem mrg_hi_le_lo {k' k : Fin P.len} (h : k' < k) : P.hi k' ≤ P.lo k := by
  unfold Partition.lo Partition.hi
  apply P.mrg_pt_le
  rw [Fin.le_def]; simp; omega
theorem mrg_hi_le_hi {k k' : Fin P.len} (h : k ≤ k') : P.hi k ≤ P.hi k' := by
  unfold Partition.hi; apply P.mrg_pt_le; rw [Fin.le_def]; simp; omega
theorem mrg_lo_le_lo {k k' : Fin P.len} (h : k ≤ k') : P.lo k ≤ P.lo k' := by
  unfold Partition.lo; apply P.mrg_pt_le; rw [Fin.le_def]; simp; omega
theorem mrg_BL_eq_of (j : Fin I.n) (k : Fin P.len) (h1 : P.lo k ≤ I.r j) (h2 : I.r j < P.hi k) :
    P.BL j = k := by
  unfold Partition.BL
  have : (Finset.univ.filter fun k' : Fin P.len => P.hi k' ≤ I.r j) = Finset.Iio k := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro h; by_contra hc; push Not at hc
      have := P.mrg_hi_le_hi hc; omega
    · intro h; have := P.mrg_hi_le_lo h; omega
  rw [this, Fin.card_Iio]
theorem mrg_BR_eq_of (j : Fin I.n) (k : Fin P.len) (h1 : P.lo k < I.d j) (h2 : I.d j ≤ P.hi k) :
    P.BR j = k := by
  unfold Partition.BR
  have : (Finset.univ.filter fun k' : Fin P.len => P.hi k' < I.d j) = Finset.Iio k := by
    ext k'; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
    constructor
    · intro h; by_contra hc; push Not at hc
      have := P.mrg_hi_le_hi hc; omega
    · intro h; have := P.mrg_hi_le_lo h; omega
  rw [this, Fin.card_Iio]
theorem mrg_not_eligible_char (j : Fin I.n) (k : Fin P.len) (t : ℕ) (hp : 0 < I.p j)
    (hw1 : I.r j ≤ t) (hw2 : t + I.p j ≤ I.d j) (hk1 : P.lo k ≤ t) (hk2 : t + I.p j ≤ P.hi k)
    (hne : ¬ P.Eligible j k) : P.BlockInWindow j k ∧ ¬ P.SpansSuperOf j k := by
  have elig_of_BL : P.BL j = k → False := by
    intro hBL; apply hne
    by_cases hloc : P.BL j = P.BR j
    · exact Or.inl ⟨hloc, hBL.symm⟩
    · exact Or.inr ⟨hloc, Or.inl hBL.symm⟩
  have elig_of_BR : P.BR j = k → False := by
    intro hBR; apply hne
    by_cases hloc : P.BL j = P.BR j
    · exact Or.inl ⟨hloc, by rw [hloc]; exact hBR.symm⟩
    · exact Or.inr ⟨hloc, Or.inr (Or.inl hBR.symm)⟩
  have hBW : P.BlockInWindow j k := by
    by_contra hc
    unfold Partition.BlockInWindow at hc
    rcases not_and_or.mp hc with h | h
    · push Not at h
      exact elig_of_BL (P.mrg_BL_eq_of j k (by omega) (by omega))
    · push Not at h
      exact elig_of_BR (P.mrg_BR_eq_of j k (by omega) (by omega))
  refine ⟨hBW, fun hsp => ?_⟩
  apply hne
  by_cases hloc : P.BL j = P.BR j
  · 
    left; refine ⟨hloc, ?_⟩
    obtain ⟨hb1, hb2⟩ := hBW
    have hle : P.BL j ≤ k := by
      unfold Partition.BL
      calc (Finset.univ.filter fun k' : Fin P.len => P.hi k' ≤ I.r j).card
          ≤ (Finset.Iio k).card := by
            apply Finset.card_le_card; intro k' hk'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk'
            simp only [Finset.mem_Iio]; by_contra hc; push Not at hc
            have := P.mrg_hi_le_hi hc; have := P.mrg_lo_lt_hi k; omega
        _ = k := Fin.card_Iio k
    have hge : (k : ℕ) ≤ P.BR j := by
      unfold Partition.BR
      calc (k : ℕ) = (Finset.Iio k).card := (Fin.card_Iio k).symm
        _ ≤ _ := by
            apply Finset.card_le_card; intro k' hk'
            simp only [Finset.mem_Iio] at hk'
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            have := P.mrg_hi_le_lo hk'; have := P.mrg_lo_lt_hi k; omega
    omega
  · exact Or.inr ⟨hloc, Or.inr (Or.inr hsp)⟩
theorem mrg_block_unique (j : Fin I.n) (t : ℕ) (hp : 0 < I.p j) (k k' : Fin P.len)
    (h1 : P.lo k ≤ t) (h2 : t + I.p j ≤ P.hi k) (h1' : P.lo k' ≤ t) (h2' : t + I.p j ≤ P.hi k') :
    k = k' := by
  rcases lt_trichotomy k k' with h | h | h
  · have := P.mrg_hi_le_lo h; omega
  · exact h
  · have := P.mrg_hi_le_lo h; omega
end PartFacts
end Partition
namespace MRG
theorem tau_lt {τ : ℕ → ℕ} {r : ℕ} (hm : ∀ a < r, τ a < τ (a + 1)) {a b : ℕ} (hab : a < b)
    (hb : b ≤ r) : τ a < τ b := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hab with h | h
    · exact lt_trans (ih h (by omega)) (hm b (by omega))
    · subst h; exact hm a (by omega)
theorem tau_le {τ : ℕ → ℕ} {r : ℕ} (hm : ∀ a < r, τ a < τ (a + 1)) {a b : ℕ} (hab : a ≤ b)
    (hb : b ≤ r) : τ a ≤ τ b := by
  rcases Nat.lt_or_eq_of_le hab with h | h
  · exact (tau_lt hm h hb).le
  · rw [h]
def lvLen (r g : ℕ) : ℕ := (r + g - 1) / g
theorem lt_lvLen_iff {r g c : ℕ} (hg : 0 < g) : c < lvLen r g ↔ c * g < r := by
  unfold lvLen
  constructor
  · intro h
    have : (c + 1) * g ≤ r + g - 1 := (Nat.le_div_iff_mul_le hg).mp h
    rw [Nat.add_mul] at this; omega
  · intro h
    apply (Nat.le_div_iff_mul_le hg).mpr
    rw [Nat.succ_mul]; omega
theorem lvLen_mul_ge {r g : ℕ} (hg : 0 < g) : r ≤ lvLen r g * g := by
  unfold lvLen
  have h1 := Nat.div_add_mod (r + g - 1) g
  have h2 := Nat.mod_lt (r + g - 1) hg
  rw [Nat.mul_comm]; omega
def levelPart (T r g Γ : ℕ) (τ : ℕ → ℕ) (h0 : τ 0 = 0) (hr : τ r = T)
    (hm : ∀ a < r, τ a < τ (a + 1)) (hg : 0 < g) : Partition T where
  len := lvLen r g
  pt c := τ (min ((c : ℕ) * g) r)
  pt_mono := by
    intro c c' hcc'
    have hc : (c : ℕ) < lvLen r g := by have := c'.isLt; rw [Fin.lt_def] at hcc'; omega
    rw [lt_lvLen_iff hg] at hc
    have hcc : (c : ℕ) < c' := hcc'
    have : (c : ℕ) * g < (c' : ℕ) * g := Nat.mul_lt_mul_of_pos_right hcc hg
    simp only
    rw [min_eq_left hc.le]
    apply tau_lt hm _ (min_le_right _ _)
    exact lt_min this hc
  pt_zero := by simp [h0]
  pt_last := by
    simp only [Fin.val_last]
    rw [min_eq_right (lvLen_mul_ge hg), hr]
  sb c := (c : ℕ) / Γ
  sb_mono := by
    intro a b hab; exact Nat.div_le_div_right hab
section LP
variable {I : Instance} {r g Γ : ℕ} {τ : ℕ → ℕ} {h0 : τ 0 = 0} {hr : τ r = I.T}
  {hm : ∀ a < r, τ a < τ (a + 1)} {hg : 0 < g}
@[simp] theorem levelPart_len : (levelPart I.T r g Γ τ h0 hr hm hg).len = lvLen r g := rfl
theorem levelPart_lo (c : Fin (levelPart I.T r g Γ τ h0 hr hm hg).len) :
    (levelPart I.T r g Γ τ h0 hr hm hg).lo c = τ (min ((c : ℕ) * g) r) := rfl
theorem levelPart_hi (c : Fin (levelPart I.T r g Γ τ h0 hr hm hg).len) :
    (levelPart I.T r g Γ τ h0 hr hm hg).hi c = τ (min (((c : ℕ) + 1) * g) r) := rfl
theorem levelPart_sb (c : Fin (levelPart I.T r g Γ τ h0 hr hm hg).len) :
    (levelPart I.T r g Γ τ h0 hr hm hg).sb c = (c : ℕ) / Γ := rfl
theorem div_lt_lvLen {a : ℕ} (ha : a < r) (hg : 0 < g) : a / g < lvLen r g := by
  rw [lt_lvLen_iff hg]; exact lt_of_le_of_lt (Nat.div_mul_le_self a g) ha
end LP
theorem tau_min_le {τ : ℕ → ℕ} {r : ℕ} (hm : ∀ a < r, τ a < τ (a + 1)) {x y : ℕ} (h : x ≤ y) :
    τ (min x r) ≤ τ (min y r) :=
  tau_le hm (min_le_min_right r h) (min_le_right _ _)
theorem div_mul_mono {a g u : ℕ} : a / (g * u) * (g * u) ≤ a / g * g := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp
  rw [← Nat.div_div_eq_div_mul]
  calc a / g / u * (g * u) = (a / g / u * u) * g := by ring
    _ ≤ a / g * g := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
theorem succ_div_mul_mono {a g u : ℕ} (hu : 0 < u) :
    (a / g + 1) * g ≤ (a / (g * u) + 1) * (g * u) := by
  rcases Nat.eq_zero_or_pos g with hg | hg
  · subst hg; simp
  rw [← Nat.div_div_eq_div_mul]
  have : a / g + 1 ≤ (a / g / u + 1) * u := by
    have := Nat.lt_div_mul_add (a := a / g) hu; rw [Nat.add_mul]; simp at this ⊢; omega
  calc (a / g + 1) * g ≤ (a / g / u + 1) * u * g := Nat.mul_le_mul_right _ this
    _ = (a / g / u + 1) * (g * u) := by ring
end MRG
end CoordBoundaries.Throughput
end
section
open Finset
namespace CoordBoundaries.Throughput.LM2
variable {n K : ℕ}
noncomputable def Ep (P : ℕ → Fin K → ℝ) (u : (Fin n → Fin K) → ℝ) : ℝ :=
  ∑ f : Fin n → Fin K, (∏ t : Fin n, P t (f t)) * u f
noncomputable def Ec (P : ℕ → Fin K → ℝ) (t : ℕ) (g : Fin K → ℝ) : ℝ := ∑ i, P t i * g i
theorem Ep_prod (P : ℕ → Fin K → ℝ) (G : Fin n → Fin K → ℝ) :
    Ep P (fun f => ∏ t, G t (f t)) = ∏ t : Fin n, Ec P t (G t) := by
  unfold Ep Ec
  simp_rw [← Finset.prod_mul_distrib]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
theorem Ep_one (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) :
    Ep (n := n) P (fun _ => 1) = 1 := by
  have := Ep_prod (n := n) P (fun _ _ => 1)
  simp only [Finset.prod_const_one] at this
  rw [this]
  apply Finset.prod_eq_one
  intro t _
  simp [Ec, hP]
theorem Ep_add (P : ℕ → Fin K → ℝ) (u v : (Fin n → Fin K) → ℝ) :
    Ep P (fun f => u f + v f) = Ep P u + Ep P v := by
  unfold Ep; rw [← Finset.sum_add_distrib]; congr 1; ext f; ring
theorem Ep_smul (P : ℕ → Fin K → ℝ) (c : ℝ) (u : (Fin n → Fin K) → ℝ) :
    Ep P (fun f => c * u f) = c * Ep P u := by
  unfold Ep; rw [Finset.mul_sum]; congr 1; ext f; ring
theorem Ep_sub (P : ℕ → Fin K → ℝ) (u v : (Fin n → Fin K) → ℝ) :
    Ep P (fun f => u f - v f) = Ep P u - Ep P v := by
  unfold Ep; rw [← Finset.sum_sub_distrib]; congr 1; ext f; ring
theorem Ep_sum {ι : Type*} (s : Finset ι) (P : ℕ → Fin K → ℝ) (u : ι → (Fin n → Fin K) → ℝ) :
    Ep P (fun f => ∑ i ∈ s, u i f) = ∑ i ∈ s, Ep P (u i) := by
  unfold Ep; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
theorem Ep_mono (P : ℕ → Fin K → ℝ) (hP0 : ∀ t i, 0 ≤ P t i) (u v : (Fin n → Fin K) → ℝ)
    (h : ∀ f, u f ≤ v f) : Ep P u ≤ Ep P v := by
  unfold Ep
  apply Finset.sum_le_sum
  intro f _
  exact mul_le_mul_of_nonneg_left (h f) (Finset.prod_nonneg fun t _ => hP0 _ _)
theorem Ep_mul_coord (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) (a : Fin n)
    (u : (Fin n → Fin K) → ℝ) (hu : ∀ f c, u (Function.update f a c) = u f) (h : Fin K → ℝ) :
    Ep P (fun f => u f * h (f a)) = Ep P u * Ec P a h := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := a.2; omega⟩
  set e := Fin.insertNthEquiv (fun _ : Fin (m + 1) => Fin K) a
  set W : (Fin m → Fin K) → ℝ := fun g => ∏ t : Fin m, P (a.succAbove t) (g t)
  have hprod : ∀ x g, (∏ t : Fin (m + 1), P t (e (x, g) t)) = P a x * W g := by
    intro x g
    rw [Fin.prod_univ_succAbove _ a]
    simp [e, W, Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove]
  have hind : ∀ x x' g, u (e (x', g)) = u (e (x, g)) := by
    intro x x' g
    have : e (x', g) = Function.update (e (x, g)) a x' := by
      show Fin.insertNth (α := fun _ => Fin K) a x' g =
        Function.update (Fin.insertNth (α := fun _ => Fin K) a x g) a x'
      rw [Fin.update_insertNth]
    rw [this, hu]
  have hsplit : ∀ F : (Fin (m + 1) → Fin K) → ℝ, ∑ f, F f = ∑ x, ∑ g, F (e (x, g)) := by
    intro F
    rw [← Fintype.sum_prod_type', ← e.sum_comp]
  have hEu : ∀ x, Ep P u = ∑ g, W g * u (e (x, g)) := by
    intro x
    unfold Ep
    rw [hsplit]
    simp_rw [hprod]
    calc ∑ x', ∑ g, P a x' * W g * u (e (x', g)) = ∑ x', P a x' * ∑ g, W g * u (e (x, g)) := by
          refine Finset.sum_congr rfl fun x' _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun g _ => ?_
          rw [hind x x' g]; ring
      _ = ∑ g, W g * u (e (x, g)) := by rw [← Finset.sum_mul, hP, one_mul]
  have lhs : Ep P (fun f => u f * h (f a)) = ∑ x, P a x * h x * ∑ g, W g * u (e (x, g)) := by
    unfold Ep
    rw [hsplit]
    simp_rw [hprod]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    have : e (x, g) a = x := by simp [e, Fin.insertNth_apply_same]
    rw [this]; ring
  rw [lhs]
  unfold Ec
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [hEu x]; ring
theorem Ep_coord (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) (a : Fin n) (h : Fin K → ℝ) :
    Ep P (fun f => h (f a)) = Ec P a h := by
  have := Ep_mul_coord P hP a (fun _ => 1) (fun _ _ => rfl) h
  simp only [one_mul] at this
  rw [this, Ep_one P hP, one_mul]
theorem Ep_var (P : ℕ → Fin K → ℝ) (hP : ∀ t, ∑ i, P t i = 1) (hP0 : ∀ t i, 0 ≤ P t i)
    (j : Fin n) (g : Fin K → ℝ) (hg : ∀ i, 0 ≤ g i) (X : Fin n → Fin K → ℝ)
    (hX0 : ∀ k i, 0 ≤ X k i) (hX1 : ∀ k i, X k i ≤ 1) (A : Finset (Fin n)) (hj : j ∉ A) :
    Ep P (fun f => g (f j) * (∑ k ∈ A, X k (f k) - ∑ k ∈ A, Ec P k (X k)) ^ 2) ≤
      Ec P j g * ∑ k ∈ A, Ec P k (X k) := by
  induction A using Finset.induction_on with
  | empty => simp [Ep]
  | insert a A ha ih =>
    have haj : a ≠ j := fun h => hj (h ▸ Finset.mem_insert_self _ _)
    have hjA : j ∉ A := fun h => hj (Finset.mem_insert_of_mem h)
    set D : (Fin n → Fin K) → ℝ := fun f => ∑ k ∈ A, X k (f k) - ∑ k ∈ A, Ec P k (X k)
    have hDu : ∀ (f : Fin n → Fin K) (c : Fin K), D (Function.update f a c) = D f := by
      intro f c
      simp only [D]
      congr 1
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [Function.update_of_ne (fun h : k = a => ha (h ▸ hk))]
    have hgu : ∀ (f : Fin n → Fin K) (c : Fin K), g (Function.update f a c j) = g (f j) := by
      intro f c; rw [Function.update_of_ne haj.symm]
    set ea := Ec P a (X a)
    have hexp : ∀ f, g (f j) * (∑ k ∈ insert a A, X k (f k) - ∑ k ∈ insert a A, Ec P k (X k)) ^ 2 =
        g (f j) * D f ^ 2 + (2 * g (f j) * D f) * (X a (f a) - ea) +
          g (f j) * (X a (f a) - ea) ^ 2 := by
      intro f
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      simp only [D, ea]; ring
    simp_rw [hexp]
    rw [Ep_add, Ep_add]
    have h2 : Ep P (fun f => (2 * g (f j) * D f) * (X a (f a) - ea)) = 0 := by
      rw [Ep_mul_coord P hP a (fun f => 2 * g (f j) * D f) (by intro f c; simp only [hgu, hDu])
        (fun i => X a i - ea)]
      have : Ec P a (fun i => X a i - ea) = 0 := by
        unfold Ec; simp_rw [mul_sub]; rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hP]
        simp [ea, Ec]
      rw [this, mul_zero]
    have h3 : Ep P (fun f => g (f j) * (X a (f a) - ea) ^ 2) ≤ Ec P j g * ea := by
      rw [Ep_mul_coord P hP a (fun f => g (f j)) (by intro f c; simp only [hgu])
        (fun i => (X a i - ea) ^ 2), Ep_coord P hP j g]
      apply mul_le_mul_of_nonneg_left _ (Finset.sum_nonneg fun i _ => mul_nonneg (hP0 _ _) (hg _))
      have hsq : Ec P a (fun i => (X a i - ea) ^ 2) = Ec P a (fun i => X a i ^ 2) - ea ^ 2 := by
        unfold Ec
        have : ∀ i, P a i * (X a i - ea) ^ 2 = P a i * X a i ^ 2 - 2 * ea * (P a i * X a i) + ea ^ 2 * P a i := by
          intro i; ring
        simp_rw [this]
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hP]
        simp only [ea, Ec]; ring
      rw [hsq]
      have : Ec P a (fun i => X a i ^ 2) ≤ ea := by
        unfold Ec
        apply Finset.sum_le_sum
        intro i _
        apply mul_le_mul_of_nonneg_left _ (hP0 _ _)
        nlinarith [hX0 a i, hX1 a i]
      nlinarith [sq_nonneg ea]
    have h1 := ih hjA
    rw [Finset.sum_insert ha, h2]
    simp only [D] at h1 ⊢
    nlinarith [h1, h3]
end CoordBoundaries.Throughput.LM2
end
section
namespace CoordBoundaries.Throughput.TopTz
theorem xor_aux (a H : ℕ) :
    (2 ^ a * (2 * H + 1)) ^^^ (2 ^ a * (2 * H + 1) - 1) = 2 ^ (a + 1) - 1 := by
  have hk : 2 ^ a * (2 * H + 1) = 2 ^ (a + 1) * H + 2 ^ a := by ring
  have hk1 : 2 ^ a * (2 * H + 1) - 1 = 2 ^ (a + 1) * H + (2 ^ a - 1) := by
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    rw [hk]; omega
  have h1 : 2 ^ a < 2 ^ (a + 1) := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ a - 1 < 2 ^ (a + 1) := by omega
  rw [hk1, hk]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, Nat.testBit_two_pow_mul_add _ h1, Nat.testBit_two_pow_mul_add _ h2,
    Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow]
  by_cases hi : i < a + 1
  · simp only [hi, if_true, decide_true]
    by_cases hia : i = a
    · subst hia; simp
    · have : i < a := by omega
      simp [this, Ne.symm hia]
  · simp [hi]
theorem log_aux (a : ℕ) : Nat.log 2 (2 ^ (a + 1) - 1) = a := by
  apply Nat.log_eq_of_pow_le_of_lt_pow
  · have : 2 ^ (a + 1) = 2 * 2 ^ a := by ring
    have : 1 ≤ 2 ^ a := Nat.one_le_two_pow
    omega
  · have : 1 ≤ 2 ^ (a + 1) := Nat.one_le_two_pow
    omega
theorem tz_formula (a H : ℕ) :
    Nat.log 2 ((2 ^ a * (2 * H + 1)) ^^^ (2 ^ a * (2 * H + 1) - 1)) = a := by
  rw [xor_aux, log_aux]
end CoordBoundaries.Throughput.TopTz
end
section
namespace CoordBoundaries.Throughput.LM3
def wOf {α : Type} [BEq α] (E : List α) (x : List ℚ) (e : α) : ℚ := x.getD (E.idxOf e) 0
theorem getD_idxOf_map {α β : Type} [BEq α] [LawfulBEq α] (E : List α) (f : α → β) (d : β) {e : α}
    (he : e ∈ E) : (E.map f).getD (E.idxOf e) d = f e := by
  have hi : E.idxOf e < E.length := List.idxOf_lt_length_iff.mpr he
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_idxOf]
theorem zipWith_eq_map_wOf {α : Type} [BEq α] [LawfulBEq α] (E : List α) (hE : E.Nodup) (x : List ℚ)
    (hx : x.length = E.length) (g : α → ℚ) :
    List.zipWith (· * ·) (E.map g) x = E.map (fun e => g e * wOf E x e) := by
  apply List.ext_getElem
  · simp [hx]
  · intro i h1 h2
    simp only [List.getElem_zipWith, List.getElem_map, wOf]
    congr 1
    rw [List.Nodup.idxOf_getElem hE, List.getD_eq_getElem]
theorem sum_filter_map {α : Type} (E : List α) (P : α → Bool) (w : α → ℚ) :
    ((E.filter P).map w).sum = (E.map fun e => (if P e then (1 : ℚ) else 0) * w e).sum := by
  induction E with
  | nil => simp
  | cons a E ih => by_cases h : P a <;> simp [List.filter_cons, h, ih]
theorem sum_map_le {α : Type} (E : List α) (f g : α → ℚ) (h : ∀ e ∈ E, f e ≤ g e) :
    (E.map f).sum ≤ (E.map g).sum := List.sum_le_sum (by simpa using h)
theorem sum_by_key {α : Type} (E : List α) (key : α → ℕ) (n : ℕ) (hk : ∀ e ∈ E, key e < n)
    (w : α → ℚ) :
    (E.map w).sum = ∑ j ∈ Finset.range n, ((E.filter fun e => key e = j).map w).sum := by
  induction E with
  | nil => simp
  | cons a E ih =>
    simp only [List.map_cons, List.sum_cons, List.filter_cons]
    rw [ih (fun e he => hk e (by simp [he]))]
    have hka := hk a (by simp)
    rw [show (∑ j ∈ Finset.range n, (List.map w (if decide (key a = j) = true then a :: List.filter
        (fun e => decide (key e = j)) E else List.filter (fun e => decide (key e = j)) E)).sum) =
        ∑ j ∈ Finset.range n, ((if key a = j then w a else 0) +
          (List.map w (List.filter (fun e => decide (key e = j)) E)).sum) from
      Finset.sum_congr rfl fun j _ => by by_cases h : key a = j <;> simp [h]]
    rw [Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp [Finset.mem_range.mpr hka]
theorem length_le_one_of_key {α : Type} (l S : List α) (key : α → ℕ) (j : ℕ) (hl : l.Nodup)
    (hS : (S.map key).Nodup) (hsub : ∀ e ∈ l, e ∈ S ∧ key e = j) : l.length ≤ 1 := by
  match l, hl, hsub with
  | [], _, _ => simp
  | [_], _, _ => simp
  | a :: b :: t, hl, hsub =>
    exfalso
    have ha := hsub a (by simp)
    have hb := hsub b (by simp)
    have hab : a ≠ b := by
      intro h; subst h; simp at hl
    exact hab (List.inj_on_of_nodup_map hS ha.1 hb.1 (ha.2.trans hb.2.symm))
theorem length_le_of_nodup_subset {α : Type} [DecidableEq α] (l l' : List α) (hl : l.Nodup)
    (h : ∀ e ∈ l, e ∈ l') : l.length ≤ l'.length :=
  (hl.subperm h).length_le
end CoordBoundaries.Throughput.LM3
end
section
namespace CoordBoundaries.Throughput.StructCOR
def pj (jd : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (jd.getD i (0, 0, 0)).1
def rj (jd : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (jd.getD i (0, 0, 0)).2.1
def dj (jd : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℕ := (jd.getD i (0, 0, 0)).2.2
def horizon (jd : List (ℕ × ℕ × ℕ)) : ℕ := jd.foldr (fun x acc => max x.2.2 acc) 0
def wA (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (j u : ℕ) : ℕ := min ((u - rj jd j) / T) (m - 1)
def wB (T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (j u : ℕ) : ℕ :=
  if u < rj jd j then 0 else (u - rj jd j) / T + 1
def est (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (j u b : ℕ) : Option ℕ :=
  if rj jd j ≤ u ∧ wA m T jd j u < m ∧ wA m T jd j u * T + rj jd j ≤ u ∧
      u + pj jd j ≤ wA m T jd j u * T + dj jd j ∧ u + pj jd j ≤ b then some u
  else if wB T jd j u < m ∧ u ≤ wB T jd j u * T + rj jd j ∧
      wB T jd j u * T + rj jd j + pj jd j ≤ wB T jd j u * T + dj jd j ∧
      wB T jd j u * T + rj jd j + pj jd j ≤ b then some (wB T jd j u * T + rj jd j)
  else none
def finT (jd : List (ℕ × ℕ × ℕ)) (e : ℕ × ℕ) : ℕ := e.2 + pj jd e.1
def pickBetter (jd : List (ℕ × ℕ × ℕ)) : Option (ℕ × ℕ) → ℕ × ℕ → Option (ℕ × ℕ)
  | none, y => some y
  | some z, y => if finT jd y < finT jd z then some y else some z
def best (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (A : List ℕ) (u b : ℕ) : Option (ℕ × ℕ) :=
  A.foldr (fun j acc => match est m T jd j u b with
    | none => acc
    | some s => pickBetter jd acc (j, s)) none
def greedyRun (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) : ℕ → List ℕ → ℕ → ℕ → List (ℕ × ℕ)
  | 0, _, _, _ => []
  | f + 1, A, u, b =>
    match best m T jd A u b with
    | none => []
    | some e => e :: greedyRun m T jd f (A.filter fun x => x != e.1) (finT jd e) b
def chunkF (jd : List (ℕ × ℕ × ℕ)) (cs : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ) → List (ℕ × ℕ)
  | 0, c, c', _ => [(c, c')]
  | f + 1, c, c', out =>
    if cs < out.length ∧ 0 < cs then
      (c, finT jd (out.getD (cs - 1) (0, 0))) ::
        chunkF jd cs f (finT jd (out.getD (cs - 1) (0, 0))) c' (out.drop cs)
    else [(c, c')]
def iterBlocks (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (θ cs : ℕ) :
    List (ℕ × ℕ) → List ℕ → List ((ℕ × ℕ) × Bool) × List (ℕ × ℕ)
  | [], _ => ([], [])
  | Q :: bs, A =>
    let out := greedyRun m T jd A.length A Q.1 Q.2
    if θ < out.length then
      let r := iterBlocks m T jd θ cs bs (A.filter fun j => decide (j ∉ out.map Prod.fst))
      ((chunkF jd cs out.length Q.1 Q.2 out).map (fun B => (B, true)) ++ r.1, out ++ r.2)
    else
      let r := iterBlocks m T jd θ cs bs A
      ((Q, false) :: r.1, r.2)
def csz (k i : ℕ) : ℕ := k ^ (i + 2)
def thr (k i : ℕ) : ℕ := if i = 1 then 0 else k ^ (i + 2)
def stepC (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k i : ℕ) (st : List (ℕ × ℕ) × List (ℕ × ℕ)) :
    List ((ℕ × ℕ) × Bool) × List (ℕ × ℕ) :=
  iterBlocks m T jd (thr k i) (csz k i) st.1 (st.2.map Prod.fst)
def states (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ → List (ℕ × ℕ) × List (ℕ × ℕ)
  | 0 => ([(0, m * T)], (List.range jd.length).map fun j => (j, 0))
  | i + 1 =>
    let r := stepC m T jd k (i + 1) (states m T jd k i)
    (r.1.map Prod.fst, r.2)
def stopIdx (m T : ℕ) (jd : List (ℕ × ℕ × ℕ)) (k : ℕ) : ℕ :=
  ((List.range' 2 (k ^ 2)).find? fun i =>
    decide ((k - 1) * (states m T jd k (i - 1)).2.length ≤ k * (states m T jd k i).2.length)).getD
    (k ^ 2 + 1)
def corPtsL (k m : ℕ) (jd : List (ℕ × ℕ × ℕ)) : List ℕ :=
  if k ^ 3 ≤ jd.length then
    0 :: ((states m (horizon jd) jd (min k jd.length)
      (stopIdx m (horizon jd) jd (min k jd.length))).1.map Prod.snd)
  else [0]
def corPtsP (x : ℕ × ℕ × List (ℕ × ℕ × ℕ)) : List ℕ := corPtsL x.1 x.2.1 x.2.2
def K0 (k : ℕ) : ℕ := 4 * k ^ (k ^ 2 + 3)
def jdOf (I : Instance) : List (ℕ × ℕ × ℕ) := List.ofFn fun j => (I.p j, I.r j, I.d j)
def corPts (k : ℕ) (I : Instance) : List ℕ := corPtsL k I.m (jdOf I)
end CoordBoundaries.Throughput.StructCOR
end


