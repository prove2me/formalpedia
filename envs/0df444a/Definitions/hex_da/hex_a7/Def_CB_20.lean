-- Prove2me | Definitions.hex_da.hex_a7.Def_CB_20
-- name    : CB_20
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T02:26:49.257065+00:00
-- url     : https://prove2.me/theorems/daa75411-f024-4c15-9444-83423d50401a
-- title:
--   Coordinating Boundaries library, part 20
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.LAX.Interp`, `Solutions.LAX.Size`, `Solutions.LAX.Arith`, `Solutions.LAX.Poly`, `Solutions.LAX.Main`, `Solutions.Iface.Lax` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1.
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


