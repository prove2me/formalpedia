-- Prove2me | Definitions.hex_da.hex_5a.Def_CS494X_A1
-- name    : CS494X_A1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:19:46.012492+00:00
-- url     : https://prove2.me/theorems/da5ae0c0-0f78-418c-a274-72212e3da216
-- title:
--   Catalytic sorting machine library, part A1
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_9a.hex_87.Def_CatalyticSorting494_Sorting_Machine
import Mathlib

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
structure DC where
  inputIndex : IndexTape
  cleanIndex : IndexTape
  dirtyIndex : IndexTape
  clean : ℕ → Bool
  dirty : List Bool
  cleanPeak : ℕ
namespace DC
def view (x : List Bool) (d : DC) : View where
  inputIndexBit := d.inputIndex.read
  cleanIndexBit := d.cleanIndex.read
  dirtyIndexBit := d.dirtyIndex.read
  inputBit := x.getD d.inputIndex.address false
  cleanBit := d.clean d.cleanIndex.address
  dirtyBit := d.dirty.getD d.dirtyIndex.address false
def act (d : DC) (a : Action) : DC :=
  let cleanIndex' := d.cleanIndex.update a.cleanIndex.1 a.cleanIndex.2
  { inputIndex := d.inputIndex.update a.inputIndex.1 a.inputIndex.2
    cleanIndex := cleanIndex'
    dirtyIndex := d.dirtyIndex.update a.dirtyIndex.1 a.dirtyIndex.2
    clean := Function.update d.clean d.cleanIndex.address a.cleanWrite
    dirty := d.dirty.set d.dirtyIndex.address a.dirtyWrite
    cleanPeak := max d.cleanPeak (cleanIndex'.address + 1) }
def init (z : List Bool) : DC where
  inputIndex := IndexTape.initial
  cleanIndex := IndexTape.initial
  dirtyIndex := IndexTape.initial
  clean := fun _ => false
  dirty := z
  cleanPeak := 1
def space (d : DC) : ℕ :=
  d.cleanPeak + d.inputIndex.cells.length + d.cleanIndex.cells.length + d.dirtyIndex.cells.length
end DC
inductive Code where
  | act (f : View → Action)
  | seq (p q : Code)
  | br (t : View → Bool) (f : View → Action) (p q : Code)
  | loop (t : View → Bool) (f : View → Action) (p : Code)
inductive Exec (x : List Bool) : Code → DC → DC → ℕ → Prop
  | act (f : View → Action) (d : DC) : Exec x (.act f) d (d.act (f (d.view x))) 1
  | seq {p q : Code} {d d₁ d₂ : DC} {t₁ t₂ : ℕ} :
      Exec x p d d₁ t₁ → Exec x q d₁ d₂ t₂ → Exec x (.seq p q) d d₂ (t₁ + t₂)
  | brT {t : View → Bool} {f : View → Action} {p q : Code} {d d' : DC} {k : ℕ} :
      t (d.view x) = true → Exec x p (d.act (f (d.view x))) d' k → Exec x (.br t f p q) d d' (k + 1)
  | brF {t : View → Bool} {f : View → Action} {p q : Code} {d d' : DC} {k : ℕ} :
      t (d.view x) = false → Exec x q (d.act (f (d.view x))) d' k → Exec x (.br t f p q) d d' (k + 1)
  | loopF {t : View → Bool} {f : View → Action} {p : Code} {d : DC} :
      t (d.view x) = false → Exec x (.loop t f p) d (d.act (f (d.view x))) 1
  | loopT {t : View → Bool} {f : View → Action} {p : Code} {d d₁ d₂ : DC} {k m : ℕ} :
      t (d.view x) = true → Exec x p (d.act (f (d.view x))) d₁ k →
        Exec x (.loop t f p) d₁ d₂ m → Exec x (.loop t f p) d d₂ (k + 1 + m)
namespace Code
def size : Code → ℕ
  | .act _ => 1
  | .seq p q => p.size + q.size
  | .br _ _ p q => 1 + p.size + q.size
  | .loop _ _ p => 1 + p.size
theorem size_pos (c : Code) : 0 < c.size := by
  induction c <;> simp only [size] <;> omega
abbrev Instr := View → Option (ℕ × Action)
def instr : Code → ℕ → ℕ → ℕ → Option Instr
  | .act f, s, k, n => if n = s then some (fun v => some (k, f v)) else none
  | .seq p q, s, k, n =>
      if n < s + p.size then p.instr s (s + p.size) n else q.instr (s + p.size) k n
  | .br t f p q, s, k, n =>
      if n = s then some (fun v => some (if t v then s + 1 else s + 1 + p.size, f v))
      else if n < s + 1 + p.size then p.instr (s + 1) k n else q.instr (s + 1 + p.size) k n
  | .loop t f p, s, k, n =>
      if n = s then some (fun v => some (if t v then s + 1 else k, f v)) else p.instr (s + 1) s n
theorem instr_lt (c : Code) (s k n : ℕ) (h : n < s) : c.instr s k n = none := by
  induction c generalizing s k with
  | act f => simp [instr]; omega
  | seq p q ihp ihq =>
      simp only [instr]; split_ifs with h1
      · exact ihp _ _ h
      · omega
  | br t f p q ihp ihq =>
      simp only [instr]; split_ifs with h1 h2
      · omega
      · exact ihp _ _ (by omega)
      · omega
  | loop t f p ih =>
      simp only [instr]; split_ifs with h1
      · omega
      · exact ih _ _ (by omega)
theorem instr_ge (c : Code) (s k n : ℕ) (h : s + c.size ≤ n) : c.instr s k n = none := by
  induction c generalizing s k with
  | act f => simp [instr, size] at *; omega
  | seq p q ihp ihq =>
      simp only [instr, size] at *; split_ifs with h1
      · omega
      · exact ihq _ _ (by omega)
  | br t f p q ihp ihq =>
      simp only [instr, size] at *; split_ifs with h1 h2
      · omega
      · omega
      · exact ihq _ _ (by omega)
  | loop t f p ih =>
      simp only [instr, size] at *; split_ifs with h1
      · omega
      · exact ih _ _ (by omega)
theorem instr_target (c : Code) (s k n : ℕ) (g : Instr) (hg : c.instr s k n = some g)
    (v : View) (q : ℕ) (a : Action) (hq : g v = some (q, a)) :
    (s ≤ q ∧ q ≤ s + c.size) ∨ q = k := by
  induction c generalizing s k with
  | act f =>
      simp only [instr] at hg; split_ifs at hg; cases hg; simp at hq; right; exact hq.1.symm
  | seq p r ihp ihr =>
      simp only [instr, size] at hg ⊢; split_ifs at hg with h1
      · rcases ihp _ _ hg with h | h <;> left <;> omega
      · rcases ihr _ _ hg with h | h
        · left; omega
        · right; exact h
  | br t f p r ihp ihr =>
      simp only [instr, size] at hg ⊢; split_ifs at hg with h1 h2
      · cases hg; simp at hq; split_ifs at hq <;> (obtain ⟨rfl, -⟩ := hq; left; omega)
      · rcases ihp _ _ hg with h | h
        · left; omega
        · right; exact h
      · rcases ihr _ _ hg with h | h
        · left; omega
        · right; exact h
  | loop t f p ih =>
      simp only [instr, size] at hg ⊢; split_ifs at hg with h1
      · cases hg; simp at hq; split_ifs at hq
        · obtain ⟨rfl, -⟩ := hq; left; omega
        · obtain ⟨rfl, -⟩ := hq; right; rfl
      · rcases ih _ _ hg with h | h
        · left; omega
        · left; omega
end Code
def runN {α : Type} (f : α → Option α) (a : α) : ℕ → Option α
  | 0 => some a
  | t + 1 => (runN f a t).bind f
theorem runN_add {α : Type} (f : α → Option α) (a : α) (m n : ℕ) :
    runN f a (m + n) = (runN f a m).bind (fun b => runN f b n) := by
  induction n with
  | zero => simp [runN]
  | succ n ih =>
      rw [← Nat.add_assoc]; simp only [runN, ih, Option.bind_assoc]
theorem runN_succ' {α : Type} (f : α → Option α) (a b : α) (n : ℕ) (h : f a = some b) :
    runN f a (n + 1) = runN f b n := by
  rw [Nat.add_comm, runN_add]; simp [runN, h]
def gstep (G : Code) (x : List Bool) (st : ℕ × DC) : Option (ℕ × DC) :=
  match G.instr 0 G.size st.1 with
  | none => none
  | some g => match g (st.2.view x) with
    | none => none
    | some (q, a) => some (q, st.2.act a)
def Placed (G c : Code) (s k : ℕ) : Prop :=
  ∀ n, s ≤ n → n < s + c.size → G.instr 0 G.size n = c.instr s k n
theorem exec_sim {x : List Bool} {c : Code} {d d' : DC} {t : ℕ} (h : Exec x c d d' t)
    (G : Code) (s k : ℕ) (hp : Placed G c s k) :
    runN (gstep G x) (s, d) t = some (k, d') := by
  induction h generalizing s k with
  | act f d =>
      have h0 := hp s le_rfl (by simp only [Code.size]; omega)
      simp only [Code.instr, if_true] at h0
      simp [runN, gstep, h0]
  | @seq p q d d₁ d₂ t₁ t₂ _ _ ih₁ ih₂ =>
      rw [runN_add, ih₁ s (s + p.size) ?_]
      · simpa using ih₂ (s + p.size) k (by
          intro n h1 h2
          rw [hp n (by omega) (by simp only [Code.size]; omega)]
          simp only [Code.instr]; rw [if_neg (by omega)])
      · intro n h1 h2
        rw [hp n h1 (by simp only [Code.size]; omega)]
        simp only [Code.instr]; rw [if_pos h2]
  | @brT t f p q d d' k' ht _ ih =>
      have h0 := hp s le_rfl (by simp only [Code.size]; omega)
      simp only [Code.instr, if_true] at h0
      rw [runN_succ' _ _ (s + 1, d.act (f (d.view x)))]
      · exact ih (s + 1) k (by
          intro n h1 h2
          rw [hp n (by omega) (by simp only [Code.size]; omega)]
          simp only [Code.instr]; rw [if_neg (by omega), if_pos h2])
      · simp [gstep, h0, ht]
  | @brF t f p q d d' k' ht _ ih =>
      have h0 := hp s le_rfl (by simp only [Code.size]; omega)
      simp only [Code.instr, if_true] at h0
      rw [runN_succ' _ _ (s + 1 + p.size, d.act (f (d.view x)))]
      · exact ih (s + 1 + p.size) k (by
          intro n h1 h2
          rw [hp n (by omega) (by simp only [Code.size]; omega)]
          simp only [Code.instr]; rw [if_neg (by omega), if_neg (by omega)])
      · simp [gstep, h0, ht]
  | @loopF t f p d ht =>
      have h0 := hp s le_rfl (by simp only [Code.size]; omega)
      simp only [Code.instr, if_true] at h0
      simp [runN, gstep, h0, ht]
  | @loopT t f p d d₁ d₂ k' m ht _ _ ih₁ ih₂ =>
      have h0 := hp s le_rfl (by simp only [Code.size]; omega)
      simp only [Code.instr, if_true] at h0
      have e : k' + 1 + m = 1 + k' + m := by omega
      rw [e, runN_add, runN_add]
      have h1 : runN (gstep G x) (s, d) 1 = some (s + 1, d.act (f (d.view x))) := by
        simp [runN, gstep, h0, ht]
      rw [h1]; simp only [Option.bind_some]
      rw [ih₁ (s + 1) s (by
          intro n h1 h2
          rw [hp n (by omega) (by simp only [Code.size]; omega)]
          simp only [Code.instr]; rw [if_neg (by omega)])]
      simp only [Option.bind_some]
      exact ih₂ s k hp
theorem placed_self (G : Code) : Placed G G 0 G.size := fun _ _ _ => rfl
def Code.toMachine (G : Code) : Machine where
  numStates := G.size + 1
  start := ⟨0, by omega⟩
  δ q v := match G.instr 0 G.size q.val with
    | none => none
    | some g => (g v).map fun p => (⟨min p.1 G.size, by omega⟩, p.2)
def toPair {G : Code} (cfg : G.toMachine.Config) : ℕ × DC :=
  (cfg.state.val, ⟨cfg.inputIndex, cfg.cleanIndex, cfg.dirtyIndex, cfg.clean, cfg.dirty, cfg.cleanPeak⟩)
theorem toMachine_step (G : Code) (x : List Bool) (cfg : G.toMachine.Config) :
    (G.toMachine.step x cfg).map toPair = gstep G x (toPair cfg) := by
  unfold Machine.step gstep toPair
  have hlt : cfg.state.val < G.size + 1 := cfg.state.isLt
  simp only [Code.toMachine] at *
  rcases hI : G.instr 0 G.size cfg.state.val with _ | g
  · simp [Machine.view, DC.view]
  · simp only
    rcases hg : g (DC.view x ⟨cfg.inputIndex, cfg.cleanIndex, cfg.dirtyIndex, cfg.clean,
      cfg.dirty, cfg.cleanPeak⟩) with _ | ⟨q, a⟩
    · have : g (G.toMachine.view x cfg) = none := hg
      simp [Code.toMachine] at this
      simp [this]
    · have hv : g (G.toMachine.view x cfg) = some (q, a) := hg
      have hq := Code.instr_target G 0 G.size _ g hI _ q a hv
      have hq' : q ≤ G.size := by omega
      simp [Code.toMachine] at hv
      simp [hv, DC.act, min_eq_left hq']
theorem toMachine_configAt (G : Code) (x z : List Bool) (t : ℕ) :
    (G.toMachine.configAt x z t).map toPair = runN (gstep G x) (0, DC.init z) t := by
  induction t with
  | zero => simp [Machine.configAt, runN, toPair, Machine.init, DC.init, Code.toMachine]; rfl
  | succ t ih =>
      simp only [Machine.configAt, runN]
      rcases h : G.toMachine.configAt x z t with _ | cfg
      · rw [h] at ih; simp at ih; rw [← ih]; simp
      · rw [h] at ih; simp at ih; rw [← ih]; simp only [Option.bind_some]
        rw [← toMachine_step]
theorem toMachine_run (G : Code) (x z : List Bool) (d : DC) (t : ℕ)
    (h : Exec x G (DC.init z) d t) :
    ∃ cfg : G.toMachine.Config, G.toMachine.configAt x z t = some cfg ∧
      G.toMachine.step x cfg = none ∧ cfg.dirty = d.dirty ∧
      Machine.cleanSpace cfg = d.space := by
  have h1 := exec_sim h G 0 G.size (placed_self G)
  rw [← toMachine_configAt] at h1
  rcases hc : G.toMachine.configAt x z t with _ | cfg
  · rw [hc] at h1; simp at h1
  · rw [hc] at h1
    simp only [Option.map_some, Option.some.injEq, toPair, Prod.mk.injEq] at h1
    obtain ⟨hs, hd⟩ := h1
    refine ⟨cfg, rfl, ?_, ?_, ?_⟩
    · have := toMachine_step G x cfg
      have hg : gstep G x (toPair cfg) = none := by
        simp [gstep, toPair, hs, Code.instr_ge G 0 G.size G.size (by omega)]
      rw [hg] at this
      simpa using this
    · rw [← hd]
    · rw [← hd]; rfl
end CS494
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494
def cAddr (k j : ℕ) : ℕ := k + 128 + 512 * j
abbrev Wd := Fin 112
structure St where
  w : Wd → ℕ
  ia : ℕ
  da : ℕ
  dirty : List Bool
  stk : List ℕ
def trackBit (W : ℕ) (st : St) (k j : ℕ) : Bool :=
  if k = 0 then decide (j < W)
  else if k = 1 then decide (j = 0)
  else if k = 2 then false
  else if k = 3 then decide (j < st.stk.length)
  else if k < 8 then decide (j < st.stk.length) && (st.stk.getD j 0).testBit (k - 4)
  else if k < 16 then false
  else if h : k < 128 then decide (j < W) && (st.w ⟨k - 16, by omega⟩).testBit j
  else false
def encClean (W : ℕ) (st : St) (a : ℕ) : Bool :=
  if 128 ≤ a ∧ (a - 128) % 512 < 128 then trackBit W st ((a - 128) % 512) ((a - 128) / 512)
  else false
def caCells (k j m : ℕ) : List Bool := natBits 7 k ++ [true, false] ++ natBits m j
def mBound (W S : ℕ) : ℕ := Nat.log 2 (W + S + 2) + 2
def peakBound (W S : ℕ) : ℕ := cAddr 127 (W + S + 2) + 1
structure Rel (W S : ℕ) (st : St) (d : DC) : Prop where
  W_pos : 4 ≤ W
  ok_w : ∀ i, st.w i < 2 ^ W
  ok_ia : st.ia < 2 ^ W
  ok_da : st.da < 2 ^ W
  ok_stk : st.stk.length ≤ S
  ok_frames : ∀ f ∈ st.stk, f < 16
  clean : d.clean = encClean W st
  ca : ∃ m, 1 ≤ m ∧ m ≤ mBound W S ∧ d.cleanIndex = ⟨caCells 0 0 m, 0⟩
  ia : d.inputIndex = ⟨natBits (W + 1) st.ia, 0⟩
  da : d.dirtyIndex = ⟨natBits (W + 1) st.da, 0⟩
  dirty : d.dirty = st.dirty
  peak : d.cleanPeak < peakBound W S
def rdBits (l : List Bool) (a K : ℕ) : ℕ :=
  ∑ j ∈ Finset.range K, (l.getD (a + j) false).toNat * 2 ^ j
def wrBits (l : List Bool) (a K v : ℕ) : List Bool :=
  l.mapIdx (fun p b => if a ≤ p ∧ p < a + K then v.testBit (p - a) else b)
inductive Op where
  | zero (d : Wd)
  | inc (d : Wd)
  | dec (d : Wd)
  | add (d a b : Wd)
  | sub (d a b : Wd)
  | copy (d a : Wd)
  | shl (d a : Wd)
  | shr (d a : Wd)
  | band (d a b : Wd)
  | bor (d a b : Wd)
  | bxor (d a b : Wd)
  | lt (d a b : Wd)
  | eqz (d a : Wd)
  | nez (d a : Wd)
  | setIA (a : Wd)
  | getIA (d : Wd)
  | incIA
  | setDA (a : Wd)
  | getDA (d : Wd)
  | incDA
  | readIn (d : Wd)
  | readD (d : Wd)
  | writeD (a : Wd)
  | push (c : ℕ)
  | pop (d : Wd)
  | loadIn (d : Wd)
  | loadD (d : Wd)
  | storeD (a : Wd)
namespace St
def set (st : St) (d : Wd) (v : ℕ) : St := { st with w := Function.update st.w d v }
end St
def Op.apply (x : List Bool) (W : ℕ) (st : St) : Op → St
  | .zero d => st.set d 0
  | .inc d => st.set d ((st.w d + 1) % 2 ^ W)
  | .dec d => st.set d ((st.w d + (2 ^ W - 1)) % 2 ^ W)
  | .add d a b => st.set d ((st.w a + st.w b) % 2 ^ W)
  | .sub d a b => st.set d ((st.w a + (2 ^ W - st.w b)) % 2 ^ W)
  | .copy d a => st.set d (st.w a)
  | .shl d a => st.set d ((2 * st.w a) % 2 ^ W)
  | .shr d a => st.set d (st.w a / 2)
  | .band d a b => st.set d (st.w a &&& st.w b)
  | .bor d a b => st.set d (st.w a ||| st.w b)
  | .bxor d a b => st.set d (st.w a ^^^ st.w b)
  | .lt d a b => st.set d (if st.w a < st.w b then 1 else 0)
  | .eqz d a => st.set d (if st.w a = 0 then 1 else 0)
  | .nez d a => st.set d (if st.w a = 0 then 0 else 1)
  | .setIA a => { st with ia := st.w a }
  | .getIA d => st.set d st.ia
  | .incIA => { st with ia := (st.ia + 1) % 2 ^ W }
  | .setDA a => { st with da := st.w a }
  | .getDA d => st.set d st.da
  | .incDA => { st with da := (st.da + 1) % 2 ^ W }
  | .readIn d => st.set d (if x.getD st.ia false then 1 else 0)
  | .readD d => st.set d (if st.dirty.getD st.da false then 1 else 0)
  | .writeD a => { st with dirty := st.dirty.set st.da (decide (st.w a % 2 = 1)) }
  | .push c => { st with stk := st.stk ++ [c] }
  | .pop d => { (st.set d (st.stk.getLastD 0)) with stk := st.stk.dropLast }
  | .loadIn d => st.set d (rdBits x st.ia W)
  | .loadD d => st.set d (rdBits st.dirty st.da W)
  | .storeD a => { st with dirty := wrBits st.dirty st.da W (st.w a) }
def Op.Valid (S : ℕ) (st : St) : Op → Prop
  | .push c => c < 16 ∧ st.stk.length < S
  | .pop _ => st.stk ≠ []
  | _ => True
def opCost (W S : ℕ) : ℕ := 5000 * (W + S + 2)
def ctlCost : ℕ := 100
inductive Prog where
  | op (o : Op)
  | seq (p q : Prog)
  | ite (k : Wd) (p q : Prog)
  | loop (k : Wd) (p : Prog)
inductive Run (x : List Bool) (W S : ℕ) : Prog → St → St → ℕ → Prop
  | op {o : Op} {st : St} : o.Valid S st → Run x W S (.op o) st (o.apply x W st) (opCost W S)
  | seq {p q : Prog} {st st₁ st₂ : St} {c₁ c₂ : ℕ} :
      Run x W S p st st₁ c₁ → Run x W S q st₁ st₂ c₂ → Run x W S (.seq p q) st st₂ (c₁ + c₂)
  | iteT {k : Wd} {p q : Prog} {st st' : St} {c : ℕ} :
      st.w k % 2 = 1 → Run x W S p st st' c → Run x W S (.ite k p q) st st' (c + ctlCost)
  | iteF {k : Wd} {p q : Prog} {st st' : St} {c : ℕ} :
      st.w k % 2 = 0 → Run x W S q st st' c → Run x W S (.ite k p q) st st' (c + ctlCost)
  | loopF {k : Wd} {p : Prog} {st : St} :
      st.w k % 2 = 0 → Run x W S (.loop k p) st st ctlCost
  | loopT {k : Wd} {p : Prog} {st st₁ st₂ : St} {c c' : ℕ} :
      st.w k % 2 = 1 → Run x W S p st st₁ c → Run x W S (.loop k p) st₁ st₂ c' →
        Run x W S (.loop k p) st st₂ (c + c' + ctlCost)
def St.init (L : ℕ) (z : List Bool) : St where
  w := fun _ => 0
  ia := L
  da := 0
  dirty := z
  stk := []
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
def Spec (x : List Bool) (W S : ℕ) (P : Prog) (pre : St → Prop) (post : St → St → Prop)
    (cost : St → ℕ) : Prop :=
  ∀ st, pre st → ∃ st' c, Run x W S P st st' c ∧ post st st' ∧ c ≤ cost st
namespace Spec
variable {x : List Bool} {W S : ℕ}
theorem op (o : Op) {pre : St → Prop} (hv : ∀ st, pre st → o.Valid S st) :
    Spec x W S (.op o) pre (fun st st' => st' = o.apply x W st) (fun _ => opCost W S) := by
  intro st h
  exact ⟨_, _, Run.op (hv st h), rfl, le_rfl⟩
theorem conseq {P : Prog} {pre pre' : St → Prop} {post post' : St → St → Prop}
    {cost cost' : St → ℕ} (h : Spec x W S P pre post cost) (hpre : ∀ st, pre' st → pre st)
    (hpost : ∀ st st', pre' st → post st st' → post' st st')
    (hcost : ∀ st, pre' st → cost st ≤ cost' st) : Spec x W S P pre' post' cost' := by
  intro st h'
  obtain ⟨st', c, hr, hp, hc⟩ := h st (hpre st h')
  exact ⟨st', c, hr, hpost st st' h' hp, hc.trans (hcost st h')⟩
theorem seq {P Q : Prog} {pre : St → Prop} {mid post : St → St → Prop} {c1 c2 : St → ℕ}
    (h1 : Spec x W S P pre mid c1)
    (h2 : ∀ st0, pre st0 → Spec x W S Q (mid st0) (fun _ st2 => post st0 st2) (fun _ => c2 st0)) :
    Spec x W S (.seq P Q) pre post (fun st => c1 st + c2 st) := by
  intro st h
  obtain ⟨st1, ca, hr1, hm, hca⟩ := h1 st h
  obtain ⟨st2, cb, hr2, hp, hcb⟩ := h2 st h st1 hm
  exact ⟨st2, ca + cb, Run.seq hr1 hr2, hp, Nat.add_le_add hca hcb⟩
theorem ite {k : Wd} {P Q : Prog} {pre : St → Prop} {post : St → St → Prop} {c : St → ℕ}
    (hP : Spec x W S P (fun st => pre st ∧ st.w k % 2 = 1) post c)
    (hQ : Spec x W S Q (fun st => pre st ∧ st.w k % 2 = 0) post c) :
    Spec x W S (.ite k P Q) pre post (fun st => c st + ctlCost) := by
  intro st h
  rcases Nat.mod_two_eq_zero_or_one (st.w k) with h0 | h1
  · obtain ⟨st', c', hr, hp, hc⟩ := hQ st ⟨h, h0⟩
    exact ⟨st', c' + ctlCost, Run.iteF h0 hr, hp, by simp only; omega⟩
  · obtain ⟨st', c', hr, hp, hc⟩ := hP st ⟨h, h1⟩
    exact ⟨st', c' + ctlCost, Run.iteT h1 hr, hp, by simp only; omega⟩
theorem loop {k : Wd} {P : Prog} {pre : St → Prop} {Inv : St → St → Prop} {μ : St → St → ℕ}
    {cb : St → ℕ} (hinit : ∀ st, pre st → Inv st st)
    (hbody : ∀ st0, pre st0 → Spec x W S P (fun st => Inv st0 st ∧ st.w k % 2 = 1)
      (fun st st' => Inv st0 st' ∧ μ st0 st' < μ st0 st) (fun _ => cb st0)) :
    Spec x W S (.loop k P) pre (fun st0 st' => Inv st0 st' ∧ st'.w k % 2 = 0)
      (fun st0 => (μ st0 st0 + 1) * (cb st0 + ctlCost)) := by
  intro st0 h0
  suffices H : ∀ n, ∀ st, Inv st0 st → μ st0 st ≤ n → ∃ st' c, Run x W S (.loop k P) st st' c ∧
      (Inv st0 st' ∧ st'.w k % 2 = 0) ∧ c ≤ (μ st0 st + 1) * (cb st0 + ctlCost) from
    H _ st0 (hinit st0 h0) le_rfl
  intro n
  induction n with
  | zero =>
    intro st hi hμ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by nlinarith⟩
    · obtain ⟨st1, c1, hr, ⟨_, hlt⟩, _⟩ := hbody st0 h0 st ⟨hi, hb⟩
      omega
  | succ n ih =>
    intro st hi hμ
    rcases Nat.mod_two_eq_zero_or_one (st.w k) with hb | hb
    · exact ⟨st, ctlCost, Run.loopF hb, ⟨hi, hb⟩, by nlinarith⟩
    · obtain ⟨st1, c1, hr, ⟨hi1, hlt⟩, hc1⟩ := hbody st0 h0 st ⟨hi, hb⟩
      obtain ⟨st2, c2, hr2, hp2, hc2⟩ := ih st1 hi1 (by omega)
      refine ⟨st2, c1 + c2 + ctlCost, Run.loopT hb hr hr2, hp2, ?_⟩
      have : (μ st0 st1 + 1) * (cb st0 + ctlCost) ≤ μ st0 st * (cb st0 + ctlCost) :=
        Nat.mul_le_mul_right _ (by omega)
      nlinarith
end Spec
end CS494S
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def addrL (l : List Bool) : ℕ := l.foldr (fun b acc => b.toNat + 2 * acc) 0
@[simp] theorem addrL_nil : addrL [] = 0 := rfl
@[simp] theorem addrL_cons (b : Bool) (l : List Bool) : addrL (b :: l) = b.toNat + 2 * addrL l := rfl
theorem addrL_append (l₁ l₂ : List Bool) : addrL (l₁ ++ l₂) = addrL l₁ + 2 ^ l₁.length * addrL l₂ := by
  induction l₁ with
  | nil => simp
  | cons b l ih => simp [ih, pow_succ]; ring
theorem addrL_lt (l : List Bool) : addrL l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [pow_succ] <;> omega
theorem address_eq (t : IndexTape) : t.address = addrL t.cells := rfl
theorem natBits_zero (v : ℕ) : natBits 0 v = [] := rfl
theorem natBits_succ (w v : ℕ) : natBits (w + 1) v = v.testBit 0 :: natBits w (v / 2) := by
  unfold natBits
  rw [List.range_succ_eq_map]
  simp [Nat.testBit_add_one]
@[simp] theorem natBits_length (w v : ℕ) : (natBits w v).length = w := by simp [natBits]
theorem testBit_zero_toNat (v : ℕ) : (v.testBit 0).toNat = v % 2 := by
  rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [Nat.testBit_zero, h]
theorem addrL_natBits (w v : ℕ) : addrL (natBits w v) = v % 2 ^ w := by
  induction w generalizing v with
  | zero => simp [natBits_zero, Nat.mod_one]
  | succ w ih =>
    rw [natBits_succ, addrL_cons, ih, testBit_zero_toNat, pow_succ', Nat.mod_mul]
theorem natBits_getD (w v i : ℕ) : (natBits w v).getD i false = (decide (i < w) && v.testBit i) := by
  unfold natBits
  by_cases h : i < w
  · simp [h]
  · simp [h, List.getD_eq_getElem?_getD]
theorem natBits_ext {w : ℕ} {l : List Bool} (hl : l.length = w) {v : ℕ}
    (h : ∀ i, i < w → l.getD i false = v.testBit i) : l = natBits w v := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  have := h i (by omega)
  rw [List.getD_eq_getElem _ _ h1] at this
  simp [natBits, this]
theorem natBits_append_false (m v : ℕ) (hv : v < 2 ^ m) : natBits m v ++ [false] = natBits (m + 1) v := by
  apply natBits_ext (by simp)
  intro i hi
  by_cases h : i < m
  · rw [List.getD_append _ _ _ _ (by simpa using h), natBits_getD]; simp [h]
  · have hi' : i = m := by omega
    subst hi'
    rw [List.getD_append_right _ _ _ _ (by simp)]
    simp [Nat.testBit_lt_two_pow hv]
theorem set_getD_self (l : List Bool) (i : ℕ) : l.set i (l.getD i false) = l := by
  by_cases h : i < l.length
  · rw [List.getD_eq_getElem _ _ h]; simp
  · exact List.set_eq_of_length_le (by omega)
end CS494S.XC
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def incL : List Bool → List Bool
  | [] => [true]
  | true :: r => false :: incL r
  | false :: r => true :: r
def decL : List Bool → List Bool
  | [] => []
  | false :: r => true :: decL r
  | true :: r => false :: r
theorem addrL_incL (l : List Bool) : addrL (incL l) = addrL l + 1 := by
  induction l with
  | nil => simp [incL]
  | cons b r ih => cases b <;> simp [incL, ih] <;> ring
theorem incL_natBits (m v : ℕ) (hv : v < 2 ^ m) :
    ∃ m', (m' = m ∨ (m' = m + 1 ∧ 2 ^ m = v + 1)) ∧ v + 1 < 2 ^ m' ∧
      incL (natBits m v) = natBits m' (v + 1) := by
  induction m generalizing v with
  | zero =>
    have : v = 0 := by simpa using hv
    subst this
    exact ⟨1, Or.inr ⟨rfl, rfl⟩, by norm_num, rfl⟩
  | succ m ih =>
    rw [natBits_succ]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · have hb : v.testBit 0 = false := by simp [Nat.testBit_zero, h]
      rw [hb]
      refine ⟨m + 1, Or.inl rfl, by omega, ?_⟩
      rw [natBits_succ]
      have h1 : (v + 1).testBit 0 = true := by simp [Nat.testBit_zero]; omega
      have h2 : (v + 1) / 2 = v / 2 := by omega
      simp [incL, h1, h2]
    · have hb : v.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [hb]
      obtain ⟨m', hm', hlt, he⟩ := ih (v / 2) (by rw [pow_succ] at hv; omega)
      refine ⟨m' + 1, ?_, ?_, ?_⟩
      · rcases hm' with h' | ⟨h', h''⟩
        · left; omega
        · right; refine ⟨by omega, ?_⟩; rw [pow_succ]; omega
      · rw [pow_succ]; omega
      · rw [natBits_succ]
        have h1 : (v + 1).testBit 0 = false := by simp [Nat.testBit_zero]; omega
        have h2 : (v + 1) / 2 = v / 2 + 1 := by omega
        simp [incL, h1, h2, he]
theorem decL_natBits (m v : ℕ) (hv : v < 2 ^ m) (h0 : 0 < v) :
    decL (natBits m v) = natBits m (v - 1) := by
  induction m generalizing v with
  | zero => simp at hv; omega
  | succ m ih =>
    rw [natBits_succ, natBits_succ]
    rcases Nat.mod_two_eq_zero_or_one v with h | h
    · have hb : v.testBit 0 = false := by simp [Nat.testBit_zero, h]
      have h1 : (v - 1).testBit 0 = true := by simp [Nat.testBit_zero]; omega
      have h2 : (v - 1) / 2 = v / 2 - 1 := by omega
      rw [hb, h1, h2]
      simp only [decL]
      rw [ih (v / 2) (by rw [pow_succ] at hv; omega) (by omega)]
    · have hb : v.testBit 0 = true := by simp [Nat.testBit_zero, h]
      have h1 : (v - 1).testBit 0 = false := by simp [Nat.testBit_zero]; omega
      have h2 : (v - 1) / 2 = v / 2 := by omega
      rw [hb, h1, h2]
      simp [decL]
def tupd (t : IndexTape) (o : Option Bool) (mv : Move) : IndexTape := t.update (o.getD t.read) mv
theorem set_getElem?_self (l : List Bool) (i : ℕ) : l.set i (l[i]?.getD false) = l := by
  have := set_getD_self l i; rwa [List.getD_eq_getElem?_getD] at this
@[simp] theorem tupd_none_stay (t : IndexTape) : tupd t none .stay = t := by
  cases t
  simp [tupd, IndexTape.update, IndexTape.read, set_getElem?_self]
def mkAct (v : View) (ii ci di : Option Bool × Move) (cw dw : Option Bool) : Action where
  inputIndex := (ii.1.getD v.inputIndexBit, ii.2)
  cleanIndex := (ci.1.getD v.cleanIndexBit, ci.2)
  dirtyIndex := (di.1.getD v.dirtyIndexBit, di.2)
  cleanWrite := cw.getD v.cleanBit
  dirtyWrite := dw.getD v.dirtyBit
abbrev nS : Option Bool × Move := (none, .stay)
theorem act_mk (x : List Bool) (d : DC) (ii ci di : Option Bool × Move) (cw dw : Option Bool) :
    d.act (mkAct (d.view x) ii ci di cw dw) =
      { inputIndex := tupd d.inputIndex ii.1 ii.2
        cleanIndex := tupd d.cleanIndex ci.1 ci.2
        dirtyIndex := tupd d.dirtyIndex di.1 di.2
        clean := cw.elim d.clean (fun b => Function.update d.clean d.cleanIndex.address b)
        dirty := dw.elim d.dirty (fun b => d.dirty.set d.dirtyIndex.address b)
        cleanPeak := max d.cleanPeak ((tupd d.cleanIndex ci.1 ci.2).address + 1) } := by
  cases cw <;> cases dw <;>
    simp [DC.act, mkAct, DC.view, tupd, IndexTape.read, set_getElem?_self]
def Hoare (x : List Bool) (c : Code) (P Q : DC → Prop) (n : ℕ) : Prop :=
  ∀ d, P d → ∃ d' t, Exec x c d d' t ∧ Q d' ∧ t ≤ n
theorem Hoare.seq {x : List Bool} {p q : Code} {P Q R : DC → Prop} {n₁ n₂ : ℕ}
    (h₁ : Hoare x p P Q n₁) (h₂ : Hoare x q Q R n₂) : Hoare x (.seq p q) P R (n₁ + n₂) := by
  intro d hd
  obtain ⟨d₁, t₁, e₁, q₁, l₁⟩ := h₁ d hd
  obtain ⟨d₂, t₂, e₂, q₂, l₂⟩ := h₂ d₁ q₁
  exact ⟨d₂, t₁ + t₂, .seq e₁ e₂, q₂, by omega⟩
theorem Hoare.mono {x : List Bool} {c : Code} {P P' Q Q' : DC → Prop} {n n' : ℕ}
    (h : Hoare x c P Q n) (hP : ∀ d, P' d → P d) (hQ : ∀ d, Q d → Q' d) (hn : n ≤ n') :
    Hoare x c P' Q' n' := by
  intro d hd
  obtain ⟨d', t, e, q, l⟩ := h d (hP d hd)
  exact ⟨d', t, e, hQ d' q, by omega⟩
theorem Hoare.act {x : List Bool} {f : View → Action} {P Q : DC → Prop}
    (h : ∀ d, P d → Q (d.act (f (d.view x)))) : Hoare x (.act f) P Q 1 :=
  fun d hd => ⟨_, 1, .act f d, h d hd, le_rfl⟩
theorem Hoare.br {x : List Bool} {t : View → Bool} {f : View → Action} {p q : Code}
    {P Q : DC → Prop} {n : ℕ}
    (hp : Hoare x p (fun d' => ∃ d, P d ∧ t (d.view x) = true ∧ d' = d.act (f (d.view x))) Q n)
    (hq : Hoare x q (fun d' => ∃ d, P d ∧ t (d.view x) = false ∧ d' = d.act (f (d.view x))) Q n) :
    Hoare x (.br t f p q) P Q (n + 1) := by
  intro d hd
  cases ht : t (d.view x)
  · obtain ⟨d', k, e, hq', l⟩ := hq _ ⟨d, hd, ht, rfl⟩
    exact ⟨d', k + 1, .brF ht e, hq', by omega⟩
  · obtain ⟨d', k, e, hq', l⟩ := hp _ ⟨d, hd, ht, rfl⟩
    exact ⟨d', k + 1, .brT ht e, hq', by omega⟩
theorem Hoare.loop {x : List Bool} {t : View → Bool} {f : View → Action} {p : Code}
    (I : ℕ → DC → Prop) (Q : DC → Prop) (n : ℕ)
    (h0 : ∀ d, I 0 d → t (d.view x) = false ∧ Q (d.act (f (d.view x))))
    (hs : ∀ i, Hoare x p (fun d' => ∃ d, I (i + 1) d ∧ d' = d.act (f (d.view x))) (I i) n)
    (ht : ∀ i d, I (i + 1) d → t (d.view x) = true) :
    ∀ i, Hoare x (.loop t f p) (I i) Q (i * (n + 1) + 1) := by
  intro i
  induction i with
  | zero =>
    intro d hd
    obtain ⟨h1, h2⟩ := h0 d hd
    exact ⟨_, 1, .loopF h1, h2, by omega⟩
  | succ i ih =>
    intro d hd
    obtain ⟨d₁, k, e₁, q₁, l₁⟩ := hs i _ ⟨d, hd, rfl⟩
    obtain ⟨d₂, m, e₂, q₂, l₂⟩ := ih d₁ q₁
    refine ⟨d₂, k + 1 + m, .loopT (ht i d hd) e₁ e₂, q₂, ?_⟩
    have : (i + 1) * (n + 1) + 1 = (n + 1) + (i * (n + 1) + 1) := by ring
    omega
theorem Hoare.loopB {x : List Bool} {t : View → Bool} {f : View → Action} {p : Code}
    (I : ℕ → DC → Prop) (Q : DC → Prop) (c B : ℕ → ℕ) (n : ℕ)
    (h0 : ∀ d, I 0 d → t (d.view x) = false ∧ Q (d.act (f (d.view x))))
    (hs : ∀ i, i < n → Hoare x p (fun d' => ∃ d, I (i + 1) d ∧ d' = d.act (f (d.view x))) (I i) (c i))
    (ht : ∀ i d, i < n → I (i + 1) d → t (d.view x) = true)
    (hB0 : 1 ≤ B 0) (hBs : ∀ i, i < n → c i + 1 + B i ≤ B (i + 1)) :
    ∀ i, i ≤ n → Hoare x (.loop t f p) (I i) Q (B i) := by
  intro i
  induction i with
  | zero =>
    intro _ d hd
    obtain ⟨h1, h2⟩ := h0 d hd
    exact ⟨_, 1, .loopF h1, h2, hB0⟩
  | succ i ih =>
    intro hi d hd
    obtain ⟨d₁, k, e₁, q₁, l₁⟩ := hs i (by omega) _ ⟨d, hd, rfl⟩
    obtain ⟨d₂, m, e₂, q₂, l₂⟩ := ih (by omega) d₁ q₁
    refine ⟨d₂, k + 1 + m, .loopT (ht i d (by omega) hd) e₁ e₂, q₂, ?_⟩
    have := hBs i (by omega)
    omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def caAct (o : Option Bool) (mv : Move) : View → Action := fun v => mkAct v nS (o, mv) nS none none
def caStep (o : Option Bool) (mv : Move) : Code := .act (caAct o mv)
def keepC : Code := caStep none .stay
def reps : ℕ → Code → Code
  | 0, c => c
  | n + 1, c => .seq c (reps n c)
structure CAState (d₀ : DC) (ci : IndexTape) (B : ℕ) (d : DC) : Prop where
  ii : d.inputIndex = d₀.inputIndex
  di : d.dirtyIndex = d₀.dirtyIndex
  cl : d.clean = d₀.clean
  dy : d.dirty = d₀.dirty
  ci : d.cleanIndex = ci
  pk : d.cleanPeak ≤ B
theorem ca_act_state {x : List Bool} {d₀ : DC} {ci : IndexTape} {B : ℕ} {d : DC}
    (h : CAState d₀ ci B d) (o : Option Bool) (mv : Move)
    (hB : addrL (tupd ci o mv).cells + 1 ≤ B) :
    CAState d₀ (tupd ci o mv) B (d.act (caAct o mv (d.view x))) := by
  have e := act_mk x d nS (o, mv) nS none none
  simp only [caAct]
  rw [e]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [h.ii, h.di, h.cl, h.dy, h.ci]
  exact ⟨h.pk, by rw [address_eq]; omega⟩
theorem ca_view {x : List Bool} {d₀ : DC} {ci : IndexTape} {B : ℕ} {d : DC}
    (h : CAState d₀ ci B d) : (d.view x).cleanIndexBit = ci.read := by
  simp [DC.view, h.ci]
theorem tupd_right (cells : List Bool) (h : ℕ) (o : Option Bool) (hl : h + 1 < cells.length) :
    tupd ⟨cells, h⟩ o .right = ⟨cells.set h (o.getD (cells.getD h false)), h + 1⟩ := by
  simp only [tupd, IndexTape.update, IndexTape.read, List.length_set]
  rw [if_neg (by omega)]
theorem tupd_right_end (cells : List Bool) (h : ℕ) (o : Option Bool) (hl : h + 1 = cells.length) :
    tupd ⟨cells, h⟩ o .right = ⟨cells.set h (o.getD (cells.getD h false)) ++ [false], h + 1⟩ := by
  simp only [tupd, IndexTape.update, IndexTape.read, List.length_set]
  rw [if_pos (by omega)]
theorem tupd_left (cells : List Bool) (h : ℕ) (o : Option Bool) :
    tupd ⟨cells, h⟩ o .left = ⟨cells.set h (o.getD (cells.getD h false)), h - 1⟩ := rfl
theorem tupd_stay (cells : List Bool) (h : ℕ) (o : Option Bool) :
    tupd ⟨cells, h⟩ o .stay = ⟨cells.set h (o.getD (cells.getD h false)), h⟩ := rfl
theorem set_getD_self' (l : List Bool) (i : ℕ) (o : Option Bool) (ho : o = none) :
    l.set i (o.getD (l.getD i false)) = l := by subst ho; simpa using set_getD_self l i
theorem set_mid (pre r : List Bool) (b c : Bool) : (pre ++ b :: r).set pre.length c = pre ++ c :: r := by
  simp [List.set_append]
theorem getD_mid (pre r : List Bool) (b : Bool) : (pre ++ b :: r).getD pre.length false = b := by
  rw [List.getD_append_right _ _ _ _ le_rfl]; simp
theorem rights_spec (x : List Bool) (d₀ : DC) (cells : List Bool) (B n : ℕ) :
    ∀ h, h + n + 1 < cells.length → addrL cells + 1 ≤ B →
    Hoare x (reps n (caStep none .right)) (CAState d₀ ⟨cells, h⟩ B)
      (CAState d₀ ⟨cells, h + n + 1⟩ B) (n + 1) := by
  induction n with
  | zero =>
    intro h hl hB
    refine Hoare.act fun d hd => ?_
    have := ca_act_state (x := x) hd none .right (by rw [tupd_right _ _ _ (by omega)]; simpa [set_getElem?_self])
    rwa [tupd_right _ _ _ (by omega), set_getD_self' _ _ _ rfl] at this
  | succ n ih =>
    intro h hl hB
    have h1 : Hoare x (caStep none .right) (CAState d₀ ⟨cells, h⟩ B) (CAState d₀ ⟨cells, h + 1⟩ B) 1 := by
      refine Hoare.act fun d hd => ?_
      have := ca_act_state (x := x) hd none .right (by rw [tupd_right _ _ _ (by omega)]; simpa [set_getElem?_self])
      rwa [tupd_right _ _ _ (by omega), set_getD_self' _ _ _ rfl] at this
    have := Hoare.seq h1 (ih (h + 1) (by omega) hB)
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
    have e : h + 1 + n + 1 = h + (n + 1) + 1 := by omega
    rwa [e] at hd
theorem lefts_spec (x : List Bool) (d₀ : DC) (cells : List Bool) (B n : ℕ) :
    ∀ h, addrL cells + 1 ≤ B →
    Hoare x (reps n (caStep none .left)) (CAState d₀ ⟨cells, h⟩ B)
      (CAState d₀ ⟨cells, h - (n + 1)⟩ B) (n + 1) := by
  induction n with
  | zero =>
    intro h hB
    refine Hoare.act fun d hd => ?_
    have := ca_act_state (x := x) hd none .left (by rw [tupd_left]; simpa [set_getElem?_self])
    rwa [tupd_left, set_getD_self' _ _ _ rfl] at this
  | succ n ih =>
    intro h hB
    have h1 : Hoare x (caStep none .left) (CAState d₀ ⟨cells, h⟩ B) (CAState d₀ ⟨cells, h - 1⟩ B) 1 := by
      refine Hoare.act fun d hd => ?_
      have := ca_act_state (x := x) hd none .left (by rw [tupd_left]; simpa [set_getElem?_self])
      rwa [tupd_left, set_getD_self' _ _ _ rfl] at this
    have := Hoare.seq h1 (ih (h - 1) hB)
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
    have e : h - 1 - (n + 1) = h - (n + 1 + 1) := by omega
    rwa [e] at hd
def wrs : List Bool → Code
  | [] => keepC
  | [b] => caStep (some b) .right
  | b :: c :: bs => .seq (caStep (some b) .right) (wrs (c :: bs))
theorem wrs_spec (x : List Bool) (d₀ : DC) (rest : List Bool) (B : ℕ) (hr : rest ≠ []) :
    ∀ (bs pre old : List Bool), bs ≠ [] → old.length = bs.length →
    (∀ u : List Bool, u.length = bs.length → addrL (pre ++ u ++ rest) + 1 ≤ B) →
    Hoare x (wrs bs) (CAState d₀ ⟨pre ++ old ++ rest, pre.length⟩ B)
      (CAState d₀ ⟨pre ++ bs ++ rest, pre.length + bs.length⟩ B) bs.length := by
  intro bs
  induction bs with
  | nil => intro _ _ h; exact absurd rfl h
  | cons b bs ih =>
    intro pre old _ hlen hB
    obtain ⟨o, old', rfl⟩ : ∃ o old', old = o :: old' := by
      cases old with
      | nil => simp at hlen
      | cons o old' => exact ⟨o, old', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hlen1 : pre.length + 1 < (pre ++ (o :: old') ++ rest).length := by
      have : rest.length ≠ 0 := by simpa using hr
      simp; omega
    have step : Hoare x (caStep (some b) .right) (CAState d₀ ⟨pre ++ (o :: old') ++ rest, pre.length⟩ B)
        (CAState d₀ ⟨(pre ++ [b]) ++ old' ++ rest, (pre ++ [b]).length⟩ B) 1 := by
      refine Hoare.act fun d hd => ?_
      have e : tupd ⟨pre ++ (o :: old') ++ rest, pre.length⟩ (some b) .right =
          ⟨(pre ++ [b]) ++ old' ++ rest, (pre ++ [b]).length⟩ := by
        rw [tupd_right _ _ _ hlen1]
        simp
      have := ca_act_state (x := x) hd (some b) .right (by
        rw [e]; have := hB (b :: old') (by simp [hlen]); simpa using this)
      rwa [e] at this
    cases bs with
    | nil =>
      have : old' = [] := List.eq_nil_of_length_eq_zero hlen
      subst this
      refine step.mono (fun _ h => h) (fun d hd => ?_) (by simp)
      simpa using hd
    | cons c bs' =>
      have := Hoare.seq step (ih (pre ++ [b]) old' (by simp) hlen (fun u hu => by
        have := hB (b :: u) (by simp [hu]); simpa using this))
      refine this.mono (fun _ h => h) (fun d hd => ?_) (by simp; omega)
      simpa [Nat.add_assoc, Nat.add_comm 1] using hd
theorem Hoare.loop_step {x : List Bool} {t : View → Bool} {f : View → Action} {p : Code}
    {P Q R : DC → Prop} {n m : ℕ} (ht : ∀ d, P d → t (d.view x) = true)
    (hp : Hoare x p (fun d' => ∃ d, P d ∧ d' = d.act (f (d.view x))) Q n)
    (hl : Hoare x (.loop t f p) Q R m) : Hoare x (.loop t f p) P R (n + 1 + m) := by
  intro d hd
  obtain ⟨d₁, k, e₁, q₁, l₁⟩ := hp _ ⟨d, hd, rfl⟩
  obtain ⟨d₂, k', e₂, q₂, l₂⟩ := hl d₁ q₁
  exact ⟨d₂, k + 1 + k', .loopT (ht d hd) e₁ e₂, q₂, by omega⟩
theorem Hoare.loop_exit {x : List Bool} {t : View → Bool} {f : View → Action} {p : Code}
    {P R : DC → Prop} (h : ∀ d, P d → t (d.view x) = false ∧ R (d.act (f (d.view x)))) :
    Hoare x (.loop t f p) P R 1 := by
  intro d hd
  obtain ⟨h1, h2⟩ := h d hd
  exact ⟨_, 1, .loopF h1, h2, le_rfl⟩
theorem keep_spec (x : List Bool) (d₀ : DC) (ci : IndexTape) (B : ℕ) (hB : addrL ci.cells + 1 ≤ B) :
    Hoare x keepC (CAState d₀ ci B) (CAState d₀ ci B) 1 := by
  refine Hoare.act fun d hd => ?_
  have := ca_act_state (x := x) hd none .stay (by simpa using hB)
  simpa using this
theorem read_mk (cells : List Bool) (h : ℕ) : IndexTape.read ⟨cells, h⟩ = cells.getD h false := rfl
def lead : List Bool → ℕ
  | true :: r => lead r + 1
  | _ => 0
def carryLoop : Code :=
  .loop (fun v => v.cleanIndexBit)
    (fun v => if v.cleanIndexBit then caAct (some false) .right v else caAct (some true) .left v) keepC
theorem carry_false (x : List Bool) (d₀ : DC) (B : ℕ) (pre r : List Bool)
    (hB : addrL (pre ++ true :: r) + 1 ≤ B) :
    Hoare x carryLoop (CAState d₀ ⟨pre ++ false :: r, pre.length⟩ B)
      (CAState d₀ ⟨pre ++ true :: r, pre.length - 1⟩ B) 1 := by
  refine Hoare.loop_exit fun d hd => ?_
  have hv : (d.view x).cleanIndexBit = false := by rw [ca_view hd, read_mk, getD_mid]
  refine ⟨hv, ?_⟩
  simp only [hv]
  have e : tupd ⟨pre ++ false :: r, pre.length⟩ (some true) .left = ⟨pre ++ true :: r, pre.length - 1⟩ := by
    rw [tupd_left]; simp [set_mid]
  have := ca_act_state (x := x) hd (some true) .left (by rw [e]; exact hB)
  rwa [e] at this
theorem addrL_append_mono (A u v R : List Bool) (hl : u.length = v.length) (h : addrL u ≤ addrL v) :
    addrL (A ++ u ++ R) ≤ addrL (A ++ v ++ R) := by
  simp only [addrL_append, List.length_append, hl]
  have := Nat.mul_le_mul_left (2 ^ A.length) h
  nlinarith [Nat.zero_le (2 ^ A.length * 2 ^ v.length * addrL R)]
theorem carry_spec (x : List Bool) (d₀ : DC) (B : ℕ) (l : List Bool) :
    ∀ pre : List Bool, l ≠ [] →
    addrL pre + 2 ^ pre.length * addrL (incL l) + 1 ≤ B →
    Hoare x carryLoop (CAState d₀ ⟨pre ++ l, pre.length⟩ B)
      (CAState d₀ ⟨pre ++ incL l, pre.length + lead l - 1⟩ B) (2 * lead l + 1) := by
  induction l with
  | nil => intro _ h; exact absurd rfl h
  | cons b r ih =>
    intro pre _ hB
    cases b with
    | false =>
      have := carry_false x d₀ B pre r (by rw [addrL_append]; simpa [incL] using hB)
      refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
      simpa [incL, lead] using hd
    | true =>
      have hv : ∀ d, CAState d₀ ⟨pre ++ true :: r, pre.length⟩ B d → (d.view x).cleanIndexBit = true :=
        fun d hd => by rw [ca_view hd, read_mk, getD_mid]
      have hB1 : addrL (pre ++ false :: r) + 1 ≤ B := by
        rw [addrL_append]; simp only [incL, addrL_cons, addrL_incL] at hB
        simp only [addrL_cons, Bool.toNat_false]
        nlinarith [Nat.zero_le (2 ^ pre.length)]
      rcases eq_or_ne r [] with hr | hr
      · subst hr
        have e : tupd ⟨pre ++ [true], pre.length⟩ (some false) .right = ⟨(pre ++ [false]) ++ [false], (pre ++ [false]).length⟩ := by
          rw [tupd_right_end _ _ _ (by simp)]; simp
        have hB2 : addrL ((pre ++ [false]) ++ [false]) + 1 ≤ B := by
          have := hB1; simp [addrL_append] at this ⊢; omega
        have step : Hoare x keepC (fun d' => ∃ d, CAState d₀ ⟨pre ++ [true], pre.length⟩ B d ∧
            d' = d.act ((fun v => if v.cleanIndexBit then caAct (some false) .right v else caAct (some true) .left v) (d.view x)))
            (CAState d₀ ⟨(pre ++ [false]) ++ [false], (pre ++ [false]).length⟩ B) 1 := by
          refine (keep_spec x d₀ _ B hB2).mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
          subst hd'
          have h1 := hv d hd
          simp only [h1, if_true]
          have := ca_act_state (x := x) hd (some false) .right (by rw [e]; exact hB2)
          rwa [e] at this
        have rest := carry_false x d₀ B (pre ++ [false]) [] (by
          simp only [incL, addrL_cons, addrL_incL, addrL_nil] at hB
          simp [addrL_append, pow_succ] at hB ⊢; nlinarith)
        have := Hoare.loop_step (fun d hd => hv d hd) step rest
        refine this.mono (fun _ h => h) (fun d hd => ?_) (by simp [lead])
        simpa [incL, lead] using hd
      · have hlen : pre.length + 1 < (pre ++ true :: r).length := by
          have : r.length ≠ 0 := by simpa using hr
          simp; omega
        have e : tupd ⟨pre ++ true :: r, pre.length⟩ (some false) .right = ⟨(pre ++ [false]) ++ r, (pre ++ [false]).length⟩ := by
          rw [tupd_right _ _ _ hlen]; simp
        have hB1' : addrL ((pre ++ [false]) ++ r) + 1 ≤ B := by simpa using hB1
        have step : Hoare x keepC (fun d' => ∃ d, CAState d₀ ⟨pre ++ true :: r, pre.length⟩ B d ∧
            d' = d.act ((fun v => if v.cleanIndexBit then caAct (some false) .right v else caAct (some true) .left v) (d.view x)))
            (CAState d₀ ⟨(pre ++ [false]) ++ r, (pre ++ [false]).length⟩ B) 1 := by
          refine (keep_spec x d₀ _ B hB1').mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
          subst hd'
          have h1 := hv d hd
          simp only [h1, if_true]
          have := ca_act_state (x := x) hd (some false) .right (by rw [e]; exact hB1')
          rwa [e] at this
        have rest := ih (pre ++ [false]) hr (by
          simp only [incL, addrL_cons, addrL_incL] at hB
          simp only [addrL_append, List.length_append, List.length_singleton, addrL_cons, addrL_nil,
            addrL_incL, pow_succ] at hB ⊢
          simp at hB ⊢; nlinarith)
        have := Hoare.loop_step (fun d hd => hv d hd) step rest
        refine this.mono (fun _ h => h) (fun d hd => ?_) (by simp [lead]; omega)
        have e2 : (pre ++ [false]).length + lead r - 1 = pre.length + lead (true :: r) - 1 := by
          simp [lead]
        rw [e2] at hd
        simpa [incL] using hd
def backLoop : Code :=
  .loop (fun v => !v.cleanIndexBit)
    (fun v => if v.cleanIndexBit then caAct none .stay v else caAct none .left v) keepC
theorem back_spec (x : List Bool) (d₀ : DC) (B : ℕ) (cells : List Bool) (p : ℕ)
    (hp : cells.getD p false = true) (hB : addrL cells + 1 ≤ B) :
    ∀ n, (∀ i, p < i → i ≤ p + n → cells.getD i false = false) →
    Hoare x backLoop (CAState d₀ ⟨cells, p + n⟩ B) (CAState d₀ ⟨cells, p⟩ B) (2 * n + 1) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine Hoare.loop_exit fun d hd => ?_
    have hv : (d.view x).cleanIndexBit = true := by rw [ca_view hd, read_mk]; simpa using hp
    refine ⟨by simp [hv], ?_⟩
    simp only [hv, if_true]
    have := ca_act_state (x := x) hd none .stay (by rw [tupd_stay, set_getD_self' _ _ _ rfl]; exact hB)
    rwa [tupd_stay, set_getD_self' _ _ _ rfl] at this
  | succ n ih =>
    intro hz
    have hv : ∀ d, CAState d₀ ⟨cells, p + (n + 1)⟩ B d → (d.view x).cleanIndexBit = false :=
      fun d hd => by rw [ca_view hd, read_mk]; exact hz _ (by omega) le_rfl
    have step : Hoare x keepC (fun d' => ∃ d, CAState d₀ ⟨cells, p + (n + 1)⟩ B d ∧
        d' = d.act ((fun v => if v.cleanIndexBit then caAct none .stay v else caAct none .left v) (d.view x)))
        (CAState d₀ ⟨cells, p + n⟩ B) 1 := by
      refine (keep_spec x d₀ _ B hB).mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
      subst hd'
      have h1 := hv d hd
      simp only [h1]
      have := ca_act_state (x := x) hd none .left (by rw [tupd_left, set_getD_self' _ _ _ rfl]; exact hB)
      rw [tupd_left, set_getD_self' _ _ _ rfl] at this
      simpa using this
    have := Hoare.loop_step (fun d hd => by simp [hv d hd]) step (ih fun i h1 h2 => hz i h1 (by omega))
    exact this.mono (fun _ h => h) (fun _ h => h) (by omega)
def decWalk : Code :=
  .loop (fun v => !v.cleanIndexBit)
    (fun v => if v.cleanIndexBit then caAct (some false) .left v else caAct none .right v) keepC
theorem decWalk_spec (x : List Bool) (d₀ : DC) (B : ℕ) (r : List Bool) :
    ∀ q (pre : List Bool), pre ≠ [] →
    addrL (pre ++ List.replicate q false ++ true :: r) + 1 ≤ B →
    Hoare x decWalk (CAState d₀ ⟨pre ++ List.replicate q false ++ true :: r, pre.length⟩ B)
      (CAState d₀ ⟨pre ++ List.replicate q false ++ false :: r, pre.length + q - 1⟩ B) (2 * q + 1) := by
  intro q
  induction q with
  | zero =>
    intro pre hpre hB
    simp only [List.replicate_zero, List.append_nil] at hB ⊢
    refine Hoare.loop_exit fun d hd => ?_
    have hv : (d.view x).cleanIndexBit = true := by rw [ca_view hd, read_mk, getD_mid]
    refine ⟨by simp [hv], ?_⟩
    simp only [hv, if_true]
    have e : tupd ⟨pre ++ true :: r, pre.length⟩ (some false) .left = ⟨pre ++ false :: r, pre.length - 1⟩ := by
      rw [tupd_left]; simp
    have hB' : addrL (pre ++ false :: r) + 1 ≤ B := by
      simp [addrL_append] at hB ⊢; nlinarith [Nat.zero_le (2 ^ pre.length)]
    have := ca_act_state (x := x) hd (some false) .left (by rw [e]; exact hB')
    rwa [e] at this
  | succ q ih =>
    intro pre hpre hB
    have eq1 : pre ++ List.replicate (q + 1) false ++ true :: r =
        (pre ++ [false]) ++ List.replicate q false ++ true :: r := by simp [List.replicate_succ]
    have eq2 : pre ++ List.replicate (q + 1) false ++ false :: r =
        (pre ++ [false]) ++ List.replicate q false ++ false :: r := by simp [List.replicate_succ]
    rw [eq1] at hB ⊢; rw [eq2]
    have hv : ∀ d, CAState d₀ ⟨(pre ++ [false]) ++ List.replicate q false ++ true :: r, pre.length⟩ B d →
        (d.view x).cleanIndexBit = false := fun d hd => by
      rw [ca_view hd, read_mk]; simp [List.getD_append_right]
    have hlen : pre.length + 1 < ((pre ++ [false]) ++ List.replicate q false ++ true :: r).length := by
      simp
    have e : tupd ⟨(pre ++ [false]) ++ List.replicate q false ++ true :: r, pre.length⟩ none .right =
        ⟨(pre ++ [false]) ++ List.replicate q false ++ true :: r, (pre ++ [false]).length⟩ := by
      rw [tupd_right _ _ _ hlen, set_getD_self' _ _ _ rfl]; simp
    have step : Hoare x keepC (fun d' => ∃ d, CAState d₀ ⟨(pre ++ [false]) ++ List.replicate q false ++ true :: r, pre.length⟩ B d ∧
        d' = d.act ((fun v => if v.cleanIndexBit then caAct (some false) .left v else caAct none .right v) (d.view x)))
        (CAState d₀ ⟨(pre ++ [false]) ++ List.replicate q false ++ true :: r, (pre ++ [false]).length⟩ B) 1 := by
      refine (keep_spec x d₀ _ B hB).mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
      subst hd'
      have h1 := hv d hd
      simp only [h1]
      have := ca_act_state (x := x) hd none .right (by rw [e]; exact hB)
      rwa [e] at this
    have := Hoare.loop_step (fun d hd => by simp [hv d hd]) step (ih (pre ++ [false]) (by simp) hB)
    refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
    have e2 : (pre ++ [false]).length + q - 1 = pre.length + (q + 1) - 1 := by simp
    rwa [e2] at hd
def flipLoop : Code :=
  .loop (fun v => !v.cleanIndexBit)
    (fun v => if v.cleanIndexBit then caAct none .stay v else caAct (some true) .left v) keepC
theorem addrL_replicate_false (n : ℕ) : addrL (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]
theorem addrL_replicate_true (n : ℕ) : addrL (List.replicate n true) + 1 = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, pow_succ]; omega
theorem flip_spec (x : List Bool) (d₀ : DC) (B : ℕ) (A R : List Bool) :
    ∀ n k, addrL (A ++ true :: (List.replicate (n + k) true ++ R)) + 1 ≤ B →
    Hoare x flipLoop
      (CAState d₀ ⟨A ++ true :: (List.replicate n false ++ List.replicate k true ++ R), A.length + n⟩ B)
      (CAState d₀ ⟨A ++ true :: (List.replicate (n + k) true ++ R), A.length⟩ B) (2 * n + 1) := by
  intro n
  induction n with
  | zero =>
    intro k hB
    simp only [List.replicate_zero, List.nil_append, Nat.zero_add, Nat.add_zero] at hB ⊢
    refine Hoare.loop_exit fun d hd => ?_
    have hv : (d.view x).cleanIndexBit = true := by rw [ca_view hd, read_mk, getD_mid]
    refine ⟨by simp [hv], ?_⟩
    simp only [hv, if_true]
    have := ca_act_state (x := x) hd none .stay (by rw [tupd_stay, set_getD_self' _ _ _ rfl]; exact hB)
    rwa [tupd_stay, set_getD_self' _ _ _ rfl] at this
  | succ n ih =>
    intro k hB
    have eq1 : A ++ true :: (List.replicate (n + 1) false ++ List.replicate k true ++ R) =
        (A ++ true :: List.replicate n false) ++ false :: (List.replicate k true ++ R) := by
      simp [List.replicate_succ']
    have eq2 : (A ++ true :: List.replicate n false) ++ true :: (List.replicate k true ++ R) =
        A ++ true :: (List.replicate n false ++ List.replicate (k + 1) true ++ R) := by
      simp [List.replicate_succ]
    have hl : (A ++ true :: List.replicate n false).length = A.length + (n + 1) := by simp
    have hv : ∀ d, CAState d₀ ⟨A ++ true :: (List.replicate (n + 1) false ++ List.replicate k true ++ R), A.length + (n + 1)⟩ B d →
        (d.view x).cleanIndexBit = false := fun d hd => by
      rw [ca_view hd, read_mk, eq1, ← hl, getD_mid]
    have e : tupd ⟨A ++ true :: (List.replicate (n + 1) false ++ List.replicate k true ++ R), A.length + (n + 1)⟩ (some true) .left =
        ⟨A ++ true :: (List.replicate n false ++ List.replicate (k + 1) true ++ R), A.length + n⟩ := by
      rw [tupd_left, eq1, ← hl, set_mid, Option.getD_some, eq2, hl]
      simp only [IndexTape.mk.injEq, true_and]; omega
    have hmono : addrL (A ++ true :: (List.replicate n false ++ List.replicate (k + 1) true ++ R)) + 1 ≤ B := by
      have h1 := addrL_append_mono (A ++ [true]) (List.replicate n false ++ List.replicate (k + 1) true)
        (List.replicate (n + (k + 1)) true) R (by simp) (by
          rw [addrL_append, addrL_replicate_false]
          have := addrL_replicate_true (k + 1); have := addrL_replicate_true (n + (k + 1))
          simp only [List.length_replicate, Nat.zero_add, pow_add] at *
          nlinarith [Nat.one_le_two_pow (n := n)])
      have e3 : n + 1 + k = n + (k + 1) := by omega
      rw [e3] at hB
      simp only [List.append_assoc, List.cons_append, List.singleton_append, List.nil_append] at h1 hB ⊢
      omega
    have step : Hoare x keepC (fun d' => ∃ d, CAState d₀ ⟨A ++ true :: (List.replicate (n + 1) false ++ List.replicate k true ++ R), A.length + (n + 1)⟩ B d ∧
        d' = d.act ((fun v => if v.cleanIndexBit then caAct none .stay v else caAct (some true) .left v) (d.view x)))
        (CAState d₀ ⟨A ++ true :: (List.replicate n false ++ List.replicate (k + 1) true ++ R), A.length + n⟩ B) 1 := by
      refine (keep_spec x d₀ _ B hmono).mono (fun d' ⟨d, hd, hd'⟩ => ?_) (fun _ h => h) le_rfl
      subst hd'
      have h1 := hv d hd
      simp only [h1]
      have := ca_act_state (x := x) hd (some true) .left (by rw [e]; exact hmono)
      rwa [e] at this
    have e3 : n + 1 + k = n + (k + 1) := by omega
    rw [e3] at hB ⊢
    have := Hoare.loop_step (fun d hd => by simp [hv d hd]) step (ih (k + 1) hB)
    exact this.mono (fun _ h => h) (fun _ h => h) (by omega)
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem caCells_addr (k j m : ℕ) : addrL (caCells k j m) = k % 128 + 128 + 512 * (j % 2 ^ m) := by
  simp [caCells, addrL_append, addrL_natBits]; ring
theorem caCells_addr' (k j m : ℕ) (hk : k < 128) (hj : j < 2 ^ m) : addrL (caCells k j m) = cAddr k j := by
  rw [caCells_addr, Nat.mod_eq_of_lt hk, Nat.mod_eq_of_lt hj, cAddr]
theorem caCells_length (k j m : ℕ) : (caCells k j m).length = 9 + m := by simp [caCells]; omega
def incM (m v : ℕ) : ℕ := if v + 1 < 2 ^ m then m else m + 1
theorem incL_natBits' (m v : ℕ) (hv : v < 2 ^ m) :
    incL (natBits m v) = natBits (incM m v) (v + 1) ∧ v + 1 < 2 ^ incM m v := by
  obtain ⟨m', hm', hlt, he⟩ := incL_natBits m v hv
  rcases hm' with rfl | ⟨rfl, h2⟩
  · unfold incM; rw [if_pos hlt]; exact ⟨he, hlt⟩
  · unfold incM; rw [if_neg (by omega)]; exact ⟨he, hlt⟩
theorem incM_le (m v : ℕ) : m ≤ incM m v ∧ incM m v ≤ m + 1 := by
  unfold incM; split_ifs <;> omega
theorem incM_eq (m v : ℕ) (h : incM m v ≠ m) : 2 ^ m ≤ v + 1 := by
  unfold incM at h; split_ifs at h with h1 <;> omega
theorem incL_getD_lead (l : List Bool) : ∀ i, i < lead l → (incL l).getD i false = false := by
  induction l with
  | nil => intro i h; simp [lead] at h
  | cons b r ih =>
    intro i h
    cases b with
    | false => simp [lead] at h
    | true =>
      cases i with
      | zero => simp [incL]
      | succ i => simp only [incL, List.getD_cons_succ]; exact ih i (by simp [lead] at h; omega)
theorem lead_le (l : List Bool) : lead l ≤ l.length := by
  induction l with
  | nil => simp [lead]
  | cons b r ih => cases b <;> simp [lead] <;> omega
theorem length_incL (l : List Bool) : l.length ≤ (incL l).length := by
  induction l with
  | nil => simp [incL]
  | cons b r ih => cases b <;> simp [incL] <;> omega
def pre9 (k : ℕ) : List Bool := natBits 7 k ++ [true, false]
theorem caCells_pre9 (k j m : ℕ) : caCells k j m = pre9 k ++ natBits m j := rfl
@[simp] theorem pre9_length (k : ℕ) : (pre9 k).length = 9 := by simp [pre9]
theorem pre9_addr (k : ℕ) (hk : k < 128) : addrL (pre9 k) = k + 128 := by
  simp [pre9, addrL_append, addrL_natBits, Nat.mod_eq_of_lt hk]
theorem pre9_getD7 (k : ℕ) (L : List Bool) : (pre9 k ++ L).getD 7 false = true := by
  rw [List.getD_append _ _ _ _ (by simp)]; simp [pre9, List.getD_append_right]
theorem pre9_getD8 (k : ℕ) (L : List Bool) : (pre9 k ++ L).getD 8 false = false := by
  rw [List.getD_append _ _ _ _ (by simp)]; simp [pre9, List.getD_append_right]
def setKC (k : ℕ) : Code := .seq (wrs (natBits 7 k)) (reps 6 (caStep none .left))
theorem setK_spec (x : List Bool) (d₀ : DC) (B k₀ k j m : ℕ) (hj : j < 2 ^ m) (hB : cAddr 127 j + 1 ≤ B) :
    Hoare x (setKC k) (CAState d₀ ⟨caCells k₀ j m, 0⟩ B) (CAState d₀ ⟨caCells k j m, 0⟩ B) 14 := by
  have hjm : j % 2 ^ m = j := Nat.mod_eq_of_lt hj
  have h1 := wrs_spec x d₀ ([true, false] ++ natBits m j) B (by simp) (natBits 7 k) [] (natBits 7 k₀)
    (by simp [natBits]) (by simp) (fun u hu => by
      simp only [natBits_length] at hu
      simp only [List.nil_append, addrL_append, hu, addrL_natBits, hjm]
      have := addrL_lt u; rw [hu] at this
      simp [cAddr] at hB ⊢; omega)
  have h2 := lefts_spec x d₀ (natBits 7 k ++ ([true, false] ++ natBits m j)) B 6 7 (by
    rw [← List.append_assoc]; have := caCells_addr k j m; simp only [caCells] at this; rw [this, hjm]
    have : k % 128 < 128 := Nat.mod_lt _ (by norm_num)
    simp [cAddr] at hB; omega)
  have := Hoare.seq h1 h2
  refine this.mono (fun d hd => ?_) (fun d hd => ?_) (by simp)
  · simpa [caCells] using hd
  · simpa [caCells] using hd
def tO (j : ℕ) : ℕ := if h : j % 2 = 1 then tO (j / 2) + 1 else 0
decreasing_by omega
theorem tO_odd (j : ℕ) (h : j % 2 = 1) : tO j = tO (j / 2) + 1 := by
  rw [tO]; simp [h]
theorem tO_even (j : ℕ) (h : j % 2 = 0) : tO j = 0 := by
  rw [tO]; simp [h]
theorem lead_natBits_le (m : ℕ) : ∀ j, lead (natBits m j) ≤ tO j := by
  induction m with
  | zero => intro j; simp [natBits_zero, lead]
  | succ m ih =>
    intro j
    rw [natBits_succ]
    rcases Nat.mod_two_eq_zero_or_one j with h | h
    · have hb : j.testBit 0 = false := by simp [Nat.testBit_zero, h]
      rw [hb]; simp [lead]
    · have hb : j.testBit 0 = true := by simp [Nat.testBit_zero, h]
      rw [hb, tO_odd j h]; simp only [lead]; have := ih (j / 2); omega
def P (j : ℕ) : ℕ := ∑ i ∈ Finset.range j, tO i
theorem P_succ (j : ℕ) : P (j + 1) = P j + tO j := by
  simp [P, Finset.sum_range_succ]
theorem P_double (n : ℕ) : P (2 * n) = n + P n := by
  induction n with
  | zero => simp [P]
  | succ n ih =>
    have e : 2 * (n + 1) = 2 * n + 1 + 1 := by ring
    rw [e, P_succ, P_succ, ih, P_succ, tO_even (2 * n) (by omega), tO_odd (2 * n + 1) (by omega)]
    have : (2 * n + 1) / 2 = n := by omega
    rw [this]; ring
theorem P_le (j : ℕ) : P j ≤ j := by
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    rcases Nat.even_or_odd' j with ⟨n, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [P]
      · rw [P_double]; have := ih n (by omega); omega
    · rw [P_succ, P_double, tO_even (2 * n) (by omega)]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [P]
      · have := ih n (by omega); omega
theorem P_mono {a b : ℕ} (h : a ≤ b) : P a ≤ P b := by
  induction b with
  | zero => have : a = 0 := by omega
            subst this; rfl
  | succ b ih =>
    rcases Nat.eq_or_lt_of_le h with h | h
    · rw [h]
    · rw [P_succ]; have := ih (by omega); omega
def incJC : Code :=
  .seq (reps 8 (caStep none .right)) (.seq carryLoop (.seq backLoop (reps 6 (caStep none .left))))
theorem incJ_spec (x : List Bool) (d₀ : DC) (B k j m : ℕ) (hk : k < 128) (hm : 1 ≤ m)
    (hj : j < 2 ^ m) (hB : 512 * (j + 2) ≤ B) :
    Hoare x incJC (CAState d₀ ⟨caCells k j m, 0⟩ B)
      (CAState d₀ ⟨caCells k (j + 1) (incM m j), 0⟩ B) (4 * tO j + 20) := by
  obtain ⟨hinc, hlt⟩ := incL_natBits' m j hj
  have hjm : j % 2 ^ m = j := Nat.mod_eq_of_lt hj
  have hpa := pre9_addr k hk
  have h1 := rights_spec x d₀ (caCells k j m) B 8 0 (by rw [caCells_length]; omega)
    (by rw [caCells_addr' k j m hk hj, cAddr]; omega)
  have hne : natBits m j ≠ [] := by
    intro h; have := congrArg List.length h; rw [natBits_length] at this; simp at this; omega
  have h2 := carry_spec x d₀ B (natBits m j) (pre9 k) hne
    (by simp only [pre9_length, hpa, addrL_incL, addrL_natBits, hjm]; norm_num; omega)
  have hcells : addrL (pre9 k ++ incL (natBits m j)) + 1 ≤ B := by
    simp only [addrL_append, pre9_length, hpa, addrL_incL, addrL_natBits, hjm]; norm_num; omega
  have hlead := lead_le (natBits m j)
  have hlinc := length_incL (natBits m j)
  have hlt0 := lead_natBits_le m j
  rw [natBits_length] at hlead hlinc
  have h3 := back_spec x d₀ B (pre9 k ++ incL (natBits m j)) 7 (pre9_getD7 _ _) hcells
    (1 + lead (natBits m j)) (fun i hi1 hi2 => by
      by_cases h8 : i = 8
      · subst h8; exact pre9_getD8 _ _
      · rw [List.getD_append_right _ _ _ _ (by simp; omega), pre9_length]
        exact incL_getD_lead _ _ (by omega))
  have h4 := lefts_spec x d₀ (pre9 k ++ incL (natBits m j)) B 6 7 hcells
  have e1 : (pre9 k).length + lead (natBits m j) - 1 = 7 + (1 + lead (natBits m j)) := by
    rw [pre9_length]; omega
  rw [e1] at h2
  have := Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 h4))
  refine this.mono (fun d hd => ?_) (fun d hd => ?_) (by omega)
  · simpa [caCells_pre9] using hd
  · rw [caCells_pre9, ← hinc]; simpa using hd
theorem exists_first_true (l : List Bool) (h : addrL l ≠ 0) :
    ∃ q r, l = List.replicate q false ++ true :: r := by
  induction l with
  | nil => simp at h
  | cons b r ih =>
    cases b with
    | true => exact ⟨0, r, rfl⟩
    | false =>
      obtain ⟨q, r', hr⟩ := ih (by simpa using h)
      exact ⟨q + 1, r', by simp [hr, List.replicate_succ]⟩
theorem decL_rep (q : ℕ) (r : List Bool) :
    decL (List.replicate q false ++ true :: r) = List.replicate q true ++ false :: r := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ, decL, ih]
theorem lead_rep (q : ℕ) (r : List Bool) : lead (List.replicate q true ++ false :: r) = q := by
  induction q with
  | zero => rfl
  | succ q ih => simp [List.replicate_succ, lead, ih]
def decJC : Code :=
  .seq (reps 8 (caStep none .right)) (.seq decWalk (.seq flipLoop (.seq (caStep none .right)
    (.seq (caStep (some false) .left) (reps 6 (caStep none .left))))))
theorem decJ_spec (x : List Bool) (d₀ : DC) (B k j m : ℕ) (hk : k < 128) (hj0 : 1 ≤ j)
    (hj : j < 2 ^ m) (hB : 512 * (j + 2) ≤ B) :
    Hoare x decJC (CAState d₀ ⟨caCells k j m, 0⟩ B)
      (CAState d₀ ⟨caCells k (j - 1) m, 0⟩ B) (4 * tO (j - 1) + 22) := by
  have hjm : j % 2 ^ m = j := Nat.mod_eq_of_lt hj
  have hpa := pre9_addr k hk
  have hn6 : addrL (natBits 7 k) = k := by rw [addrL_natBits, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨q, r, hl⟩ := exists_first_true (natBits m j) (by rw [addrL_natBits, hjm]; omega)
  have hlen : q + 1 + r.length = m := by
    have := congrArg List.length hl; simp at this; omega
  have hdec : List.replicate q true ++ false :: r = natBits m (j - 1) := by
    rw [← decL_rep, ← hl, decL_natBits m j hj (by omega)]
  have hq : q ≤ tO (j - 1) := by
    have := lead_natBits_le m (j - 1); rw [← hdec, lead_rep] at this; exact this
  have hdaddr : addrL (List.replicate q true ++ false :: r) = j - 1 := by
    rw [hdec, addrL_natBits, Nat.mod_eq_of_lt (by omega)]
  have hladdr : addrL (List.replicate q false ++ true :: r) = j := by rw [← hl, addrL_natBits, hjm]
  have hc : caCells k j m = pre9 k ++ List.replicate q false ++ true :: r := by
    rw [caCells_pre9, hl, List.append_assoc]
  have h1 := rights_spec x d₀ (caCells k j m) B 8 0 (by rw [caCells_length]; omega)
    (by rw [caCells_addr' k j m hk hj, cAddr]; omega)
  rw [hc] at h1
  have h2 := decWalk_spec x d₀ B r q (pre9 k) (by simp [pre9]) (by
    rw [List.append_assoc, addrL_append, pre9_length, hpa, hladdr]; norm_num; omega)
  have eA : pre9 k ++ List.replicate q false ++ false :: r =
      natBits 7 k ++ true :: (List.replicate (q + 1) false ++ List.replicate 0 true ++ false :: r) := by
    simp [pre9, List.replicate_succ]
  have eF : natBits 7 k ++ true :: (List.replicate (q + 1 + 0) true ++ false :: r) =
      natBits 7 k ++ true :: true :: (List.replicate q true ++ false :: r) := by
    simp [List.replicate_succ]
  have hFaddr : addrL (natBits 7 k ++ true :: true :: (List.replicate q true ++ false :: r)) + 1 ≤ B := by
    simp only [addrL_append, addrL_cons, hdaddr, hn6, natBits_length]; norm_num; omega
  have h3 := flip_spec x d₀ B (natBits 7 k) (false :: r) (q + 1) 0 (by rw [eF]; exact hFaddr)
  rw [← eA, eF] at h3
  have e2 : (pre9 k).length + q - 1 = (natBits 7 k).length + (q + 1) := by simp; omega
  rw [e2] at h2
  set F := natBits 7 k ++ true :: true :: (List.replicate q true ++ false :: r) with hF
  have hFlen : 9 < F.length := by simp [F]; omega
  have h4 : Hoare x (caStep none .right) (CAState d₀ ⟨F, (natBits 7 k).length⟩ B) (CAState d₀ ⟨F, 8⟩ B) 1 := by
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨F, (natBits 7 k).length⟩ none .right = ⟨F, 8⟩ := by
      rw [tupd_right _ _ _ (by simp at hFlen ⊢; omega), set_getD_self' _ _ _ rfl]; simp
    have := ca_act_state (x := x) hd none .right (by rw [e]; exact hFaddr)
    rwa [e] at this
  have eG : F.set 8 false = pre9 k ++ (List.replicate q true ++ false :: r) := by
    simp [F, pre9, List.set_append]
  have hGaddr : addrL (pre9 k ++ (List.replicate q true ++ false :: r)) + 1 ≤ B := by
    rw [addrL_append, pre9_length, hpa, hdaddr]; norm_num; omega
  have h5 : Hoare x (caStep (some false) .left) (CAState d₀ ⟨F, 8⟩ B)
      (CAState d₀ ⟨pre9 k ++ (List.replicate q true ++ false :: r), 7⟩ B) 1 := by
    refine Hoare.act fun d hd => ?_
    have e : tupd ⟨F, 8⟩ (some false) .left = ⟨pre9 k ++ (List.replicate q true ++ false :: r), 7⟩ := by
      rw [tupd_left]; simp only [Option.getD_some, eG]
    have := ca_act_state (x := x) hd (some false) .left (by rw [e]; exact hGaddr)
    rwa [e] at this
  have h6 := lefts_spec x d₀ (pre9 k ++ (List.replicate q true ++ false :: r)) B 6 7 hGaddr
  have := Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 (Hoare.seq h4 (Hoare.seq h5 h6))))
  refine this.mono (fun d hd => ?_) (fun d hd => ?_) (by omega)
  · rwa [hc] at hd
  · rw [caCells_pre9, ← hdec]; simpa using hd
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def cleanOf (T : ℕ → ℕ → Bool) (a : ℕ) : Bool :=
  if 128 ≤ a ∧ (a - 128) % 512 < 128 then T ((a - 128) % 512) ((a - 128) / 512) else false
theorem encClean_eq (W : ℕ) (st : St) : encClean W st = cleanOf (trackBit W st) := rfl
def setT (T : ℕ → ℕ → Bool) (k j : ℕ) (b : Bool) : ℕ → ℕ → Bool :=
  fun k' j' => if k' = k ∧ j' = j then b else T k' j'
theorem cleanOf_cAddr (T : ℕ → ℕ → Bool) (k j : ℕ) (hk : k < 128) : cleanOf T (cAddr k j) = T k j := by
  unfold cleanOf cAddr
  have h1 : (k + 128 + 512 * j - 128) % 512 = k := by omega
  have h2 : (k + 128 + 512 * j - 128) / 512 = j := by omega
  rw [if_pos (by omega), h1, h2]
theorem cleanOf_update (T : ℕ → ℕ → Bool) (k j : ℕ) (b : Bool) (hk : k < 128) :
    Function.update (cleanOf T) (cAddr k j) b = cleanOf (setT T k j b) := by
  funext a
  by_cases ha : a = cAddr k j
  · subst ha; rw [Function.update_self, cleanOf_cAddr _ _ _ hk]; simp [setT]
  · rw [Function.update_of_ne ha]
    unfold cleanOf setT
    split_ifs with h1 h2 <;> try rfl
    exfalso; apply ha; unfold cAddr; omega
structure Abs where
  T : ℕ → ℕ → Bool
  k : ℕ
  j : ℕ
  m : ℕ
  it : IndexTape
  dt : IndexTape
  dirty : List Bool
structure Repr (B : ℕ) (a : Abs) (d : DC) : Prop where
  it : d.inputIndex = a.it
  ci : d.cleanIndex = ⟨caCells a.k a.j a.m, 0⟩
  dt : d.dirtyIndex = a.dt
  cl : d.clean = cleanOf a.T
  dy : d.dirty = a.dirty
  pk : d.cleanPeak ≤ B
structure Pos (B : ℕ) (a : Abs) : Prop where
  hk : a.k < 128
  hj : a.j < 2 ^ a.m
  hB : 512 * (a.j + 2) ≤ B
theorem Pos.addr {B : ℕ} {a : Abs} (h : Pos B a) : addrL (caCells a.k a.j a.m) + 1 ≤ B := by
  rw [caCells_addr' _ _ _ h.hk h.hj, cAddr]; have := h.hB; have := h.hk; omega
theorem Pos.addr63 {B : ℕ} {a : Abs} (h : Pos B a) : cAddr 127 a.j + 1 ≤ B := by
  unfold cAddr; have := h.hB; omega
def stepC (ii di : Option Bool × Move) (cw dw : Option Bool) : Code :=
  .act (fun v => mkAct v ii nS di cw dw)
def absStep (a : Abs) (ii di : Option Bool × Move) (cw dw : Option Bool) : Abs :=
  { a with it := tupd a.it ii.1 ii.2, dt := tupd a.dt di.1 di.2,
           T := cw.elim a.T (fun b => setT a.T a.k a.j b),
           dirty := dw.elim a.dirty (fun b => a.dirty.set a.dt.address b) }
theorem step_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a)
    (ii di : Option Bool × Move) (cw dw : Option Bool) :
    Hoare x (stepC ii di cw dw) (Repr B a) (Repr B (absStep a ii di cw dw)) 1 := by
  refine Hoare.act fun d hd => ?_
  rw [act_mk]
  have haddr : d.cleanIndex.address = cAddr a.k a.j := by
    rw [hd.ci, address_eq]; exact caCells_addr' _ _ _ hp.hk hp.hj
  have hca := hp.addr
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [absStep, hd.it]
  · simp [absStep, hd.ci]
  · simp [absStep, hd.dt]
  · cases cw <;> simp [absStep, hd.cl, haddr, cleanOf_update _ _ _ _ hp.hk]
  · cases dw <;> simp [absStep, hd.dy, hd.dt]
  · simp only [tupd_none_stay, hd.ci]; rw [address_eq]; exact max_le hd.pk (by simpa using hca)
theorem view_cleanBit (x : List Bool) {B : ℕ} {a : Abs} {d : DC} (hd : Repr B a d) (hp : Pos B a) :
    (d.view x).cleanBit = a.T a.k a.j := by
  simp only [DC.view, hd.cl, address_eq, hd.ci]
  rw [caCells_addr' _ _ _ hp.hk hp.hj, cleanOf_cAddr _ _ _ hp.hk]
theorem view_inputIndexBit (x : List Bool) {B : ℕ} {a : Abs} {d : DC} (hd : Repr B a d) :
    (d.view x).inputIndexBit = a.it.read := by simp [DC.view, hd.it]
theorem view_dirtyIndexBit (x : List Bool) {B : ℕ} {a : Abs} {d : DC} (hd : Repr B a d) :
    (d.view x).dirtyIndexBit = a.dt.read := by simp [DC.view, hd.dt]
theorem view_inputBit (x : List Bool) {B : ℕ} {a : Abs} {d : DC} (hd : Repr B a d) :
    (d.view x).inputBit = x.getD a.it.address false := by simp [DC.view, hd.it]
theorem view_dirtyBit (x : List Bool) {B : ℕ} {a : Abs} {d : DC} (hd : Repr B a d) :
    (d.view x).dirtyBit = a.dirty.getD a.dt.address false := by simp [DC.view, hd.dt, hd.dy]
def keepF : View → Action := fun v => mkAct v nS nS nS none none
def brC (t : View → Bool) (p q : Code) : Code := .br t keepF p q
theorem absStep_keep (a : Abs) : absStep a nS nS none none = a := by
  cases a; simp [absStep]
theorem brC_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (t : View → Bool) (b : Bool)
    (ht : ∀ d, Repr B a d → t (d.view x) = b) {p q : Code} {Q : DC → Prop} {n : ℕ}
    (hpq : Hoare x (if b then p else q) (Repr B a) Q n) :
    Hoare x (brC t p q) (Repr B a) Q (n + 1) := by
  have hk : ∀ d, Repr B a d → Repr B a (d.act (keepF (d.view x))) := fun d hd => by
    have := step_spec x B a hp nS nS none none d hd
    obtain ⟨d', t', e, q', _⟩ := this
    cases e
    have q'' : Repr B (absStep a nS nS none none) (d.act (keepF (d.view x))) := q'
    rwa [absStep_keep] at q''
  refine Hoare.br ?_ ?_
  · refine fun d' ⟨d, hd, htd, he⟩ => ?_
    subst he
    have : b = true := by rw [← ht d hd, htd]
    subst this
    exact hpq _ (hk d hd)
  · refine fun d' ⟨d, hd, htd, he⟩ => ?_
    subst he
    have : b = false := by rw [← ht d hd, htd]
    subst this
    exact hpq _ (hk d hd)
theorem lift_ca (x : List Bool) (B : ℕ) (a : Abs) (c : Code) (k' j' m' n : ℕ)
    (h : ∀ d₀, Hoare x c (CAState d₀ ⟨caCells a.k a.j a.m, 0⟩ B) (CAState d₀ ⟨caCells k' j' m', 0⟩ B) n) :
    Hoare x c (Repr B a) (Repr B { a with k := k', j := j', m := m' }) n := by
  intro d hd
  obtain ⟨d', t, e, q, l⟩ := h d d ⟨rfl, rfl, rfl, rfl, hd.ci, hd.pk⟩
  exact ⟨d', t, e, ⟨by rw [q.ii, hd.it], q.ci, by rw [q.di, hd.dt], by rw [q.cl, hd.cl],
    by rw [q.dy, hd.dy], q.pk⟩, l⟩
theorem setK_abs (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (k : ℕ) :
    Hoare x (setKC k) (Repr B a) (Repr B { a with k := k }) 14 := by
  have := lift_ca x B a (setKC k) k a.j a.m 14 (fun d₀ => setK_spec x d₀ B a.k k a.j a.m hp.hj hp.addr63)
  exact this
theorem incJ_abs (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (hm : 1 ≤ a.m) :
    Hoare x incJC (Repr B a) (Repr B { a with j := a.j + 1, m := incM a.m a.j }) (4 * tO a.j + 20) := by
  have := lift_ca x B a incJC a.k (a.j + 1) (incM a.m a.j) (4 * tO a.j + 20)
    (fun d₀ => incJ_spec x d₀ B a.k a.j a.m hp.hk hm hp.hj hp.hB)
  exact this
theorem decJ_abs (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (hj0 : 1 ≤ a.j) :
    Hoare x decJC (Repr B a) (Repr B { a with j := a.j - 1 }) (4 * tO (a.j - 1) + 22) := by
  have := lift_ca x B a decJC a.k (a.j - 1) a.m (4 * tO (a.j - 1) + 22)
    (fun d₀ => decJ_spec x d₀ B a.k a.j a.m hp.hk hj0 hp.hj hp.hB)
  exact this
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def readTree : List ℕ → (List Bool → Code) → Code
  | [], cont => cont []
  | k :: ks, cont => .seq (setKC k) (brC (fun v => v.cleanBit)
      (readTree ks (fun bs => cont (true :: bs))) (readTree ks (fun bs => cont (false :: bs))))
theorem readTree_spec (x : List Bool) (B : ℕ) (Q : DC → Prop) (n : ℕ) (ks : List ℕ) :
    ∀ (cont : List Bool → Code) (a : Abs), Pos B a → (∀ k ∈ ks, k < 128) →
    (∀ k', k' < 128 → Hoare x (cont (ks.map (fun k => a.T k a.j))) (Repr B { a with k := k' }) Q n) →
    Hoare x (readTree ks cont) (Repr B a) Q (n + 15 * ks.length) := by
  induction ks with
  | nil =>
    intro cont a hp _ hc
    have := hc a.k hp.hk
    simp only [readTree, List.map_nil, List.length_nil, Nat.mul_zero, Nat.add_zero]
    exact this
  | cons k ks ih =>
    intro cont a hp hks hc
    have hk : k < 128 := hks k (by simp)
    have h1 := setK_abs x B a hp k
    have hp' : Pos B { a with k := k } := ⟨hk, hp.hj, hp.hB⟩
    have h2 : Hoare x (brC (fun v => v.cleanBit) (readTree ks (fun bs => cont (true :: bs)))
        (readTree ks (fun bs => cont (false :: bs)))) (Repr B { a with k := k }) Q (n + 15 * ks.length + 1) := by
      refine brC_spec x B _ hp' _ (a.T k a.j) (fun d hd => view_cleanBit x hd hp') ?_
      have := ih (fun bs => cont (a.T k a.j :: bs)) { a with k := k } hp'
        (fun k' hk' => hks k' (by simp [hk'])) (fun k' hk' => by
          have := hc k' hk'
          simpa using this)
      cases h : a.T k a.j <;> simpa [h] using this
    have := Hoare.seq h1 h2
    exact this.mono (fun _ h => h) (fun _ h => h) (by simp; omega)
def wrOut : Option ℕ → Bool → Code
  | none, _ => stepC nS nS none none
  | some k, b => .seq (setKC k) (stepC nS nS (some b) none)
def wrT (a : Abs) (wo : Option ℕ) (b : Bool) : ℕ → ℕ → Bool :=
  match wo with
  | none => a.T
  | some k => setT a.T k a.j b
theorem wrOut_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (wo : Option ℕ) (b : Bool)
    (hwo : ∀ k, wo = some k → k < 128) :
    ∃ k', k' < 128 ∧ Hoare x (wrOut wo b) (Repr B a) (Repr B { a with k := k', T := wrT a wo b }) 15 := by
  cases wo with
  | none =>
    refine ⟨a.k, hp.hk, ?_⟩
    have := step_spec x B a hp nS nS none none
    rw [absStep_keep] at this
    exact this.mono (fun _ h => h) (fun _ h => by simpa [wrT] using h) (by omega)
  | some k =>
    have hk := hwo k rfl
    refine ⟨k, hk, ?_⟩
    have h1 := setK_abs x B a hp k
    have hp' : Pos B { a with k := k } := ⟨hk, hp.hj, hp.hB⟩
    have h2 := step_spec x B _ hp' nS nS (some b) none
    have := Hoare.seq h1 h2
    exact this.mono (fun _ h => h) (fun _ h => by simpa [absStep, wrT] using h) (by omega)
abbrev ColFn := List Bool → Bool → Bool → Bool → Bool × Bool × Bool × Bool
def fwdLeaf (wo : Option ℕ) (r : Bool × Bool × Bool × Bool) : Code :=
  .seq (wrOut wo r.1) (.seq (setKC 2) (.seq (stepC (some r.2.1, .right) (some r.2.2.1, .right) (some false) none)
    (.seq (setKC 0) (.seq incJC (.seq (setKC 2) (.seq (stepC nS nS (some r.2.2.2) none) (setKC 0)))))))
def fwdColR (wo : Option ℕ) (a : Abs) (r : Bool × Bool × Bool × Bool) : Abs :=
  { T := setT (setT (wrT a wo r.1) 2 a.j false) 2 (a.j + 1) r.2.2.2, k := 0, j := a.j + 1,
    m := incM a.m a.j, it := tupd a.it (some r.2.1) .right, dt := tupd a.dt (some r.2.2.1) .right,
    dirty := a.dirty }
theorem fwdLeaf_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (hm : 1 ≤ a.m)
    (hB : 512 * (a.j + 3) ≤ B) (wo : Option ℕ) (hwo : ∀ k, wo = some k → k < 128)
    (r : Bool × Bool × Bool × Bool) :
    Hoare x (fwdLeaf wo r) (Repr B a) (Repr B (fwdColR wo a r)) (4 * tO a.j + 93) := by
  obtain ⟨k', hk', h1⟩ := wrOut_spec x B a hp wo r.1 hwo
  set a1 : Abs := { a with k := k', T := wrT a wo r.1 } with ha1
  have hp1 : Pos B a1 := ⟨hk', hp.hj, hp.hB⟩
  have h2 := setK_abs x B a1 hp1 2
  set a2 : Abs := { a1 with k := 2 } with ha2
  have hp2 : Pos B a2 := ⟨by simp [a2], hp.hj, hp.hB⟩
  have h3 := step_spec x B a2 hp2 (some r.2.1, .right) (some r.2.2.1, .right) (some false) none
  set a3 := absStep a2 (some r.2.1, .right) (some r.2.2.1, .right) (some false) none with ha3
  have hp3 : Pos B a3 := ⟨by simp [a3, absStep, a2], hp.hj, hp.hB⟩
  have h4 := setK_abs x B a3 hp3 0
  set a4 : Abs := { a3 with k := 0 } with ha4
  have hp4 : Pos B a4 := ⟨by simp [a4], hp.hj, hp.hB⟩
  have h5 := incJ_abs x B a4 hp4 hm
  set a5 : Abs := { a4 with j := a4.j + 1, m := incM a4.m a4.j } with ha5
  have hlt := (incL_natBits' a.m a.j hp.hj).2
  have hp5 : Pos B a5 := ⟨by simp [a5, a4], by simpa [a5, a4, a3, absStep, a2, a1] using hlt,
    by simp [a5, a4, a3, absStep, a2, a1]; omega⟩
  have h6 := setK_abs x B a5 hp5 2
  set a6 : Abs := { a5 with k := 2 } with ha6
  have hp6 : Pos B a6 := ⟨by simp [a6], hp5.hj, hp5.hB⟩
  have h7 := step_spec x B a6 hp6 nS nS (some r.2.2.2) none
  set a7 := absStep a6 nS nS (some r.2.2.2) none with ha7
  have hp7 : Pos B a7 := ⟨by simp [a7, absStep, a6], hp5.hj, hp5.hB⟩
  have h8 := setK_abs x B a7 hp7 0
  have := Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 (Hoare.seq h4 (Hoare.seq h5 (Hoare.seq h6 (Hoare.seq h7 h8))))))
  refine this.mono (fun _ h => h) (fun d hd => ?_) (by simp [a4, a3, absStep, a2, a1]; omega)
  convert hd using 2 <;> simp [fwdColR, a7, a6, a5, a4, a3, a2, a1, absStep, wrT]
def fwdBody (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) : Code :=
  readTree (2 :: rs) (fun bs =>
    brC (fun v => v.inputIndexBit)
      (brC (fun v => v.dirtyIndexBit) (fwdLeaf wo (φ bs.tail true true (bs.headD false)))
        (fwdLeaf wo (φ bs.tail true false (bs.headD false))))
      (brC (fun v => v.dirtyIndexBit) (fwdLeaf wo (φ bs.tail false true (bs.headD false)))
        (fwdLeaf wo (φ bs.tail false false (bs.headD false)))))
def fwdCol (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (a : Abs) : Abs :=
  fwdColR wo a (φ (rs.map (fun k => a.T k a.j)) a.it.read a.dt.read (a.T 2 a.j))
theorem fwdBody_spec (x : List Bool) (B : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn)
    (hrs : ∀ k ∈ rs, k < 128) (hwo : ∀ k, wo = some k → k < 128)
    (a : Abs) (hp : Pos B a) (hm : 1 ≤ a.m) (hB : 512 * (a.j + 3) ≤ B) :
    Hoare x (fwdBody rs wo φ) (Repr B a) (Repr B (fwdCol rs wo φ a)) (4 * tO a.j + 95 + 15 * (rs.length + 1)) := by
  unfold fwdBody
  have := readTree_spec x B (Repr B (fwdCol rs wo φ a)) (4 * tO a.j + 95) (2 :: rs) (fun bs =>
    brC (fun v => v.inputIndexBit)
      (brC (fun v => v.dirtyIndexBit) (fwdLeaf wo (φ bs.tail true true (bs.headD false)))
        (fwdLeaf wo (φ bs.tail true false (bs.headD false))))
      (brC (fun v => v.dirtyIndexBit) (fwdLeaf wo (φ bs.tail false true (bs.headD false)))
        (fwdLeaf wo (φ bs.tail false false (bs.headD false))))) a hp
    (by intro k hk; simp at hk; rcases hk with rfl | hk; omega; exact hrs k hk) (fun k' hk' => by
      set a' : Abs := { a with k := k' }
      have hp' : Pos B a' := ⟨hk', hp.hj, hp.hB⟩
      simp only [List.map_cons, List.tail_cons, List.headD_cons]
      refine (brC_spec (n := 4 * tO a.j + 94) x B a' hp' _ a.it.read (fun d hd => view_inputIndexBit (a := a') x hd) ?_).mono
        (fun _ h => h) (fun _ h => h) (by omega)
      have leaf : ∀ ib db : Bool, ib = a.it.read → db = a.dt.read →
          Hoare x (fwdLeaf wo (φ (rs.map (fun k => a.T k a.j)) ib db (a.T 2 a.j))) (Repr B a')
            (Repr B (fwdCol rs wo φ a)) (4 * tO a.j + 93) := by
        intro ib db hib hdb
        subst hib hdb
        have := fwdLeaf_spec x B a' hp' hm hB wo hwo (φ (rs.map (fun k => a.T k a.j)) a.it.read a.dt.read (a.T 2 a.j))
        exact this
      have hDA : ∀ ib : Bool, ib = a.it.read → Hoare x (brC (fun v => v.dirtyIndexBit)
          (fwdLeaf wo (φ (rs.map (fun k => a.T k a.j)) ib true (a.T 2 a.j)))
          (fwdLeaf wo (φ (rs.map (fun k => a.T k a.j)) ib false (a.T 2 a.j))))
          (Repr B a') (Repr B (fwdCol rs wo φ a)) (4 * tO a.j + 94) := by
        intro ib hib
        refine brC_spec x B a' hp' _ a.dt.read (fun d hd => view_dirtyIndexBit (a := a') x hd) ?_
        cases h : a.dt.read
        · simpa using leaf ib false hib h.symm
        · simpa using leaf ib true hib h.symm
      cases h : a.it.read
      · simpa using hDA false h.symm
      · simpa using hDA true h.symm)
  refine this.mono (fun _ h => h) (fun _ h => h) (by simp)
theorem keep_repr (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (d : DC) (hd : Repr B a d) :
    Repr B a (d.act (keepF (d.view x))) := by
  obtain ⟨d', t', e, q', _⟩ := step_spec x B a hp nS nS none none d hd
  cases e
  have q'' : Repr B (absStep a nS nS none none) (d.act (keepF (d.view x))) := q'
  rwa [absStep_keep] at q''
def fwdLoop (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) : Code :=
  .loop (fun v => v.cleanBit) keepF (fwdBody rs wo φ)
structure FG (W M : ℕ) (a : Abs) : Prop where
  k0 : a.k = 0
  m1 : 1 ≤ a.m
  mM : a.m ≤ M
  jm : a.j < 2 ^ a.m
  jW : a.j ≤ W
  ruler : ∀ i, a.T 0 i = decide (i < W)
theorem fwdCol_j (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (a : Abs) : (fwdCol rs wo φ a).j = a.j + 1 := rfl
theorem fwdCol_FG (W M : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (hwo0 : wo ≠ some 0)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M)
    (a : Abs) (h : FG W M a) (hj : a.j < W) : FG W M (fwdCol rs wo φ a) := by
  refine ⟨rfl, ?_, hM a.j hj a.m h.mM h.jm, (incL_natBits' a.m a.j h.jm).2, by simp [fwdCol, fwdColR]; omega, ?_⟩
  · simp only [fwdCol, fwdColR]; have := (incM_le a.m a.j).1; have := h.m1; omega
  · intro i
    simp only [fwdCol, fwdColR, setT, wrT]
    cases wo with
    | none => simp [h.ruler]
    | some k =>
      have : k ≠ 0 := fun e => hwo0 (by rw [e])
      simp [setT, h.ruler, this, Ne.symm this]
theorem fwd_iter (W M : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (hwo0 : wo ≠ some 0)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (a₀ : Abs) (h₀ : FG W M a₀) :
    ∀ t, t ≤ W - a₀.j → FG W M ((fwdCol rs wo φ)^[t] a₀) ∧ ((fwdCol rs wo φ)^[t] a₀).j = a₀.j + t := by
  intro t
  induction t with
  | zero => intro _; exact ⟨h₀, rfl⟩
  | succ t ih =>
    intro ht
    obtain ⟨h1, h2⟩ := ih (by omega)
    rw [Function.iterate_succ_apply']
    exact ⟨fwdCol_FG W M rs wo φ hwo0 hM _ h1 (by omega), by rw [fwdCol_j, h2]; omega⟩
theorem fwdLoop_spec (x : List Bool) (B W M : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn)
    (hrs : ∀ k ∈ rs, k < 128) (hwo : ∀ k, wo = some k → k < 128) (hwo0 : wo ≠ some 0)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (hB : 512 * (W + 2) ≤ B)
    (a₀ : Abs) (h₀ : FG W M a₀) :
    Hoare x (fwdLoop rs wo φ) (Repr B a₀) (Repr B ((fwdCol rs wo φ)^[W - a₀.j] a₀))
      (4 * (P W - P a₀.j) + (W - a₀.j) * (96 + 15 * (rs.length + 1)) + 1) := by
  set n := W - a₀.j
  obtain ⟨K, hK⟩ : ∃ K, K = 95 + 15 * (rs.length + 1) := ⟨_, rfl⟩
  have it := fwd_iter W M rs wo φ hwo0 hM a₀ h₀
  have hjW := h₀.jW
  have hpos : ∀ t, t ≤ n → Pos B ((fwdCol rs wo φ)^[t] a₀) := fun t ht => by
    obtain ⟨h1, h2⟩ := it t ht
    exact ⟨by rw [h1.k0]; omega, h1.jm, by rw [h2]; omega⟩
  have := Hoare.loopB (x := x) (t := fun v => v.cleanBit) (f := keepF) (p := fwdBody rs wo φ)
    (fun i d => i ≤ n ∧ Repr B ((fwdCol rs wo φ)^[n - i] a₀) d) (Repr B ((fwdCol rs wo φ)^[n] a₀))
    (fun i => 4 * tO (a₀.j + n - (i + 1)) + K)
    (fun i => 4 * (P (a₀.j + n) - P (a₀.j + n - i)) + i * (K + 1) + 1) n
    (fun d ⟨_, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      obtain ⟨h1, h2⟩ := it n le_rfl
      refine ⟨?_, keep_repr x B _ (hpos n le_rfl) d hd⟩
      rw [view_cleanBit x hd (hpos n le_rfl), h1.k0, h1.ruler, h2]; simp [n]; omega)
    (fun i hi => by
      intro d' ⟨d, ⟨hi', hd⟩, hd'⟩
      subst hd'
      have hk := keep_repr x B _ (hpos _ (by omega)) d hd
      obtain ⟨h1, h2⟩ := it (n - (i + 1)) (by omega)
      have hb := fwdBody_spec x B rs wo φ hrs hwo _ (hpos _ (by omega)) h1.m1 (by rw [h2]; omega) _ hk
      obtain ⟨d₂, t, e, q, l⟩ := hb
      refine ⟨d₂, t, e, ⟨by omega, ?_⟩, ?_⟩
      · have e2 : n - i = n - (i + 1) + 1 := by omega
        rw [e2, Function.iterate_succ_apply']; exact q
      · rw [h2] at l; have e3 : a₀.j + (n - (i + 1)) = a₀.j + n - (i + 1) := by omega
        rw [e3] at l; omega)
    (fun i d hi ⟨hi', hd⟩ => by
      obtain ⟨h1, h2⟩ := it (n - (i + 1)) (by omega)
      rw [view_cleanBit x hd (hpos _ (by omega)), h1.k0, h1.ruler, h2]; simp; omega)
    (by simp)
    (fun i hi => by
      have h1 := P_succ (a₀.j + n - (i + 1))
      have h2 : a₀.j + n - (i + 1) + 1 = a₀.j + n - i := by omega
      rw [h2] at h1
      have h3 := P_mono (show a₀.j + n - i ≤ a₀.j + n by omega)
      have h4 := P_mono (show a₀.j + n - (i + 1) ≤ a₀.j + n - i by omega)
      have e5 : (i + 1) * (K + 1) = i * (K + 1) + (K + 1) := by ring
      rw [e5]
      omega) n le_rfl
  refine this.mono (fun d hd => ⟨le_rfl, by simpa using hd⟩) (fun _ h => h) ?_
  have e : a₀.j + n = W := by omega
  rw [e, show W - n = a₀.j by omega, mul_comm, hK]
  apply le_of_eq; ring
def bwdLeaf (wo : Option ℕ) (r : Bool × Bool × Bool × Bool) : Code :=
  .seq (wrOut wo r.1) (.seq (setKC 2)
    (.seq (stepC (some r.2.1, .stay) (some r.2.2.1, .stay) (some r.2.2.2) none) (setKC 1)))
def bwdPre (a : Abs) : Abs :=
  { T := setT a.T 2 a.j false, k := 2, j := a.j - 1, m := a.m, it := tupd a.it none .left,
    dt := tupd a.dt none .left, dirty := a.dirty }
def bwdColR (wo : Option ℕ) (a : Abs) (r : Bool × Bool × Bool × Bool) : Abs :=
  { T := setT (wrT a wo r.1) 2 a.j r.2.2.2, k := 1, j := a.j, m := a.m,
    it := tupd a.it (some r.2.1) .stay, dt := tupd a.dt (some r.2.2.1) .stay, dirty := a.dirty }
def bwdCol (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) (a : Abs) : Abs :=
  bwdColR wo (bwdPre a) (ψ (rs.map (fun k => (bwdPre a).T k (bwdPre a).j)) (bwdPre a).it.read
    (bwdPre a).dt.read (a.T 2 a.j))
theorem bwdLeaf_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (wo : Option ℕ)
    (hwo : ∀ k, wo = some k → k < 128) (r : Bool × Bool × Bool × Bool) :
    Hoare x (bwdLeaf wo r) (Repr B a) (Repr B (bwdColR wo a r)) 44 := by
  obtain ⟨k', hk', h1⟩ := wrOut_spec x B a hp wo r.1 hwo
  set a1 : Abs := { a with k := k', T := wrT a wo r.1 } with ha1
  have hp1 : Pos B a1 := ⟨hk', hp.hj, hp.hB⟩
  have h2 := setK_abs x B a1 hp1 2
  set a2 : Abs := { a1 with k := 2 } with ha2
  have hp2 : Pos B a2 := ⟨by simp [a2], hp.hj, hp.hB⟩
  have h3 := step_spec x B a2 hp2 (some r.2.1, .stay) (some r.2.2.1, .stay) (some r.2.2.2) none
  set a3 := absStep a2 (some r.2.1, .stay) (some r.2.2.1, .stay) (some r.2.2.2) none with ha3
  have hp3 : Pos B a3 := ⟨by simp [a3, absStep, a2], hp.hj, hp.hB⟩
  have h4 := setK_abs x B a3 hp3 1
  have := Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 h4))
  refine this.mono (fun _ h => h) (fun d hd => ?_) (by omega)
  convert hd using 2 <;> simp [bwdColR, a3, a2, a1, absStep, wrT]
def bwdA (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) (c : Bool) : Code :=
  .seq (stepC (none, .left) (none, .left) (some false) none) (.seq decJC (readTree rs (fun bs =>
    brC (fun v => v.inputIndexBit)
      (brC (fun v => v.dirtyIndexBit) (bwdLeaf wo (ψ bs true true c)) (bwdLeaf wo (ψ bs true false c)))
      (brC (fun v => v.dirtyIndexBit) (bwdLeaf wo (ψ bs false true c)) (bwdLeaf wo (ψ bs false false c))))))
def bwdBody (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) : Code :=
  .seq (setKC 2) (brC (fun v => v.cleanBit) (bwdA rs wo ψ true) (bwdA rs wo ψ false))
theorem bwdBody_spec (x : List Bool) (B : ℕ) (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn)
    (hrs : ∀ k ∈ rs, k < 128) (hwo : ∀ k, wo = some k → k < 128)
    (a : Abs) (hp : Pos B a) (hj0 : 1 ≤ a.j) :
    Hoare x (bwdBody rs wo ψ) (Repr B a) (Repr B (bwdCol rs wo ψ a)) (4 * tO (a.j - 1) + 84 + 15 * rs.length) := by
  have h1 := setK_abs x B a hp 2
  set a1 : Abs := { a with k := 2 } with ha1
  have hp1 : Pos B a1 := ⟨by simp [a1], hp.hj, hp.hB⟩
  have hA : Hoare x (bwdA rs wo ψ (a.T 2 a.j)) (Repr B a1) (Repr B (bwdCol rs wo ψ a)) (4 * tO (a.j - 1) + 69 + 15 * rs.length) := by
    have s1 := step_spec x B a1 hp1 (none, .left) (none, .left) (some false) none
    set a2 := absStep a1 (none, .left) (none, .left) (some false) none with ha2
    have hp2 : Pos B a2 := ⟨by simp [a2, absStep, a1], hp.hj, hp.hB⟩
    have s2 := decJ_abs x B a2 hp2 (by simpa [a2, absStep, a1] using hj0)
    set a3 : Abs := { a2 with j := a2.j - 1 } with ha3
    have ea3 : a3 = bwdPre a := by simp [a3, a2, absStep, a1, bwdPre]
    have hp3 : Pos B a3 := ⟨by simp [a3, a2, absStep, a1], by simp [a3, a2, absStep, a1]; have := hp.hj; omega,
      by simp [a3, a2, absStep, a1]; have := hp.hB; omega⟩
    rw [ea3] at s2 hp3
    have s3 := readTree_spec x B (Repr B (bwdCol rs wo ψ a)) 46 rs (fun bs =>
      brC (fun v => v.inputIndexBit)
        (brC (fun v => v.dirtyIndexBit) (bwdLeaf wo (ψ bs true true (a.T 2 a.j))) (bwdLeaf wo (ψ bs true false (a.T 2 a.j))))
        (brC (fun v => v.dirtyIndexBit) (bwdLeaf wo (ψ bs false true (a.T 2 a.j))) (bwdLeaf wo (ψ bs false false (a.T 2 a.j)))))
      (bwdPre a) hp3 hrs (fun k' hk' => by
        set b' : Abs := { bwdPre a with k := k' }
        have hpb : Pos B b' := ⟨hk', hp3.hj, hp3.hB⟩
        have leaf : ∀ ib db : Bool, ib = (bwdPre a).it.read → db = (bwdPre a).dt.read →
            Hoare x (bwdLeaf wo (ψ (rs.map (fun k => (bwdPre a).T k (bwdPre a).j)) ib db (a.T 2 a.j))) (Repr B b')
              (Repr B (bwdCol rs wo ψ a)) 44 := by
          intro ib db hib hdb
          subst hib hdb
          have := bwdLeaf_spec x B b' hpb wo hwo (ψ (rs.map (fun k => (bwdPre a).T k (bwdPre a).j))
            (bwdPre a).it.read (bwdPre a).dt.read (a.T 2 a.j))
          refine this.mono (fun _ h => h) (fun d hd => ?_) le_rfl
          convert hd using 2 <;> simp [bwdCol, bwdColR, b', wrT]
        have hDA : ∀ ib : Bool, ib = (bwdPre a).it.read → Hoare x (brC (fun v => v.dirtyIndexBit)
            (bwdLeaf wo (ψ (rs.map (fun k => (bwdPre a).T k (bwdPre a).j)) ib true (a.T 2 a.j)))
            (bwdLeaf wo (ψ (rs.map (fun k => (bwdPre a).T k (bwdPre a).j)) ib false (a.T 2 a.j))))
            (Repr B b') (Repr B (bwdCol rs wo ψ a)) 45 := by
          intro ib hib
          refine brC_spec x B b' hpb _ (bwdPre a).dt.read (fun d hd => view_dirtyIndexBit (a := b') x hd) ?_
          cases h : (bwdPre a).dt.read
          · simpa using leaf ib false hib h.symm
          · simpa using leaf ib true hib h.symm
        refine (brC_spec (n := 45) x B b' hpb _ (bwdPre a).it.read (fun d hd => view_inputIndexBit (a := b') x hd) ?_).mono
          (fun _ h => h) (fun _ h => h) (by omega)
        cases h : (bwdPre a).it.read
        · simpa using hDA false h.symm
        · simpa using hDA true h.symm)
    have := Hoare.seq s1 (Hoare.seq s2 s3)
    refine this.mono (fun _ h => h) (fun _ h => h) (by simp [a2, absStep, a1]; omega)
  have h2 : Hoare x (brC (fun v => v.cleanBit) (bwdA rs wo ψ true) (bwdA rs wo ψ false)) (Repr B a1)
      (Repr B (bwdCol rs wo ψ a)) (4 * tO (a.j - 1) + 69 + 15 * rs.length + 1) := by
    refine brC_spec x B a1 hp1 _ (a.T 2 a.j) (fun d hd => by rw [view_cleanBit x hd hp1]) ?_
    cases h : a.T 2 a.j <;> simpa [h] using hA
  have := Hoare.seq h1 h2
  exact this.mono (fun _ h => h) (fun _ h => h) (by omega)
def bwdLoop (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) : Code :=
  .loop (fun v => !v.cleanBit) keepF (bwdBody rs wo ψ)
structure BG (a : Abs) : Prop where
  k1 : a.k = 1
  jm : a.j < 2 ^ a.m
  origin : ∀ i, a.T 1 i = decide (i = 0)
theorem bwdCol_j (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) (a : Abs) : (bwdCol rs wo ψ a).j = a.j - 1 := rfl
theorem bwdCol_m (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) (a : Abs) : (bwdCol rs wo ψ a).m = a.m := rfl
theorem bwdCol_BG (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) (hwo1 : wo ≠ some 1)
    (a : Abs) (h : BG a) : BG (bwdCol rs wo ψ a) := by
  refine ⟨rfl, by rw [bwdCol_j, bwdCol_m]; have := h.jm; omega, ?_⟩
  intro i
  simp only [bwdCol, bwdColR, bwdPre, setT, wrT]
  cases wo with
  | none => simp [setT, h.origin]
  | some k =>
    have : k ≠ 1 := fun e => hwo1 (by rw [e])
    simp [setT, h.origin, Ne.symm this]
theorem bwd_iter (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) (hwo1 : wo ≠ some 1) (a₀ : Abs) (h₀ : BG a₀) :
    ∀ t, BG ((bwdCol rs wo ψ)^[t] a₀) ∧ ((bwdCol rs wo ψ)^[t] a₀).j = a₀.j - t ∧
      ((bwdCol rs wo ψ)^[t] a₀).m = a₀.m := by
  intro t
  induction t with
  | zero => exact ⟨h₀, rfl, rfl⟩
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    rw [Function.iterate_succ_apply']
    exact ⟨bwdCol_BG rs wo ψ hwo1 _ h1, by rw [bwdCol_j, h2]; omega, by rw [bwdCol_m, h3]⟩
theorem bwdLoop_spec (x : List Bool) (B : ℕ) (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn)
    (hrs : ∀ k ∈ rs, k < 128) (hwo : ∀ k, wo = some k → k < 128) (hwo1 : wo ≠ some 1)
    (a₀ : Abs) (h₀ : BG a₀) (hB : 512 * (a₀.j + 2) ≤ B) :
    Hoare x (bwdLoop rs wo ψ) (Repr B a₀) (Repr B ((bwdCol rs wo ψ)^[a₀.j] a₀))
      (4 * P a₀.j + a₀.j * (85 + 15 * rs.length) + 1) := by
  set n := a₀.j
  obtain ⟨K, hK⟩ : ∃ K, K = 84 + 15 * rs.length := ⟨_, rfl⟩
  have it := bwd_iter rs wo ψ hwo1 a₀ h₀
  have hpos : ∀ t, Pos B ((bwdCol rs wo ψ)^[t] a₀) := fun t => by
    obtain ⟨h1, h2, _⟩ := it t
    exact ⟨by rw [h1.k1]; omega, h1.jm, by rw [h2]; omega⟩
  have := Hoare.loopB (x := x) (t := fun v => !v.cleanBit) (f := keepF) (p := bwdBody rs wo ψ)
    (fun i d => i ≤ n ∧ Repr B ((bwdCol rs wo ψ)^[n - i] a₀) d) (Repr B ((bwdCol rs wo ψ)^[n] a₀))
    (fun i => 4 * tO i + K) (fun i => 4 * P i + i * (K + 1) + 1) n
    (fun d ⟨_, hd⟩ => by
      simp only [Nat.sub_zero] at hd
      obtain ⟨h1, h2, _⟩ := it n
      refine ⟨?_, keep_repr x B _ (hpos n) d hd⟩
      rw [view_cleanBit x hd (hpos n), h1.k1, h1.origin, h2]; simp [n])
    (fun i hi => by
      intro d' ⟨d, ⟨hi', hd⟩, hd'⟩
      subst hd'
      have hk := keep_repr x B _ (hpos _) d hd
      obtain ⟨h1, h2, h3⟩ := it (n - (i + 1))
      have hb := bwdBody_spec x B rs wo ψ hrs hwo _ (hpos _) (by rw [h2]; omega) _ hk
      obtain ⟨d₂, t, e, q, l⟩ := hb
      refine ⟨d₂, t, e, ⟨by omega, ?_⟩, ?_⟩
      · have e2 : n - i = n - (i + 1) + 1 := by omega
        rw [e2, Function.iterate_succ_apply']; exact q
      · rw [h2, show a₀.j - (n - (i + 1)) - 1 = i by omega] at l; omega)
    (fun i d hi ⟨hi', hd⟩ => by
      obtain ⟨h1, h2, _⟩ := it (n - (i + 1))
      rw [view_cleanBit x hd (hpos _), h1.k1, h1.origin, h2]; simp; omega)
    (by simp)
    (fun i hi => by
      have h1 := P_succ i
      have e5 : (i + 1) * (K + 1) = i * (K + 1) + (K + 1) := by ring
      rw [e5]
      omega) n le_rfl
  refine this.mono (fun d hd => ⟨le_rfl, by simpa using hd⟩) (fun _ h => h) ?_
  rw [hK]; apply le_of_eq; ring
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem getD_set_eq (l : List Bool) (t i : ℕ) (b : Bool) (ht : t < l.length) :
    (l.set t b).getD i false = if i = t then b else l.getD i false := by
  by_cases h : i = t
  · subst h; simp [List.getD_eq_getElem?_getD, List.getElem?_set, ht]
  · simp [List.getD_eq_getElem?_getD, List.getElem?_set, Ne.symm h, h]
section Fwd
variable (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (a₀ : Abs)
def fIb (i : ℕ) : Bool := a₀.it.cells.getD i false
def fDb (i : ℕ) : Bool := a₀.dt.cells.getD i false
def fC : ℕ → Bool
  | 0 => a₀.T 2 0
  | i + 1 => (φ (rs.map (fun k => a₀.T k i)) (fIb a₀ i) (fDb a₀ i) (fC i)).2.2.2
def fRes (i : ℕ) : Bool × Bool × Bool × Bool :=
  φ (rs.map (fun k => a₀.T k i)) (fIb a₀ i) (fDb a₀ i) (fC rs φ a₀ i)
def fT (t : ℕ) : ℕ → ℕ → Bool := fun k i =>
  if i < t then (if k = 2 then false else if wo = some k then (fRes rs φ a₀ i).1 else a₀.T k i)
  else if i = t ∧ k = 2 then fC rs φ a₀ t else a₀.T k i
theorem fT_succ (t : ℕ) (hwo2 : wo ≠ some 2) :
    setT (setT (match wo with | none => fT rs wo φ a₀ t | some w => setT (fT rs wo φ a₀ t) w t (fRes rs φ a₀ t).1)
      2 t false) 2 (t + 1) (fRes rs φ a₀ t).2.2.2 = fT rs wo φ a₀ (t + 1) := by
  have hC : fC rs φ a₀ (t + 1) = (fRes rs φ a₀ t).2.2.2 := rfl
  funext k i
  cases wo with
  | none =>
    simp only [setT, fT, hC]
    by_cases hk : k = 2 <;> by_cases hi1 : i = t <;> by_cases hi2 : i = t + 1 <;>
      by_cases hi3 : i < t <;> simp [hk, hi1, hi2, hi3] <;> omega
  | some w =>
    have hw2 : w ≠ 2 := fun e => hwo2 (by rw [e])
    simp only [setT, fT, hC]
    by_cases hk : k = 2 <;> by_cases hkw : k = w <;> by_cases hi1 : i = t <;>
      by_cases hi2 : i = t + 1 <;> by_cases hi3 : i < t <;> simp [hk, hkw, hi1, hi2, hi3, hw2] <;> omega
structure FwdAt (t : ℕ) (a : Abs) : Prop where
  T : a.T = fT rs wo φ a₀ t
  j : a.j = t
  ih : a.it.head = t
  il : a.it.cells.length = a₀.it.cells.length
  ic : ∀ i, a.it.cells.getD i false = if i < t then (fRes rs φ a₀ i).2.1 else fIb a₀ i
  dh : a.dt.head = t
  dl : a.dt.cells.length = a₀.dt.cells.length
  dc : ∀ i, a.dt.cells.getD i false = if i < t then (fRes rs φ a₀ i).2.2.1 else fDb a₀ i
  dy : a.dirty = a₀.dirty
theorem fwd_closed (W : ℕ) (h2 : 2 ∉ rs) (hwo2 : wo ≠ some 2) (hj : a₀.j = 0)
    (hih : a₀.it.head = 0) (hdh : a₀.dt.head = 0) (hil : W < a₀.it.cells.length)
    (hdl : W < a₀.dt.cells.length) :
    ∀ t, t ≤ W → FwdAt rs wo φ a₀ t ((fwdCol rs wo φ)^[t] a₀) := by
  intro t
  induction t with
  | zero =>
    intro _
    refine ⟨?_, hj, hih, rfl, fun i => by simp [fIb], hdh, rfl, fun i => by simp [fDb], rfl⟩
    funext k i
    simp only [fT, Nat.not_lt_zero, if_false]
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h; rfl
    · rfl
  | succ t ih =>
    intro ht
    have H := ih (by omega)
    rw [Function.iterate_succ_apply']
    set a := (fwdCol rs wo φ)^[t] a₀
    have hr : φ (rs.map (fun k => a.T k a.j)) a.it.read a.dt.read (a.T 2 a.j) = fRes rs φ a₀ t := by
      have e1 : rs.map (fun k => a.T k a.j) = rs.map (fun k => a₀.T k t) := by
        apply List.map_congr_left
        intro k hk
        have : k ≠ 2 := fun e => h2 (e ▸ hk)
        rw [H.T, H.j]; simp [fT, this]
      have e2 : a.it.read = fIb a₀ t := by
        simp only [IndexTape.read, H.ih]; rw [H.ic]; simp
      have e3 : a.dt.read = fDb a₀ t := by
        simp only [IndexTape.read, H.dh]; rw [H.dc]; simp
      have e4 : a.T 2 a.j = fC rs φ a₀ t := by rw [H.T, H.j]; simp [fT]
      rw [e1, e2, e3, e4]; rfl
    have hitl : a.it.head + 1 < a.it.cells.length := by rw [H.ih, H.il]; omega
    have hdtl : a.dt.head + 1 < a.dt.cells.length := by rw [H.dh, H.dl]; omega
    have eit : tupd a.it (some (fRes rs φ a₀ t).2.1) .right =
        ⟨a.it.cells.set t (fRes rs φ a₀ t).2.1, t + 1⟩ := by
      have : a.it = ⟨a.it.cells, a.it.head⟩ := rfl
      rw [this, tupd_right _ _ _ hitl, H.ih]; rfl
    have edt : tupd a.dt (some (fRes rs φ a₀ t).2.2.1) .right =
        ⟨a.dt.cells.set t (fRes rs φ a₀ t).2.2.1, t + 1⟩ := by
      have : a.dt = ⟨a.dt.cells, a.dt.head⟩ := rfl
      rw [this, tupd_right _ _ _ hdtl, H.dh]; rfl
    simp only [fwdCol, fwdColR, hr, eit, edt]
    refine ⟨?_, by rw [H.j], rfl, by simp [H.il], fun i => ?_, rfl, by simp [H.dl], fun i => ?_, H.dy⟩
    · rw [← fT_succ rs wo φ a₀ t hwo2]
      simp only [wrT, H.T, H.j]
      cases wo <;> rfl
    · rw [getD_set_eq _ t i _ (by rw [H.il]; omega), H.ic]
      split_ifs with q1 q2 <;> first | rfl | omega | (subst q1; rfl)
    · rw [getD_set_eq _ t i _ (by rw [H.dl]; omega), H.dc]
      split_ifs with q1 q2 <;> first | rfl | omega | (subst q1; rfl)
end Fwd
section Bwd
variable (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn) (b₀ : Abs) (W : ℕ)
def gIb (i : ℕ) : Bool := b₀.it.cells.getD i false
def gDb (i : ℕ) : Bool := b₀.dt.cells.getD i false
def gC : ℕ → Bool
  | 0 => b₀.T 2 W
  | s + 1 => (ψ (rs.map (fun k => b₀.T k (W - s - 1))) (gIb b₀ (W - s - 1)) (gDb b₀ (W - s - 1)) (gC s)).2.2.2
def gRes (s : ℕ) : Bool × Bool × Bool × Bool :=
  ψ (rs.map (fun k => b₀.T k (W - s - 1))) (gIb b₀ (W - s - 1)) (gDb b₀ (W - s - 1)) (gC rs ψ b₀ W s)
def bT (s : ℕ) : ℕ → ℕ → Bool := fun k i =>
  if k = 2 then (if i = W - s then gC rs ψ b₀ W s else if W - s < i ∧ i ≤ W then false else b₀.T 2 i)
  else if wo = some k ∧ W - s ≤ i ∧ i < W then (gRes rs ψ b₀ W (W - 1 - i)).1 else b₀.T k i
theorem bT_succ (s : ℕ) (hs : s < W) (hwo2 : wo ≠ some 2) :
    setT (match wo with
      | none => setT (bT rs wo ψ b₀ W s) 2 (W - s) false
      | some w => setT (setT (bT rs wo ψ b₀ W s) 2 (W - s) false) w (W - s - 1) (gRes rs ψ b₀ W s).1)
      2 (W - s - 1) (gRes rs ψ b₀ W s).2.2.2 = bT rs wo ψ b₀ W (s + 1) := by
  have hC : gC rs ψ b₀ W (s + 1) = (gRes rs ψ b₀ W s).2.2.2 := rfl
  obtain ⟨p, rfl⟩ : ∃ p, W = s + 1 + p := ⟨W - s - 1, by omega⟩
  have e1 : s + 1 + p - s = p + 1 := by omega
  have e2 : s + 1 + p - s - 1 = p := by omega
  have e3 : s + 1 + p - (s + 1) = p := by omega
  have e4 : ∀ i, i = p → s + 1 + p - 1 - i = s := by intro i h; omega
  have e5 : p + 1 - 1 = p := by omega
  funext k i
  cases wo with
  | none =>
    simp only [setT, bT, hC, e1, e2, e3, e5]
    split_ifs <;> first | rfl | (exfalso; omega) | simp_all
  | some w =>
    have hw2 : w ≠ 2 := fun e => hwo2 (by rw [e])
    simp only [setT, bT, hC, e1, e2, e3, e5, Option.some.injEq]
    split_ifs <;> first | rfl | (exfalso; omega) | (rw [e4 i (by omega)]) | simp_all
structure BwdAt (s : ℕ) (a : Abs) : Prop where
  T : a.T = bT rs wo ψ b₀ W s
  j : a.j = W - s
  ih : a.it.head = W - s
  il : a.it.cells.length = b₀.it.cells.length
  ic : ∀ i, a.it.cells.getD i false =
    if W - s ≤ i ∧ i < W then (gRes rs ψ b₀ W (W - 1 - i)).2.1 else gIb b₀ i
  dh : a.dt.head = W - s
  dl : a.dt.cells.length = b₀.dt.cells.length
  dc : ∀ i, a.dt.cells.getD i false =
    if W - s ≤ i ∧ i < W then (gRes rs ψ b₀ W (W - 1 - i)).2.2.1 else gDb b₀ i
  dy : a.dirty = b₀.dirty
  m : a.m = b₀.m
theorem bwd_closed (h2 : 2 ∉ rs) (hwo2 : wo ≠ some 2) (hj : b₀.j = W)
    (hih : b₀.it.head = W) (hdh : b₀.dt.head = W) (hil : W < b₀.it.cells.length)
    (hdl : W < b₀.dt.cells.length) :
    ∀ s, s ≤ W → BwdAt rs wo ψ b₀ W s ((bwdCol rs wo ψ)^[s] b₀) := by
  intro s
  induction s with
  | zero =>
    intro _
    refine ⟨?_, hj, hih, rfl, fun i => ?_, hdh, rfl, fun i => ?_, rfl, rfl⟩
    · funext k i
      simp only [bT, Nat.sub_zero]
      split_ifs <;> first | rfl | (subst_vars; rfl) | (exfalso; omega)
    · simp only [Nat.sub_zero]; rw [if_neg (by omega)]; rfl
    · simp only [Nat.sub_zero]; rw [if_neg (by omega)]; rfl
  | succ s ih =>
    intro hs
    have H := ih (by omega)
    rw [Function.iterate_succ_apply']
    set a := (bwdCol rs wo ψ)^[s] b₀
    have eit1 : tupd a.it none .left = ⟨a.it.cells, W - s - 1⟩ := by
      have : a.it = ⟨a.it.cells, a.it.head⟩ := rfl
      rw [this, tupd_left, set_getD_self' _ _ _ rfl, H.ih]
    have edt1 : tupd a.dt none .left = ⟨a.dt.cells, W - s - 1⟩ := by
      have : a.dt = ⟨a.dt.cells, a.dt.head⟩ := rfl
      rw [this, tupd_left, set_getD_self' _ _ _ rfl, H.dh]
    have hr : ψ (rs.map (fun k => (bwdPre a).T k (bwdPre a).j)) (bwdPre a).it.read (bwdPre a).dt.read
        (a.T 2 a.j) = gRes rs ψ b₀ W s := by
      have e1 : rs.map (fun k => (bwdPre a).T k (bwdPre a).j) = rs.map (fun k => b₀.T k (W - s - 1)) := by
        apply List.map_congr_left
        intro k hk
        have : k ≠ 2 := fun e => h2 (e ▸ hk)
        simp only [bwdPre, setT, H.T, H.j, bT, this]
        simp; intro _ _; omega
      have e2 : (bwdPre a).it.read = gIb b₀ (W - s - 1) := by
        simp only [bwdPre, eit1, IndexTape.read]; rw [H.ic, if_neg (by omega)]
      have e3 : (bwdPre a).dt.read = gDb b₀ (W - s - 1) := by
        simp only [bwdPre, edt1, IndexTape.read]; rw [H.dc, if_neg (by omega)]
      have e4 : a.T 2 a.j = gC rs ψ b₀ W s := by rw [H.T, H.j]; simp [bT]
      rw [e1, e2, e3, e4]; rfl
    simp only [bwdCol, hr]
    simp only [bwdColR, bwdPre, eit1, edt1, tupd_stay, Option.getD_some]
    refine ⟨?_, by dsimp only; first | omega | (rw [H.j]; omega), by dsimp only; omega, by simp [H.il], fun i => ?_, by dsimp only; omega, by simp [H.dl],
      fun i => ?_, H.dy, H.m⟩
    · rw [← bT_succ rs wo ψ b₀ W s (by omega) hwo2]
      simp only [wrT, H.T, H.j]
      cases wo <;> rfl
    · rw [getD_set_eq _ (W - s - 1) i _ (by rw [H.il]; omega), H.ic]
      split_ifs with q1 q2 q3 <;> first | rfl | (exfalso; omega) | (subst q1; rw [show W - 1 - (W - s - 1) = s by omega])
    · rw [getD_set_eq _ (W - s - 1) i _ (by rw [H.dl]; omega), H.dc]
      split_ifs with q1 q2 q3 <;> first | rfl | (exfalso; omega) | (subst q1; rw [show W - 1 - (W - s - 1) = s by omega])
end Bwd
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def finC (fo : Option ℕ) (g : Bool → Bool) (c : Bool) : Code :=
  .seq (stepC nS nS (some false) none) (.seq (wrOut fo (g c)) (setKC 0))
def initCar (t : View → Bool) : Code :=
  .seq (setKC 2) (.seq (brC t (stepC nS nS (some true) none) (stepC nS nS (some false) none)) (setKC 0))
def sweepOp (t : View → Bool) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (rsB : List ℕ)
    (woB : Option ℕ) (ψ : ColFn) (fo : Option ℕ) (g : Bool → Bool) : Code :=
  .seq (initCar t) (.seq (fwdLoop rs wo φ) (.seq (setKC 1) (.seq (bwdLoop rsB woB ψ)
    (.seq (setKC 2) (brC (fun v => v.cleanBit) (finC fo g true) (finC fo g false))))))
theorem initCar_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (t : View → Bool) (b : Bool)
    (ht : ∀ d, Repr B { a with k := 2 } d → t (d.view x) = b) :
    Hoare x (initCar t) (Repr B a) (Repr B { a with k := 0, T := setT a.T 2 a.j b }) 30 := by
  have h1 := setK_abs x B a hp 2
  have hp2 : Pos B { a with k := 2 } := ⟨by simp, hp.hj, hp.hB⟩
  have h2 := step_spec x B { a with k := 2 } hp2 nS nS (some b) none
  have h3 := brC_spec x B { a with k := 2 } hp2 t b ht (p := stepC nS nS (some true) none)
    (q := stepC nS nS (some false) none) (Q := Repr B (absStep { a with k := 2 } nS nS (some b) none))
    (n := 1) (by cases b <;> exact h2)
  have hp3 : Pos B (absStep { a with k := 2 } nS nS (some b) none) := ⟨by simp [absStep], hp.hj, hp.hB⟩
  have h4 := setK_abs x B _ hp3 0
  refine (Hoare.seq h1 (Hoare.seq h3 h4)).mono (fun _ h => h) (fun d hd => ?_) (by omega)
  convert hd using 2 <;> simp [absStep]
theorem finC_spec (x : List Bool) (B : ℕ) (a : Abs) (hp : Pos B a) (fo : Option ℕ)
    (hfo : ∀ k, fo = some k → k < 128) (g : Bool → Bool) (c : Bool) :
    Hoare x (finC fo g c) (Repr B a)
      (Repr B { a with k := 0, T := wrT { a with T := setT a.T a.k a.j false } fo (g c) }) 30 := by
  have h1 := step_spec x B a hp nS nS (some false) none
  have hp1 : Pos B (absStep a nS nS (some false) none) := ⟨by simp [absStep, hp.hk], hp.hj, hp.hB⟩
  obtain ⟨k', hk', h2⟩ := wrOut_spec x B _ hp1 fo (g c) hfo
  have hp2 : Pos B { absStep a nS nS (some false) none with k := k', T := wrT (absStep a nS nS (some false) none) fo (g c) } :=
    ⟨hk', hp.hj, hp.hB⟩
  have h3 := setK_abs x B _ hp2 0
  refine (Hoare.seq h1 (Hoare.seq h2 h3)).mono (fun _ h => h) (fun d hd => ?_) (by omega)
  convert hd using 2 <;> simp [absStep, wrT]
theorem fwdCol_T_other (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (a : Abs) (k i : ℕ) (hk : k ≠ 2)
    (hwo : wo ≠ some k) : (fwdCol rs wo φ a).T k i = a.T k i := by
  simp only [fwdCol, fwdColR, setT, wrT]
  cases wo with
  | none => simp [hk]
  | some w =>
    have : k ≠ w := fun e => hwo (by rw [e])
    simp [setT, hk, this]
theorem fwdIter_T_other (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (a : Abs) (k i : ℕ) (hk : k ≠ 2)
    (hwo : wo ≠ some k) : ∀ n, ((fwdCol rs wo φ)^[n] a).T k i = a.T k i := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', fwdCol_T_other _ _ _ _ _ _ hk hwo, ih]
def swA1 (a₀ : Abs) (b : Bool) : Abs := { a₀ with k := 0, T := setT a₀.T 2 a₀.j b }
def swA (W : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (a₀ : Abs) (b : Bool) : Abs :=
  (fwdCol rs wo φ)^[W] (swA1 a₀ b)
def swB (W : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (rsB : List ℕ) (woB : Option ℕ)
    (ψ : ColFn) (a₀ : Abs) (b : Bool) : Abs :=
  (bwdCol rsB woB ψ)^[W] { swA W rs wo φ a₀ b with k := 1 }
def swF (W : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (rsB : List ℕ) (woB : Option ℕ)
    (ψ : ColFn) (fo : Option ℕ) (g : Bool → Bool) (a₀ : Abs) (b : Bool) : Abs :=
  let Bf := swB W rs wo φ rsB woB ψ a₀ b
  { Bf with k := 0, T := wrT { Bf with T := setT Bf.T 2 Bf.j false } fo (g (Bf.T 2 Bf.j)) }
theorem bwdLoop_spec' (x : List Bool) (B : ℕ) (rs : List ℕ) (wo : Option ℕ) (ψ : ColFn)
    (hrs : ∀ k ∈ rs, k < 128) (hwo : ∀ k, wo = some k → k < 128) (hwo1 : wo ≠ some 1)
    (a₀ : Abs) (h₀ : BG a₀) (n : ℕ) (hn : a₀.j = n) (hB : 512 * (n + 2) ≤ B) :
    Hoare x (bwdLoop rs wo ψ) (Repr B a₀) (Repr B ((bwdCol rs wo ψ)^[n] a₀))
      (4 * P n + n * (85 + 15 * rs.length) + 1) := by
  subst hn; exact bwdLoop_spec x B rs wo ψ hrs hwo hwo1 a₀ h₀ hB
theorem sweepOp_spec (x : List Bool) (B W M : ℕ) (t : View → Bool) (rs : List ℕ) (wo : Option ℕ)
    (φ : ColFn) (rsB : List ℕ) (woB : Option ℕ) (ψ : ColFn) (fo : Option ℕ) (g : Bool → Bool)
    (hrs : ∀ k ∈ rs, k < 128) (hwo : ∀ k, wo = some k → k < 128) (hwo0 : wo ≠ some 0)
    (hwo1 : wo ≠ some 1)
    (hrsB : ∀ k ∈ rsB, k < 128) (hwoB : ∀ k, woB = some k → k < 128) (hwoB1 : woB ≠ some 1)
    (hfo : ∀ k, fo = some k → k < 128)
    (hM : ∀ j, j < W → ∀ m, m ≤ M → j < 2 ^ m → incM m j ≤ M) (hB : 512 * (W + 2) ≤ B)
    (a₀ : Abs) (hk : a₀.k = 0) (hj : a₀.j = 0) (hm1 : 1 ≤ a₀.m) (hmM : a₀.m ≤ M)
    (hruler : ∀ i, a₀.T 0 i = decide (i < W)) (horig : ∀ i, a₀.T 1 i = decide (i = 0))
    (b : Bool) (ht : ∀ d, Repr B { a₀ with k := 2 } d → t (d.view x) = b) :
    Hoare x (sweepOp t rs wo φ rsB woB ψ fo g) (Repr B a₀)
      (Repr B (swF W rs wo φ rsB woB ψ fo g a₀ b))
      (W * (189 + 15 * (rs.length + rsB.length + 1)) + 100) := by
  have hp0 : Pos B a₀ := ⟨by omega, by rw [hj]; exact Nat.one_le_two_pow, by rw [hj]; omega⟩
  have h1 := initCar_spec x B a₀ hp0 t b ht
  have hFG : FG W M (swA1 a₀ b) := by
    refine ⟨rfl, hm1, hmM, by simp [swA1, hj], by simp [swA1, hj], fun i => ?_⟩
    simp [swA1, setT, hruler]
  have h2 := fwdLoop_spec x B W M rs wo φ hrs hwo hwo0 hM hB (swA1 a₀ b) hFG
  have hj1 : (swA1 a₀ b).j = 0 := by simp [swA1, hj]
  rw [hj1, Nat.sub_zero] at h2
  obtain ⟨hA, hAj⟩ := fwd_iter W M rs wo φ hwo0 hM (swA1 a₀ b) hFG W (by rw [hj1]; omega)
  rw [hj1, Nat.zero_add] at hAj
  change FG W M (swA W rs wo φ a₀ b) at hA
  change (swA W rs wo φ a₀ b).j = W at hAj
  change Hoare x _ _ (Repr B (swA W rs wo φ a₀ b)) _ at h2
  have hpA : Pos B (swA W rs wo φ a₀ b) := ⟨by rw [hA.k0]; omega, hA.jm, by rw [hAj]; omega⟩
  have h3 := setK_abs x B _ hpA 1
  have hBG : BG { swA W rs wo φ a₀ b with k := 1 } := ⟨rfl, hA.jm, fun i => by
    show ((fwdCol rs wo φ)^[W] (swA1 a₀ b)).T 1 i = _
    rw [fwdIter_T_other _ _ _ _ _ _ (by omega) hwo1]; simp [swA1, setT, horig]⟩
  have h4 := bwdLoop_spec' x B rsB woB ψ hrsB hwoB hwoB1 { swA W rs wo φ a₀ b with k := 1 } hBG W hAj
    (by omega)
  change Hoare x _ _ (Repr B (swB W rs wo φ rsB woB ψ a₀ b)) _ at h4
  obtain ⟨hBf, hBfj, hBfm⟩ := bwd_iter rsB woB ψ hwoB1 { swA W rs wo φ a₀ b with k := 1 } hBG W
  change BG (swB W rs wo φ rsB woB ψ a₀ b) at hBf
  change (swB W rs wo φ rsB woB ψ a₀ b).j = (swA W rs wo φ a₀ b).j - W at hBfj
  rw [hAj, Nat.sub_self] at hBfj
  have hpB : Pos B (swB W rs wo φ rsB woB ψ a₀ b) := ⟨by rw [hBf.k1]; omega, hBf.jm, by rw [hBfj]; omega⟩
  have h5 := setK_abs x B _ hpB 2
  have hpB2 : Pos B { swB W rs wo φ rsB woB ψ a₀ b with k := 2 } :=
    ⟨by simp, hBf.jm, by simp; rw [hBfj]; omega⟩
  have h6 := brC_spec x B _ hpB2 (fun v => v.cleanBit)
    ((swB W rs wo φ rsB woB ψ a₀ b).T 2 (swB W rs wo φ rsB woB ψ a₀ b).j)
    (fun d hd => view_cleanBit x hd hpB2) (p := finC fo g true) (q := finC fo g false)
    (Q := Repr B (swF W rs wo φ rsB woB ψ fo g a₀ b)) (n := 30) (by
      have := finC_spec x B _ hpB2 fo hfo g
        ((swB W rs wo φ rsB woB ψ a₀ b).T 2 (swB W rs wo φ rsB woB ψ a₀ b).j)
      rw [show ∀ c : Bool, (if c then finC fo g true else finC fo g false) = finC fo g c from
        fun c => by cases c <;> rfl]
      exact this)
  refine (Hoare.seq h1 (Hoare.seq h2 (Hoare.seq h3 (Hoare.seq h4 (Hoare.seq h5 h6))))).mono
    (fun _ h => h) (fun _ h => h) ?_
  have hP := P_le W
  have e2 : W * (189 + 15 * (rs.length + rsB.length + 1)) =
      W * (96 + 15 * (rs.length + 1)) + W * (85 + 15 * rsB.length) + 8 * W := by ring
  simp only [P, Finset.range_zero, Finset.sum_empty] at *
  rw [e2]
  have : ∑ i ∈ Finset.range W, tO i ≤ W := hP
  omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def trB : ColFn := fun _ ib db c => (false, ib, db, c)
theorem gC_tr (b₀ : Abs) (W : ℕ) : ∀ s, gC [] trB b₀ W s = b₀.T 2 W := by
  intro s
  induction s with
  | zero => rfl
  | succ s ih => simp only [gC, trB]; exact ih
structure SwRes (W : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (fo : Option ℕ) (g : Bool → Bool)
    (a₀ : Abs) (b : Bool) (F : Abs) : Prop where
  k : F.k = 0
  j : F.j = 0
  m : F.m = (swA W rs wo φ a₀ b).m
  T : ∀ k i, F.T k i = if k = 2 then false
    else if fo = some k ∧ i = 0 then g (fC rs φ (swA1 a₀ b) W)
    else if wo = some k ∧ i < W then (fRes rs φ (swA1 a₀ b) i).1 else a₀.T k i
  ih : F.it.head = 0
  il : F.it.cells.length = a₀.it.cells.length
  ic : ∀ i, F.it.cells.getD i false =
    if i < W then (fRes rs φ (swA1 a₀ b) i).2.1 else a₀.it.cells.getD i false
  dh : F.dt.head = 0
  dl : F.dt.cells.length = a₀.dt.cells.length
  dc : ∀ i, F.dt.cells.getD i false =
    if i < W then (fRes rs φ (swA1 a₀ b) i).2.2.1 else a₀.dt.cells.getD i false
  dy : F.dirty = a₀.dirty
theorem swF_closed (W : ℕ) (rs : List ℕ) (wo : Option ℕ) (φ : ColFn) (fo : Option ℕ)
    (g : Bool → Bool) (h2 : 2 ∉ rs) (hwo2 : wo ≠ some 2) (hfo2 : fo ≠ some 2)
    (a₀ : Abs) (b : Bool) (hj : a₀.j = 0) (hih : a₀.it.head = 0) (hdh : a₀.dt.head = 0)
    (hil : W < a₀.it.cells.length) (hdl : W < a₀.dt.cells.length) (hT2 : ∀ i, a₀.T 2 i = false) :
    SwRes W rs wo φ fo g a₀ b (swF W rs wo φ [] none trB fo g a₀ b) := by
  have hj1 : (swA1 a₀ b).j = 0 := by simp [swA1, hj]
  have HF := fwd_closed rs wo φ (swA1 a₀ b) W h2 hwo2 hj1 hih hdh hil hdl W le_rfl
  change FwdAt rs wo φ (swA1 a₀ b) W (swA W rs wo φ a₀ b) at HF
  have HB := bwd_closed [] none trB { swA W rs wo φ a₀ b with k := 1 } W (by simp) (by simp) HF.j HF.ih HF.dh
    (by simp; rw [HF.il]; exact hil) (by simp; rw [HF.dl]; exact hdl) W le_rfl
  change BwdAt [] none trB { swA W rs wo φ a₀ b with k := 1 } W W (swB W rs wo φ [] none trB a₀ b) at HB
  have hBj : (swB W rs wo φ [] none trB a₀ b).j = 0 := by rw [HB.j]; simp
  have hB2 : ∀ i, (swB W rs wo φ [] none trB a₀ b).T 2 i =
      if i = 0 then fC rs φ (swA1 a₀ b) W else false := by
    intro i
    rw [HB.T]; simp only [bT, Nat.sub_self, if_true]
    rw [gC_tr]
    simp only [HF.T, fT, lt_irrefl, if_false, true_and, if_true]
    by_cases hi : i = 0
    · simp [hi]
    · rw [if_neg hi, if_neg hi]
      by_cases hiW : i ≤ W
      · rw [if_pos ⟨by omega, hiW⟩]
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        simp [swA1, setT, hT2, hj]; omega
  have hBk : ∀ k i, k ≠ 2 → (swB W rs wo φ [] none trB a₀ b).T k i =
      if wo = some k ∧ i < W then (fRes rs φ (swA1 a₀ b) i).1 else a₀.T k i := by
    intro k i hk
    rw [HB.T]; simp only [bT, hk, if_false, reduceCtorEq, false_and]
    simp only [HF.T, fT, hk, if_false, false_and]
    by_cases hi : i < W
    · simp only [hi, true_and, if_true]
      by_cases hw : wo = some k <;> simp [hw, swA1, setT, hk]
    · simp only [hi, false_and, if_false]; simp [swA1, setT, hk]
  refine ⟨rfl, hBj, HB.m, fun k i => ?_, ?_, ?_, fun i => ?_, ?_, ?_, fun i => ?_, ?_⟩
  · simp only [swF, wrT, hBj]
    by_cases hk : k = 2
    · subst hk
      cases fo with
      | none => by_cases hi : i = 0 <;> simp [setT, hi, hB2]
      | some f =>
        have : (2 : ℕ) ≠ f := fun e => hfo2 (by rw [e])
        by_cases hi : i = 0 <;> simp [setT, this, hi, hB2]
    · rw [if_neg hk]
      cases fo with
      | none => simp [setT, hk, hBk k i hk]
      | some f =>
        by_cases hkf : k = f
        · subst hkf
          by_cases hi : i = 0
          · subst hi; simp [setT, hB2, hk]
          · simp [setT, hi, hBk k i hk]
        · simp [setT, hk, hkf, Ne.symm hkf, hBk k i hk]
  · simp only [swF]; rw [HB.ih]; simp
  · simp only [swF]; rw [HB.il]; simp [HF.il, swA1]
  · simp only [swF]; rw [HB.ic]
    by_cases hi : i < W
    · rw [if_pos ⟨by omega, hi⟩]
      simp only [gRes, trB, gIb]
      rw [show W - (W - 1 - i) - 1 = i by omega]
      rw [HF.ic, if_pos hi, if_pos hi]
    · rw [if_neg (by omega)]; simp only [gIb]; rw [HF.ic, if_neg hi, if_neg hi]; simp [fIb, swA1]
  · simp only [swF]; rw [HB.dh]; simp
  · simp only [swF]; rw [HB.dl]; simp [HF.dl, swA1]
  · simp only [swF]; rw [HB.dc]
    by_cases hi : i < W
    · rw [if_pos ⟨by omega, hi⟩]
      simp only [gRes, trB, gDb]
      rw [show W - (W - 1 - i) - 1 = i by omega]
      rw [HF.dc, if_pos hi, if_pos hi]
    · rw [if_neg (by omega)]; simp only [gDb]; rw [HF.dc, if_neg hi, if_neg hi]; simp [fDb, swA1]
  · simp only [swF]; rw [HB.dy, HF.dy]; rfl
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
def pB (W S : ℕ) : ℕ := cAddr 127 (W + S + 2)
theorem pB_lt (W S : ℕ) : pB W S < peakBound W S := by unfold pB peakBound; omega
theorem peak_iff {c W S : ℕ} : c < peakBound W S ↔ c ≤ pB W S := by unfold pB peakBound; omega
def absOf (W : ℕ) (st : St) (m : ℕ) : Abs :=
  { T := trackBit W st, k := 0, j := 0, m := m, it := ⟨natBits (W + 1) st.ia, 0⟩,
    dt := ⟨natBits (W + 1) st.da, 0⟩, dirty := st.dirty }
theorem rel_repr {W S : ℕ} {st : St} {d : DC} (h : Rel W S st d) :
    ∃ m, 1 ≤ m ∧ m ≤ mBound W S ∧ Repr (pB W S) (absOf W st m) d := by
  obtain ⟨m, h1, h2, h3⟩ := h.ca
  exact ⟨m, h1, h2, ⟨h.ia, h3, h.da, by rw [h.clean, encClean_eq]; rfl, h.dirty, peak_iff.mp h.peak⟩⟩
theorem repr_rel {W S : ℕ} {st : St} {m : ℕ} {d : DC} (hW : 4 ≤ W) (hw : ∀ i, st.w i < 2 ^ W)
    (hia : st.ia < 2 ^ W) (hda : st.da < 2 ^ W) (hs : st.stk.length ≤ S) (hf : ∀ f ∈ st.stk, f < 16)
    (hm1 : 1 ≤ m) (hmM : m ≤ mBound W S) (h : Repr (pB W S) (absOf W st m) d) : Rel W S st d :=
  ⟨hW, hw, hia, hda, hs, hf, by rw [h.cl, encClean_eq]; rfl, ⟨m, hm1, hmM, h.ci⟩, h.it, h.dt, h.dy, peak_iff.mpr h.pk⟩
theorem tape_eq {t : IndexTape} {c : List Bool} {h : ℕ} (hc : t.cells = c) (hh : t.head = h) :
    t = ⟨c, h⟩ := by cases t; simp_all
theorem abs_eq {F : Abs} {W : ℕ} {st : St} (hT : ∀ k i, F.T k i = trackBit W st k i) (hk : F.k = 0)
    (hj : F.j = 0) (hit : F.it = ⟨natBits (W + 1) st.ia, 0⟩) (hdt : F.dt = ⟨natBits (W + 1) st.da, 0⟩)
    (hdy : F.dirty = st.dirty) : F = absOf W st F.m := by
  obtain ⟨T, k, j, m, it, dt, dirty⟩ := F
  simp only at hk hj hit hdt hdy hT
  subst hk hj hit hdt hdy
  have : T = trackBit W st := funext fun k => funext fun i => hT k i
  subst this; rfl
theorem mBound_inc (W S : ℕ) (j m : ℕ) (hj : j + 1 ≤ W + S + 2) (hm : m ≤ mBound W S) (hjm : j < 2 ^ m) :
    incM m j ≤ mBound W S := by
  by_cases h : incM m j = m
  · rw [h]; exact hm
  · have h1 := incM_eq m j h
    have h2 := (incM_le m j).2
    have : m ≤ Nat.log 2 (W + S + 2) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    unfold mBound; omega
theorem peak_ge (W S : ℕ) : 512 * (W + S + 2) ≤ pB W S := by
  unfold pB cAddr; omega
theorem opCost_ge (W S : ℕ) (n : ℕ) (hn : n ≤ 3) :
    W * (189 + 15 * (n + 1)) + 100 ≤ opCost W S := by
  unfold opCost
  have h1 : W * (189 + 15 * (n + 1)) ≤ W * 250 := Nat.mul_le_mul_left _ (by omega)
  omega
def swCost (W S r : ℕ) : ℕ := W * (189 + 15 * (r + 1)) + 100
theorem sweep_relc (x : List Bool) (W S : ℕ) (st st' : St) (t : View → Bool) (rs : List ℕ)
    (wo : Option ℕ) (φ : ColFn) (fo : Option ℕ) (g : Bool → Bool)
    (hrs : ∀ k ∈ rs, 3 ≤ k ∧ k < 128) (hrsl : rs.length ≤ 3)
    (hwo : ∀ k, wo = some k → 3 ≤ k ∧ k < 128) (hfo : ∀ k, fo = some k → 3 ≤ k ∧ k < 128)
    (b : Bool) (ht : ∀ m d, Repr (pB W S) { absOf W st m with k := 2 } d → t (d.view x) = b)
    (hT : ∀ m k i, k ≠ 2 →
      (if fo = some k ∧ i = 0 then g (fC rs φ (swA1 (absOf W st m) b) W)
      else if wo = some k ∧ i < W then (fRes rs φ (swA1 (absOf W st m) b) i).1
      else trackBit W st k i) = trackBit W st' k i)
    (hIA : ∀ m i, i < W →
      (fRes rs φ (swA1 (absOf W st m) b) i).2.1 = st'.ia.testBit i)
    (hDA : ∀ m i, i < W →
      (fRes rs φ (swA1 (absOf W st m) b) i).2.2.1 = st'.da.testBit i)
    (hiaW : st'.ia < 2 ^ W) (hdaW : st'.da < 2 ^ W)
    (hw : ∀ i, st'.w i < 2 ^ W) (hstk : st'.stk = st.stk) (hdy : st'.dirty = st.dirty)
    (d : DC) (hr : Rel W S st d) :
    ∃ d' n, Exec x (sweepOp t rs wo φ [] none trB fo g) d d' n ∧ Rel W S st' d' ∧
      n ≤ swCost W S rs.length := by
  obtain ⟨m, hm1, hmM, hd⟩ := rel_repr hr
  have hW := hr.W_pos
  set a₀ := absOf W st m with ha₀
  have hsp := sweepOp_spec x (pB W S) W (mBound W S) t rs wo φ [] none trB fo g
    (fun k hk => (hrs k hk).2) (fun k hk => (hwo k hk).2)
    (fun h => by have := hwo 0 h; omega) (fun h => by have := hwo 1 h; omega)
    (by simp) (by simp) (by simp) (fun k hk => (hfo k hk).2)
    (fun j hj m hm hjm => mBound_inc W S j m (by omega) hm hjm) (by have := peak_ge W S; omega)
    a₀ rfl rfl hm1 hmM (fun i => by simp [a₀, absOf, trackBit])
    (fun i => by simp [a₀, absOf, trackBit]) b (ht m)
  obtain ⟨d', n, he, hq, hn⟩ := hsp d hd
  have hC := swF_closed W rs wo φ fo g (fun h => by have := hrs 2 h; omega)
    (fun h => by have := hwo 2 h; omega) (fun h => by have := hfo 2 h; omega) a₀ b rfl rfl rfl
    (by simp [a₀, absOf]) (by simp [a₀, absOf]) (fun i => by simp [a₀, absOf, trackBit])
  set F := swF W rs wo φ [] none trB fo g a₀ b
  have hFm : 1 ≤ F.m ∧ F.m ≤ mBound W S := by
    rw [hC.m]
    have hFG : FG W (mBound W S) (swA1 a₀ b) := by
      refine ⟨rfl, hm1, hmM, by simp [swA1, a₀, absOf], by simp [swA1, a₀, absOf], fun i => ?_⟩
      simp [swA1, setT, a₀, absOf, trackBit]
    obtain ⟨h1, _⟩ := fwd_iter W (mBound W S) rs wo φ (fun h => by have := hwo 0 h; omega)
      (fun j hj m hm hjm => mBound_inc W S j m (by omega) hm hjm) (swA1 a₀ b) hFG W
      (by simp [swA1, a₀, absOf])
    exact ⟨h1.m1, h1.mM⟩
  have hFeq : F = absOf W st' F.m := by
    refine abs_eq (fun k i => ?_) hC.k hC.j ?_ ?_ (by rw [hC.dy, hdy]; rfl)
    · rw [hC.T]
      by_cases hk : k = 2
      · subst hk; simp [trackBit]
      · rw [if_neg hk, ← hT m k i hk]; rfl
    · refine tape_eq ?_ hC.ih
      refine natBits_ext (by rw [hC.il]; simp [a₀, absOf]) (fun i hi => ?_)
      rw [hC.ic]
      by_cases hiW : i < W
      · rw [if_pos hiW, hIA m i hiW]
      · rw [if_neg hiW]
        have : i = W := by omega
        subst this
        simp only [a₀, absOf, natBits_getD]
        simp [Nat.testBit_lt_two_pow (show st.ia < 2 ^ i from hr.ok_ia),
          Nat.testBit_lt_two_pow hiaW]
    · refine tape_eq ?_ hC.dh
      refine natBits_ext (by rw [hC.dl]; simp [a₀, absOf]) (fun i hi => ?_)
      rw [hC.dc]
      by_cases hiW : i < W
      · rw [if_pos hiW, hDA m i hiW]
      · rw [if_neg hiW]
        have : i = W := by omega
        subst this
        simp only [a₀, absOf, natBits_getD]
        simp [Nat.testBit_lt_two_pow (show st.da < 2 ^ i from hr.ok_da),
          Nat.testBit_lt_two_pow hdaW]
  refine ⟨d', n, he, ?_, by simpa [swCost] using hn⟩
  rw [hFeq] at hq
  exact repr_rel hW hw hiaW hdaW (by rw [hstk]; exact hr.ok_stk) (by rw [hstk]; exact hr.ok_frames)
    hFm.1 hFm.2 hq
theorem sweep_rel (x : List Bool) (W S : ℕ) (st st' : St) (t : View → Bool) (rs : List ℕ)
    (wo : Option ℕ) (φ : ColFn) (fo : Option ℕ) (g : Bool → Bool)
    (hrs : ∀ k ∈ rs, 3 ≤ k ∧ k < 128) (hrsl : rs.length ≤ 3)
    (hwo : ∀ k, wo = some k → 3 ≤ k ∧ k < 128) (hfo : ∀ k, fo = some k → 3 ≤ k ∧ k < 128)
    (b : Bool) (ht : ∀ m d, Repr (pB W S) { absOf W st m with k := 2 } d → t (d.view x) = b)
    (hT : ∀ m k i, k ≠ 2 →
      (if fo = some k ∧ i = 0 then g (fC rs φ (swA1 (absOf W st m) b) W)
      else if wo = some k ∧ i < W then (fRes rs φ (swA1 (absOf W st m) b) i).1
      else trackBit W st k i) = trackBit W st' k i)
    (hIA : ∀ m i, i < W →
      (fRes rs φ (swA1 (absOf W st m) b) i).2.1 = st'.ia.testBit i)
    (hDA : ∀ m i, i < W →
      (fRes rs φ (swA1 (absOf W st m) b) i).2.2.1 = st'.da.testBit i)
    (hiaW : st'.ia < 2 ^ W) (hdaW : st'.da < 2 ^ W)
    (hw : ∀ i, st'.w i < 2 ^ W) (hstk : st'.stk = st.stk) (hdy : st'.dirty = st.dirty)
    (d : DC) (hr : Rel W S st d) :
    ∃ d' n, Exec x (sweepOp t rs wo φ [] none trB fo g) d d' n ∧ Rel W S st' d' ∧
      n ≤ opCost W S := by
  obtain ⟨d', n, he, hq, hn⟩ := sweep_relc x W S st st' t rs wo φ fo g hrs hrsl hwo hfo b ht hT hIA hDA hiaW hdaW
    hw hstk hdy d hr
  exact ⟨d', n, he, hq, le_trans hn (opCost_ge W S rs.length hrsl)⟩
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
def maj (a b c : Bool) : Bool := (a && b) || (a && c) || (b && c)
theorem maj_toNat (a b c : Bool) : (maj a b c).toNat = (a.toNat + b.toNat + c.toNat) / 2 := by
  cases a <;> cases b <;> cases c <;> rfl
def cc (x y : ℕ) (c : Bool) : ℕ → Bool
  | 0 => c
  | i + 1 => maj (x.testBit i) (y.testBit i) (cc x y c i)
theorem testBit0 (x : ℕ) : x.testBit 0 = decide (x % 2 = 1) := by
  rw [Nat.testBit_zero]
theorem toNat_testBit0 (x : ℕ) : (x.testBit 0).toNat = x % 2 := by
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [Nat.testBit_zero, h]
theorem cc_shift (x y : ℕ) (c : Bool) (i : ℕ) :
    cc x y c (i + 1) = cc (x / 2) (y / 2) (maj (x.testBit 0) (y.testBit 0) c) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    show maj (x.testBit (i + 1)) (y.testBit (i + 1)) (cc x y c (i + 1)) = _
    rw [ih, Nat.testBit_add_one, Nat.testBit_add_one]; rfl
theorem add_testBit (i : ℕ) : ∀ (x y : ℕ) (c : Bool),
    (x + y + c.toNat).testBit i = xor (x.testBit i) (xor (y.testBit i) (cc x y c i)) := by
  induction i with
  | zero =>
    intro x y c
    simp only [cc, testBit0]
    rcases Nat.mod_two_eq_zero_or_one x with h1 | h1 <;> rcases Nat.mod_two_eq_zero_or_one y with h2 | h2 <;>
      cases c <;> simp [h1, h2, Nat.add_mod]
  | succ i ih =>
    intro x y c
    have hd : (x + y + c.toNat) / 2 = x / 2 + y / 2 + (maj (x.testBit 0) (y.testBit 0) c).toNat := by
      rw [maj_toNat, toNat_testBit0, toNat_testBit0]
      have := Bool.toNat_le c
      omega
    rw [Nat.testBit_add_one, hd, ih, cc_shift, Nat.testBit_add_one x, Nat.testBit_add_one y]
theorem cc_out (W : ℕ) : ∀ (x y : ℕ) (c : Bool),
    cc x y c W = decide (2 ^ W ≤ x % 2 ^ W + y % 2 ^ W + c.toNat) := by
  induction W with
  | zero => intro x y c; cases c <;> simp [cc, Nat.mod_one]
  | succ W ih =>
    intro x y c
    rw [cc_shift, ih]
    have hx : x % 2 ^ (W + 1) = x % 2 + 2 * (x / 2 % 2 ^ W) := by rw [pow_succ', Nat.mod_mul]
    have hy : y % 2 ^ (W + 1) = y % 2 + 2 * (y / 2 % 2 ^ W) := by rw [pow_succ', Nat.mod_mul]
    rw [hx, hy, maj_toNat, toNat_testBit0, toNat_testBit0, pow_succ]
    have := Bool.toNat_le c
    have h1 := Nat.mod_lt x (show 0 < 2 by norm_num)
    have h2 := Nat.mod_lt y (show 0 < 2 by norm_num)
    apply decide_eq_decide.mpr
    omega
theorem comp_testBit (W y i : ℕ) (hy : y < 2 ^ W) :
    (2 ^ W - 1 - y).testBit i = (decide (i < W) && !y.testBit i) := by
  rw [Nat.sub_sub, Nat.add_comm 1 y]; exact Nat.testBit_two_pow_sub_succ hy i
def oc (x : ℕ) : ℕ → Bool
  | 0 => false
  | i + 1 => oc x i || x.testBit i
theorem oc_eq (x : ℕ) : ∀ W, oc x W = decide (x % 2 ^ W ≠ 0) := by
  intro W
  induction W with
  | zero => simp [oc, Nat.mod_one]
  | succ W ih =>
    simp only [oc, ih]
    rw [Nat.mod_pow_succ, Nat.testBit_eq_decide_div_mod_eq]
    have h2 := Nat.mod_lt (x / 2 ^ W) (show 0 < 2 by norm_num)
    by_cases h : x % 2 ^ W = 0 <;> by_cases h' : x / 2 ^ W % 2 = 1 <;> simp [h, h'] <;> omega
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem trackBit_word (W : ℕ) (st : St) (a : Wd) (i : ℕ) :
    trackBit W st (16 + a.val) i = (decide (i < W) && (st.w a).testBit i) := by
  have h : 16 + a.val < 128 := by omega
  unfold trackBit
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
    if_neg (by omega), dif_pos h]
  congr 3; ext; simp
theorem trackBit_set (W : ℕ) (st : St) (d : Wd) (v : ℕ) (k i : ℕ) :
    trackBit W (st.set d v) k i =
      if k = 16 + d.val then (decide (i < W) && v.testBit i) else trackBit W st k i := by
  by_cases hk : k = 16 + d.val
  · subst hk; rw [if_pos rfl, trackBit_word]; simp [St.set]
  · rw [if_neg hk]
    unfold trackBit
    split_ifs with h0 h1 h2 h3 h4 h5 h6 <;> try rfl
    simp only [St.set]
    rw [Function.update_of_ne]
    intro e; apply hk; rw [← e]; simp; omega
def colIn (W : ℕ) (st : St) (rs : List ℕ) (i : ℕ) : List Bool := rs.map (fun k => trackBit W st k i)
theorem swA1_T (W : ℕ) (st : St) (m : ℕ) (b : Bool) (k i : ℕ) (hk : k ≠ 2) :
    (swA1 (absOf W st m) b).T k i = trackBit W st k i := by
  simp [swA1, absOf, setT, hk]
theorem fIb_absOf (W : ℕ) (st : St) (m : ℕ) (b : Bool) (i : ℕ) (hi : i < W + 1) :
    fIb (swA1 (absOf W st m) b) i = st.ia.testBit i := by
  simp only [fIb, swA1, absOf]; rw [natBits_getD]; simp [hi]
theorem fDb_absOf (W : ℕ) (st : St) (m : ℕ) (b : Bool) (i : ℕ) (hi : i < W + 1) :
    fDb (swA1 (absOf W st m) b) i = st.da.testBit i := by
  simp only [fDb, swA1, absOf]; rw [natBits_getD]; simp [hi]
theorem map_absOf (W : ℕ) (st : St) (m : ℕ) (b : Bool) (rs : List ℕ) (h2 : 2 ∉ rs) (i : ℕ) :
    rs.map (fun k => (swA1 (absOf W st m) b).T k i) = colIn W st rs i := by
  apply List.map_congr_left
  intro k hk
  exact swA1_T W st m b k i (fun e => h2 (e ▸ hk))
theorem fC_absOf (W : ℕ) (st : St) (m : ℕ) (b : Bool) (rs : List ℕ) (φ : ColFn) (h2 : 2 ∉ rs)
    (κ : ℕ → Bool) (hκ0 : κ 0 = b)
    (hκ : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.2 = κ (i + 1)) :
    ∀ i, i ≤ W → fC rs φ (swA1 (absOf W st m) b) i = κ i := by
  intro i
  induction i with
  | zero => intro _; simp [fC, swA1, absOf, setT, hκ0]
  | succ i ih =>
    intro hi
    simp only [fC]
    rw [map_absOf W st m b rs h2, fIb_absOf W st m b i (by omega), fDb_absOf W st m b i (by omega),
      ih (by omega), hκ i (by omega)]
theorem fRes_absOf (W : ℕ) (st : St) (m : ℕ) (b : Bool) (rs : List ℕ) (φ : ColFn) (h2 : 2 ∉ rs)
    (κ : ℕ → Bool) (hκ0 : κ 0 = b)
    (hκ : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.2 = κ (i + 1))
    (i : ℕ) (hi : i < W) :
    fRes rs φ (swA1 (absOf W st m) b) i = φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i) := by
  simp only [fRes]
  rw [map_absOf W st m b rs h2, fIb_absOf W st m b i (by omega), fDb_absOf W st m b i (by omega),
    fC_absOf W st m b rs φ h2 κ hκ0 hκ i (by omega)]
theorem wordop_relc (x : List Bool) (W S : ℕ) (st : St) (t : View → Bool) (rs : List ℕ) (φ : ColFn)
    (dd : Wd) (fz : Bool) (g : Bool → Bool) (v : ℕ) (hv : v < 2 ^ W)
    (hrs : ∀ k ∈ rs, 16 ≤ k ∧ k < 128) (hrsl : rs.length ≤ 3)
    (b : Bool) (ht : ∀ m d, Repr (pB W S) { absOf W st m with k := 2 } d → t (d.view x) = b)
    (κ : ℕ → Bool) (hκ0 : κ 0 = b)
    (hκ : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.2 = κ (i + 1))
    (hout : ∀ i, i < W → (fz = true → i ≠ 0) →
      (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).1 = v.testBit i)
    (hfin : fz = true → g (κ W) = v.testBit 0)
    (hib : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.1 = st.ia.testBit i)
    (hdb : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.1 = st.da.testBit i)
    (d : DC) (hr : Rel W S st d) :
    ∃ d' n, Exec x (sweepOp t rs (some (16 + dd.val)) φ [] none trB
      (if fz then some (16 + dd.val) else none) g) d d' n ∧ Rel W S (st.set dd v) d' ∧
        n ≤ swCost W S rs.length := by
  have h2 : 2 ∉ rs := fun h => by have := hrs 2 h; omega
  have hW := hr.W_pos
  refine sweep_relc x W S st (st.set dd v) t rs (some (16 + dd.val)) φ _ g
    (fun k hk => ⟨by have := hrs k hk; omega, (hrs k hk).2⟩) hrsl
    (fun k hk => by cases hk; omega) (fun k hk => by cases fz <;> simp at hk; omega) b ht
    (fun m k i hk => ?_) (fun m i hi => ?_) (fun m i hi => ?_) hr.ok_ia hr.ok_da
    (fun i => ?_) rfl rfl d hr
  · rw [trackBit_set]
    have hres := fRes_absOf W st m b rs φ h2 κ hκ0 hκ
    have hfC := fC_absOf W st m b rs φ h2 κ hκ0 hκ W le_rfl
    by_cases hkd : k = 16 + dd.val
    · subst hkd
      rw [if_pos rfl]
      cases fz with
      | true =>
        by_cases hi0 : i = 0
        · subst hi0; simp only [if_pos, and_self, if_true]; rw [hfC, hfin rfl]; simp; omega
        · simp only [if_true, hi0, and_false, if_false, true_and]
          by_cases hiW : i < W
          · rw [if_pos hiW, hres i hiW, hout i hiW (fun _ => hi0)]; simp [hiW]
          · rw [if_neg hiW, trackBit_word]; simp [hiW]
      | false =>
        simp only [Bool.false_eq_true, if_false, reduceCtorEq, false_and, true_and]
        by_cases hiW : i < W
        · rw [if_pos hiW, hres i hiW, hout i hiW (fun h => by cases h)]; simp [hiW]
        · rw [if_neg hiW, trackBit_word]; simp [hiW]
    · rw [if_neg hkd]
      have e1 : ¬ ((if fz then some (16 + dd.val) else none) = some k ∧ i = 0) := by
        cases fz <;> simp; intro e; exact absurd e.symm hkd
      have e2 : ¬ (some (16 + dd.val) = some k ∧ i < W) := by
        simp; intro e; exact absurd e.symm hkd
      rw [if_neg e1, if_neg e2]
  · rw [fRes_absOf W st m b rs φ h2 κ hκ0 hκ i hi, hib i hi]; rfl
  · rw [fRes_absOf W st m b rs φ h2 κ hκ0 hκ i hi, hdb i hi]; rfl
  · simp only [St.set]
    by_cases hi : i = dd
    · subst hi; simp [hv]
    · rw [Function.update_of_ne hi]; exact hr.ok_w i
theorem wordop_rel (x : List Bool) (W S : ℕ) (st : St) (t : View → Bool) (rs : List ℕ) (φ : ColFn)
    (dd : Wd) (fz : Bool) (g : Bool → Bool) (v : ℕ) (hv : v < 2 ^ W)
    (hrs : ∀ k ∈ rs, 16 ≤ k ∧ k < 128) (hrsl : rs.length ≤ 3)
    (b : Bool) (ht : ∀ m d, Repr (pB W S) { absOf W st m with k := 2 } d → t (d.view x) = b)
    (κ : ℕ → Bool) (hκ0 : κ 0 = b)
    (hκ : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.2 = κ (i + 1))
    (hout : ∀ i, i < W → (fz = true → i ≠ 0) →
      (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).1 = v.testBit i)
    (hfin : fz = true → g (κ W) = v.testBit 0)
    (hib : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.1 = st.ia.testBit i)
    (hdb : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.1 = st.da.testBit i)
    (d : DC) (hr : Rel W S st d) :
    ∃ d' n, Exec x (sweepOp t rs (some (16 + dd.val)) φ [] none trB
      (if fz then some (16 + dd.val) else none) g) d d' n ∧ Rel W S (st.set dd v) d' ∧ n ≤ opCost W S := by
  obtain ⟨d', n, he, hq, hn⟩ := wordop_relc x W S st t rs φ dd fz g v hv hrs hrsl b ht κ hκ0 hκ hout hfin
    hib hdb d hr
  exact ⟨d', n, he, hq, le_trans hn (opCost_ge W S rs.length hrsl)⟩
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem colIn0 (W : ℕ) (st : St) (i : ℕ) : colIn W st [] i = [] := rfl
theorem colIn1 (W : ℕ) (st : St) (a : Wd) (i : ℕ) (hi : i < W) :
    colIn W st [16 + a.val] i = [(st.w a).testBit i] := by
  simp [colIn, trackBit_word, hi]
theorem colIn2 (W : ℕ) (st : St) (a b : Wd) (i : ℕ) (hi : i < W) :
    colIn W st [16 + a.val, 16 + b.val] i = [(st.w a).testBit i, (st.w b).testBit i] := by
  simp [colIn, trackBit_word, hi]
def φcol (o c' : List Bool → Bool → Bool → Bool → Bool) : ColFn :=
  fun bs ib db c => (o bs ib db c, ib, db, c' bs ib db c)
def wOp (t : View → Bool) (rs : List ℕ) (d : Wd) (φ : ColFn) (fz : Bool) (g : Bool → Bool) : Code :=
  sweepOp t rs (some (16 + d.val)) φ [] none trB (if fz then some (16 + d.val) else none) g
def kT : View → Bool := fun _ => true
def kF : View → Bool := fun _ => false
def φar (fx fy : List Bool → Bool) (wout : Bool) : ColFn :=
  φcol (fun bs _ _ c => wout && xor (fx bs) (xor (fy bs) c)) (fun bs _ _ c => maj (fx bs) (fy bs) c)
abbrev OpOK (x : List Bool) (W S : ℕ) (st st' : St) (c : Code) : Prop :=
  ∀ d, Rel W S st d → ∃ d' n, Exec x c d d' n ∧ Rel W S st' d' ∧ n ≤ opCost W S
theorem two_mul_testBit (x i : ℕ) : (2 * x).testBit (i + 1) = x.testBit i := by
  rw [Nat.testBit_add_one]; congr 1; omega
theorem two_mul_testBit0 (x : ℕ) : (2 * x).testBit 0 = false := by
  simp [Nat.testBit_zero]
theorem bit01_testBit (p : Prop) [Decidable p] (i : ℕ) :
    (if p then 1 else 0 : ℕ).testBit i = (decide (i = 0) && decide p) := by
  split_ifs with h <;> cases i <;> simp [h, Nat.testBit_zero, Nat.testBit_add_one]
theorem bit01_lt (p : Prop) [Decidable p] (W : ℕ) (hW : 1 ≤ W) : (if p then 1 else 0 : ℕ) < 2 ^ W := by
  have : 2 ≤ 2 ^ W := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  split_ifs <;> omega
theorem adder_ok (x : List Bool) (W S : ℕ) (st : St) (rs : List ℕ) (dd : Wd) (fx fy : List Bool → Bool)
    (X Y : ℕ) (b : Bool) (hrs : ∀ k ∈ rs, 16 ≤ k ∧ k < 128) (hrsl : rs.length ≤ 3)
    (hx : ∀ i, i < W → fx (colIn W st rs i) = X.testBit i)
    (hy : ∀ i, i < W → fy (colIn W st rs i) = Y.testBit i) :
    OpOK x W S st (st.set dd ((X + Y + b.toNat) % 2 ^ W))
      (wOp (fun _ => b) rs dd (φar fx fy true) false id) := by
  intro d hr
  refine wordop_rel x W S st (fun _ => b) rs (φar fx fy true) dd false id _ (Nat.mod_lt _ (by positivity))
    hrs hrsl b (fun _ _ _ => rfl) (cc X Y b) rfl (fun i hi => ?_) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp only [φar, φcol, hx i hi, hy i hi]; rfl
  · simp only [φar, φcol, hx i hi, hy i hi, Bool.true_and]
    rw [Nat.testBit_mod_two_pow, add_testBit]; simp [hi]
theorem op_zero_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.zero dd).apply x W st)
      (wOp kF [] dd (φcol (fun _ _ _ _ => false) (fun _ _ _ c => c)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF [] _ dd false id 0 (by positivity) (by simp) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  simp [φcol]
theorem op_inc_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.inc dd).apply x W st)
      (wOp (fun _ => true) [16 + dd.val] dd (φar (fun bs => bs.headD false) (fun _ => false) true) false id) := by
  have := adder_ok x W S st [16 + dd.val] dd (fun bs => bs.headD false) (fun _ => false) (st.w dd) 0 true
    (by simp; omega) (by simp) (fun i hi => by rw [colIn1 _ _ _ _ hi]; rfl) (fun i hi => by simp)
  simpa [Op.apply] using this
theorem op_dec_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.dec dd).apply x W st)
      (wOp (fun _ => false) [16 + dd.val] dd (φar (fun bs => bs.headD false) (fun _ => true) true) false id) := by
  have := adder_ok x W S st [16 + dd.val] dd (fun bs => bs.headD false) (fun _ => true) (st.w dd) (2 ^ W - 1)
    false (by simp; omega) (by simp) (fun i hi => by rw [colIn1 _ _ _ _ hi]; rfl)
    (fun i hi => by rw [Nat.testBit_two_pow_sub_one]; simp [hi])
  simpa [Op.apply] using this
theorem op_add_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) :
    OpOK x W S st ((Op.add dd a b).apply x W st)
      (wOp (fun _ => false) [16 + a.val, 16 + b.val] dd
        (φar (fun bs => bs.headD false) (fun bs => bs.tail.headD false) true) false id) := by
  have := adder_ok x W S st [16 + a.val, 16 + b.val] dd (fun bs => bs.headD false)
    (fun bs => bs.tail.headD false) (st.w a) (st.w b) false (by simp; omega) (by simp)
    (fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl) (fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl)
  simpa [Op.apply] using this
theorem op_sub_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hb : st.w b < 2 ^ W) :
    OpOK x W S st ((Op.sub dd a b).apply x W st)
      (wOp (fun _ => true) [16 + a.val, 16 + b.val] dd
        (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) true) false id) := by
  have := adder_ok x W S st [16 + a.val, 16 + b.val] dd (fun bs => bs.headD false)
    (fun bs => !bs.tail.headD false) (st.w a) (2 ^ W - 1 - st.w b) true (by simp; omega) (by simp)
    (fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl)
    (fun i hi => by rw [colIn2 _ _ _ _ _ hi, comp_testBit _ _ _ hb]; simp [hi])
  have e : st.w a + (2 ^ W - 1 - st.w b) + (true).toNat = st.w a + (2 ^ W - st.w b) := by
    simp; omega
  rw [e] at this
  simpa [Op.apply] using this
theorem op_copy_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) :
    OpOK x W S st ((Op.copy dd a).apply x W st)
      (wOp kF [16 + a.val] dd (φcol (fun bs _ _ _ => bs.headD false) (fun _ _ _ c => c)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd false id (st.w a) (hr.ok_w a) (by simp; omega) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  simp [φcol, colIn1 _ _ _ _ hi]
theorem op_shl_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) :
    OpOK x W S st ((Op.shl dd a).apply x W st)
      (wOp kF [16 + a.val] dd (φcol (fun _ _ _ c => c) (fun bs _ _ _ => bs.headD false)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd false id _ (Nat.mod_lt _ (by positivity)) (by simp; omega) (by simp)
    false (fun _ _ _ => rfl) (fun i => (2 * st.w a).testBit i) (two_mul_testBit0 _) (fun i hi => ?_)
    (fun i hi _ => ?_) (fun h => by cases h) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp [φcol, colIn1 _ _ _ _ hi, two_mul_testBit]
  · simp [φcol, Nat.testBit_mod_two_pow, hi]
theorem op_bit_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (f : Bool → Bool → Bool) (v : ℕ)
    (hv : v < 2 ^ W) (hf : ∀ i, i < W → v.testBit i = f ((st.w a).testBit i) ((st.w b).testBit i)) :
    OpOK x W S st (st.set dd v)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => f (bs.headD false) (bs.tail.headD false)) (fun _ _ _ c => c)) false id) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd false id v hv (by simp; omega) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => ?_) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
  simp [φcol, colIn2 _ _ _ _ _ hi, hf i hi]
theorem op_band_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.band dd a b).apply x W st)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => (bs.headD false) && (bs.tail.headD false)) (fun _ _ _ c => c)) false id) :=
  op_bit_ok x W S st dd a b (fun p q => p && q) _ (Nat.and_lt_two_pow _ (hr0 b))
    (fun i _ => Nat.testBit_and _ _ _)
theorem op_bor_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.bor dd a b).apply x W st)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => (bs.headD false) || (bs.tail.headD false)) (fun _ _ _ c => c)) false id) :=
  op_bit_ok x W S st dd a b (fun p q => p || q) _ (Nat.or_lt_two_pow (hr0 a) (hr0 b))
    (fun i _ => Nat.testBit_or _ _ _)
theorem op_bxor_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.bxor dd a b).apply x W st)
      (wOp kF [16 + a.val, 16 + b.val] dd
        (φcol (fun bs _ _ _ => xor (bs.headD false) (bs.tail.headD false)) (fun _ _ _ c => c)) false id) :=
  op_bit_ok x W S st dd a b (fun p q => xor p q) _ (Nat.xor_lt_two_pow (hr0 a) (hr0 b))
    (fun i _ => Nat.testBit_xor _ _ _)
theorem op_lt_ok (x : List Bool) (W S : ℕ) (st : St) (dd a b : Wd) (hW : 1 ≤ W)
    (hr0 : ∀ i, st.w i < 2 ^ W) :
    OpOK x W S st ((Op.lt dd a b).apply x W st)
      (wOp kT [16 + a.val, 16 + b.val] dd
        (φar (fun bs => bs.headD false) (fun bs => !bs.tail.headD false) false) true (fun c => !c)) := by
  intro d hr
  have hy : ∀ i, i < W → (!(colIn W st [16 + a.val, 16 + b.val] i).tail.headD false) =
      (2 ^ W - 1 - st.w b).testBit i := fun i hi => by
    rw [colIn2 _ _ _ _ _ hi, comp_testBit _ _ _ (hr0 b)]; simp [hi]
  have hx : ∀ i, i < W → (colIn W st [16 + a.val, 16 + b.val] i).headD false = (st.w a).testBit i :=
    fun i hi => by rw [colIn2 _ _ _ _ _ hi]; rfl
  refine wordop_rel x W S st kT _ _ dd true (fun c => !c) _ (bit01_lt _ W hW) (by simp; omega) (by simp)
    true (fun _ _ _ => rfl) (cc (st.w a) (2 ^ W - 1 - st.w b) true) rfl (fun i hi => ?_)
    (fun i hi h0 => ?_) (fun _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp only [φar, φcol, hx i hi, hy i hi]; rfl
  · simp only [φar, φcol, Bool.false_and]; rw [bit01_testBit]; simp [h0 rfl]
  · rw [cc_out, bit01_testBit, Nat.mod_eq_of_lt (hr0 a), Nat.mod_eq_of_lt (by have := hr0 b; omega)]
    have := hr0 b
    simp only [Bool.toNat_true, decide_true, Bool.true_and]
    by_cases h : st.w a < st.w b
    · simp [h]; omega
    · simp [h]; omega
theorem op_eqz_ok (x : List Bool) (W S : ℕ) (st : St) (dd a : Wd) (hW : 1 ≤ W)
    (hr0 : ∀ i, st.w i < 2 ^ W) (pos : Bool) :
    OpOK x W S st (st.set dd (if (st.w a = 0) = pos then 1 else 0))
      (wOp kF [16 + a.val] dd (φcol (fun _ _ _ _ => false) (fun bs _ _ c => c || bs.headD false)) true
        (fun c => if pos then !c else c)) := by
  intro d hr
  refine wordop_rel x W S st kF _ _ dd true _ _ (bit01_lt _ W hW) (by simp; omega) (by simp)
    false (fun _ _ _ => rfl) (oc (st.w a)) rfl (fun i hi => ?_)
    (fun i hi h0 => ?_) (fun _ => ?_) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp only [φcol, colIn1 _ _ _ _ hi]; rfl
  · simp only [φcol]; rw [bit01_testBit]; simp [h0 rfl]
  · rw [oc_eq, bit01_testBit, Nat.mod_eq_of_lt (hr0 a)]
    cases pos <;> by_cases h : st.w a = 0 <;> simp [h]
theorem op_getIA_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.getIA dd).apply x W st)
      (wOp kF [] dd (φcol (fun _ ib _ _ => ib) (fun _ _ _ c => c)) false id) := by
  intro d hr
  exact wordop_rel x W S st kF [] _ dd false id st.ia hr.ok_ia (by simp) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => rfl) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
theorem op_getDA_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) :
    OpOK x W S st ((Op.getDA dd).apply x W st)
      (wOp kF [] dd (φcol (fun _ _ db _ => db) (fun _ _ _ c => c)) false id) := by
  intro d hr
  exact wordop_rel x W S st kF [] _ dd false id st.da hr.ok_da (by simp) (by simp) false
    (fun _ _ _ => rfl) (fun _ => false) rfl (fun i hi => rfl) (fun i hi _ => rfl) (fun h => by cases h)
    (fun _ _ => rfl) (fun _ _ => rfl) d hr
theorem absOf_it_address (W : ℕ) (st : St) (m : ℕ) (hia : st.ia < 2 ^ W) :
    (absOf W st m).it.address = st.ia := by
  rw [address_eq]; simp only [absOf]; rw [addrL_natBits, Nat.mod_eq_of_lt]
  calc st.ia < 2 ^ W := hia
    _ ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem absOf_dt_address (W : ℕ) (st : St) (m : ℕ) (hda : st.da < 2 ^ W) :
    (absOf W st m).dt.address = st.da := by
  rw [address_eq]; simp only [absOf]; rw [addrL_natBits, Nat.mod_eq_of_lt]
  calc st.da < 2 ^ W := hda
    _ ≤ 2 ^ (W + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
theorem op_load_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) (hW : 1 ≤ W) (t : View → Bool) (b : Bool)
    (ht : ∀ m d, Repr (pB W S) { absOf W st m with k := 2 } d → t (d.view x) = b) :
    OpOK x W S st (st.set dd (if b then 1 else 0))
      (wOp t [] dd (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id) := by
  intro d hr
  refine wordop_rel x W S st t [] _ dd false id _ (bit01_lt _ W hW) (by simp) (by simp)
    b ht (fun i => decide (i = 0) && b) (by simp) (fun i hi => ?_)
    (fun i hi _ => ?_) (fun h => by cases h) (fun _ _ => rfl) (fun _ _ => rfl) d hr
  · simp [φcol]
  · simp only [φcol]; rw [bit01_testBit]; simp
theorem op_readIn_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) (hW : 1 ≤ W) (hia : st.ia < 2 ^ W) :
    OpOK x W S st ((Op.readIn dd).apply x W st)
      (wOp (fun v => v.inputBit) [] dd (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id) :=
  op_load_ok x W S st dd hW _ (x.getD st.ia false) (fun m d hd => by
    rw [view_inputBit x hd]; simp only []; rw [show ({ absOf W st m with k := 2 } : Abs).it = (absOf W st m).it from rfl,
      absOf_it_address W st m hia])
theorem op_readD_ok (x : List Bool) (W S : ℕ) (st : St) (dd : Wd) (hW : 1 ≤ W) (hda : st.da < 2 ^ W) :
    OpOK x W S st ((Op.readD dd).apply x W st)
      (wOp (fun v => v.dirtyBit) [] dd (φcol (fun _ _ _ c => c) (fun _ _ _ _ => false)) false id) :=
  op_load_ok x W S st dd hW _ (st.dirty.getD st.da false) (fun m d hd => by
    rw [view_dirtyBit x hd]; simp only []; rw [show ({ absOf W st m with k := 2 } : Abs).dt = (absOf W st m).dt from rfl,
      absOf_dt_address W st m hda]; rfl)
end CS494S.XC
end

section
set_option autoImplicit false
namespace CS494S.XC
open CatalyticSorting494.Sorting CS494
theorem idxop_rel (x : List Bool) (W S : ℕ) (st st' : St) (t : View → Bool) (rs : List ℕ) (φ : ColFn)
    (hrs : ∀ k ∈ rs, 16 ≤ k ∧ k < 128) (hrsl : rs.length ≤ 3)
    (b : Bool) (ht : ∀ m d, Repr (pB W S) { absOf W st m with k := 2 } d → t (d.view x) = b)
    (κ : ℕ → Bool) (hκ0 : κ 0 = b)
    (hκ : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.2 = κ (i + 1))
    (hib : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.1 = st'.ia.testBit i)
    (hdb : ∀ i, i < W → (φ (colIn W st rs i) (st.ia.testBit i) (st.da.testBit i) (κ i)).2.2.1 = st'.da.testBit i)
    (hiaW : st'.ia < 2 ^ W) (hdaW : st'.da < 2 ^ W) (hw : st'.w = st.w) (hstk : st'.stk = st.stk)
    (hdy : st'.dirty = st.dirty) :
    OpOK x W S st st' (sweepOp t rs none φ [] none trB none id) := by
  intro d hr
  have h2 : 2 ∉ rs := fun h => by have := hrs 2 h; omega
  refine sweep_rel x W S st st' t rs none φ none id
    (fun k hk => ⟨by have := hrs k hk; omega, (hrs k hk).2⟩) hrsl
    (fun k hk => by cases hk) (fun k hk => by cases hk) b ht
    (fun m k i hk => ?_) (fun m i hi => ?_) (fun m i hi => ?_) hiaW hdaW
    (fun i => by rw [hw]; exact hr.ok_w i) hstk hdy d hr
  · simp only [reduceCtorEq, false_and, if_false]
    unfold trackBit; rw [hw, hstk]
  · rw [fRes_absOf W st m b rs φ h2 κ hκ0 hκ i hi, hib i hi]
  · rw [fRes_absOf W st m b rs φ h2 κ hκ0 hκ i hi, hdb i hi]
theorem op_setIA_ok (x : List Bool) (W S : ℕ) (st : St) (a : Wd) (hr0 : ∀ i, st.w i < 2 ^ W)
    (hda : st.da < 2 ^ W) :
    OpOK x W S st ((Op.setIA a).apply x W st)
      (sweepOp kF [16 + a.val] none (fun bs _ db c => (false, bs.headD false, db, c)) [] none trB none id) :=
  idxop_rel x W S st _ kF _ _ (by simp; omega) (by simp) false (fun _ _ _ => rfl) (fun _ => false) rfl
    (fun _ _ => rfl) (fun i hi => by simp [colIn1 _ _ _ _ hi, Op.apply]) (fun _ _ => rfl)
    (hr0 a) hda rfl rfl rfl
theorem op_setDA_ok (x : List Bool) (W S : ℕ) (st : St) (a : Wd) (hr0 : ∀ i, st.w i < 2 ^ W)
    (hia : st.ia < 2 ^ W) :
    OpOK x W S st ((Op.setDA a).apply x W st)
      (sweepOp kF [16 + a.val] none (fun bs ib _ c => (false, ib, bs.headD false, c)) [] none trB none id) :=
  idxop_rel x W S st _ kF _ _ (by simp; omega) (by simp) false (fun _ _ _ => rfl) (fun _ => false) rfl
    (fun _ _ => rfl) (fun _ _ => rfl) (fun i hi => by simp [colIn1 _ _ _ _ hi, Op.apply])
    hia (hr0 a) rfl rfl rfl
theorem op_incIA_ok (x : List Bool) (W S : ℕ) (st : St) (hda : st.da < 2 ^ W) :
    OpOK x W S st ((Op.incIA).apply x W st)
      (sweepOp kT [] none (fun _ ib db c => (false, xor ib c, db, ib && c)) [] none trB none id) :=
  idxop_rel x W S st _ kT _ _ (by simp) (by simp) true (fun _ _ _ => rfl) (cc st.ia 0 true) rfl
    (fun i hi => by simp [cc, maj])
    (fun i hi => by
      simp only [Op.apply]; rw [Nat.testBit_mod_two_pow, show st.ia + 1 = st.ia + 0 + (true).toNat from rfl,
        add_testBit]; simp [hi])
    (fun _ _ => rfl) (Nat.mod_lt _ (by positivity)) hda rfl rfl rfl
theorem op_incDA_ok (x : List Bool) (W S : ℕ) (st : St) (hia : st.ia < 2 ^ W) :
    OpOK x W S st ((Op.incDA).apply x W st)
      (sweepOp kT [] none (fun _ ib db c => (false, ib, xor db c, db && c)) [] none trB none id) :=
  idxop_rel x W S st _ kT _ _ (by simp) (by simp) true (fun _ _ _ => rfl) (cc st.da 0 true) rfl
    (fun i hi => by simp [cc, maj]) (fun _ _ => rfl)
    (fun i hi => by
      simp only [Op.apply]; rw [Nat.testBit_mod_two_pow, show st.da + 1 = st.da + 0 + (true).toNat from rfl,
        add_testBit]; simp [hi])
    hia (Nat.mod_lt _ (by positivity)) rfl rfl rfl
theorem hoare_ok (x : List Bool) (W S : ℕ) (st st' : St) (c : Code) (n : ℕ) (hn : n ≤ opCost W S)
    (hw : ∀ i, st'.w i < 2 ^ W) (hia : st'.ia < 2 ^ W) (hda : st'.da < 2 ^ W)
    (hs : st'.stk.length ≤ S) (hf : ∀ f ∈ st'.stk, f < 16)
    (h : 4 ≤ W → ∀ m, 1 ≤ m → m ≤ mBound W S → Hoare x c (Repr (pB W S) (absOf W st m))
      (fun d => ∃ m', 1 ≤ m' ∧ m' ≤ mBound W S ∧ Repr (pB W S) (absOf W st' m') d) n) :
    OpOK x W S st st' c := by
  intro d hr
  obtain ⟨m, hm1, hmM, hd⟩ := rel_repr hr
  obtain ⟨d', t, he, ⟨m', h1, h2, hq⟩, ht⟩ := h hr.W_pos m hm1 hmM d hd
  exact ⟨d', t, he, repr_rel hr.W_pos hw hia hda hs hf h1 h2 hq, le_trans ht hn⟩
def wrDC (a : Wd) : Code :=
  .seq (setKC (16 + a.val)) (.seq (brC (fun v => v.cleanBit) (stepC nS nS none (some true))
    (stepC nS nS none (some false))) (setKC 0))
theorem pos_absOf (W S : ℕ) (st : St) (m : ℕ) (k : ℕ) (hk : k < 128) :
    Pos (pB W S) { absOf W st m with k := k } :=
  ⟨hk, Nat.one_le_two_pow, by have := peak_ge W S; simp [absOf]; omega⟩
theorem op_writeD_ok (x : List Bool) (W S : ℕ) (st : St) (a : Wd) (hr0 : ∀ i, st.w i < 2 ^ W)
    (hia : st.ia < 2 ^ W) (hda : st.da < 2 ^ W) (hs : st.stk.length ≤ S) (hf : ∀ f ∈ st.stk, f < 16) :
    OpOK x W S st ((Op.writeD a).apply x W st) (wrDC a) := by
  refine hoare_ok x W S st _ _ 30 (by unfold opCost; nlinarith) hr0 hia hda hs hf (fun hW m hm1 hmM => ?_)
  have hp : Pos (pB W S) (absOf W st m) := pos_absOf W S st m 0 (by omega)
  have h1 := setK_abs x _ _ hp (16 + a.val)
  have hp1 : Pos (pB W S) { absOf W st m with k := 16 + a.val } := pos_absOf W S st m _ (by omega)
  obtain ⟨b, hb⟩ : ∃ b, b = decide (st.w a % 2 = 1) := ⟨_, rfl⟩
  have h2 := step_spec x _ _ hp1 nS nS none (some b)
  have h3 := brC_spec x _ _ hp1 (fun v => v.cleanBit) b (fun d hd => by
      rw [view_cleanBit x hd hp1]; simp [absOf, trackBit_word, hb, Nat.testBit_zero]; omega)
    (p := stepC nS nS none (some true)) (q := stepC nS nS none (some false))
    (Q := Repr _ (absStep { absOf W st m with k := 16 + a.val } nS nS none (some b))) (n := 1)
    (by cases b <;> exact h2)
  have hp2 : Pos (pB W S) (absStep { absOf W st m with k := 16 + a.val } nS nS none (some b)) :=
    ⟨by simp [absStep]; omega, hp1.hj, hp1.hB⟩
  have h4 := setK_abs x _ _ hp2 0
  refine (Hoare.seq h1 (Hoare.seq h3 h4)).mono (fun _ h => h) (fun d hd => ⟨m, hm1, hmM, ?_⟩) (by omega)
  have hlt : st.da < 2 ^ (W + 1) := lt_of_lt_of_le hda (Nat.pow_le_pow_right (by norm_num) (by omega))
  convert hd using 2 <;> simp [absStep, absOf, Op.apply, hb, address_eq, addrL_natBits, Nat.mod_eq_of_lt hlt]
  rfl
end CS494S.XC
end


