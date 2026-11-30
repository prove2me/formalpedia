-- Prove2me | Definitions.hex_d2.hex_8c.Def_CS494_T11U1
-- name    : CS494_T11U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:00:07.539058+00:00
-- url     : https://prove2.me/theorems/d28cf428-5eea-5cb8-b273-36fce5389e90
-- title:
--   Catalytic circuit evaluation library, unit 1 (machine code, word machine, Cook recursion, layouts)
-- statement:
--   Library unit for the machine-level formalization of Theorem 1.1 (catalytic evaluation of symmetric circuits): structured machine code and its compiler to the catalytic machine model, a word machine (L1) with Hoare-style specifications and macros, the abstract Cook-trick recursion over registers, and the register/encoding layouts used by the evaluator. It contains definitions together with the lemmas about them that later units use.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.1, proof of Theorem 1.1

import Definitions.hex_9a.hex_87.Def_CatalyticSorting494_Sorting_Machine
import Definitions.hex_e7.hex_5a.Def_CatalyticSorting494_Sorting_SymCircuit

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
namespace CS494
open CatalyticSorting494.Sorting
def cAddr (k j : ℕ) : ℕ := k + 64 + 256 * j
abbrev Wd := Fin 48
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
  else if h : k < 64 then decide (j < W) && (st.w ⟨k - 16, by omega⟩).testBit j
  else false
def encClean (W : ℕ) (st : St) (a : ℕ) : Bool :=
  if 64 ≤ a ∧ (a - 64) % 256 < 64 then trackBit W st ((a - 64) % 256) ((a - 64) / 256) else false
def caCells (k j m : ℕ) : List Bool := natBits 6 k ++ [true, false] ++ natBits m j
def mBound (W S : ℕ) : ℕ := Nat.log 2 (W + S + 2) + 2
def peakBound (W S : ℕ) : ℕ := cAddr 63 (W + S + 2) + 1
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
  peak : d.cleanPeak ≤ peakBound W S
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
def Op.Valid (S : ℕ) (st : St) : Op → Prop
  | .push c => c < 16 ∧ st.stk.length < S
  | .pop _ => st.stk ≠ []
  | _ => True
def opCost (W S : ℕ) : ℕ := (W + S + 2) * (16 * mBound W S + 1000)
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
end CS494
end

section
set_option autoImplicit false
namespace CS494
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
end CS494
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedVariables false
namespace CS494
open CatalyticSorting494.Sorting
def oneW : Wd := 12
def KW : Wd := 7
def LW : Wd := 0
def P2W : Wd := 8
def IsScr (i : Wd) : Prop := 36 ≤ i.val
instance (i : Wd) : Decidable (IsScr i) := by unfold IsScr; infer_instance
def skip : Prog := .op (.copy 47 47)
def seqs : List Prog → Prog
  | [] => skip
  | [p] => p
  | p :: ps => .seq p (seqs ps)
def incs (d : Wd) : ℕ → Prog
  | 0 => skip
  | c + 1 => .seq (incs d c) (.op (.inc d))
def setc (d : Wd) (c : ℕ) : Prog := .seq (.op (.zero d)) (incs d c)
def mulW (d a b : Wd) : Prog :=
  seqs [.op (.copy 40 a), .op (.copy 41 b), .op (.zero d), .op (.nez 42 41),
    .loop 42 (seqs [.ite 41 (.op (.add d d 40)) skip, .op (.shl 40 40), .op (.shr 41 41),
      .op (.nez 42 41)])]
def fieldVal (x : List Bool) (p len : ℕ) : ℕ :=
  ((List.range len).map (fun t => (x.getD (p + t) false).toNat * 2 ^ t)).sum
def readField (d : Wd) : Prog :=
  seqs [.op (.zero d), setc 43 1, .op (.copy 44 LW), .op (.nez 46 44),
    .loop 46 (seqs [.op (.readIn 45), .ite 45 (.op (.bor d d 43)) skip, .op (.shl 43 43),
      .op .incIA, .op (.dec 44), .op (.nez 46 44)])]
def regVal (D : List Bool) (a K : ℕ) : ℕ :=
  ((List.range K).map (fun t => (D.getD (a + t) false).toNat * 2 ^ t)).sum
def writeReg (D : List Bool) (a K v : ℕ) : List Bool :=
  D.mapIdx (fun p b => if a ≤ p ∧ p < a + K then v.testBit (p - a) else b)
def regRead (d a : Wd) : Prog :=
  seqs [.op (.zero d), .op (.copy 47 a), setc 43 1, .op (.copy 44 KW), .op (.nez 46 44),
    .loop 46 (seqs [.op (.setDA 47), .op (.readD 45), .ite 45 (.op (.bor d d 43)) skip,
      .op (.shl 43 43), .op (.inc 47), .op (.dec 44), .op (.nez 46 44)])]
def regAdd (a v : Wd) : Prog :=
  seqs [.op (.copy 40 v), .op (.zero 41), .op (.copy 47 a), .op (.copy 44 KW), .op (.nez 46 44),
    .loop 46 (seqs [.op (.setDA 47), .op (.readD 45), .op (.add 42 45 41),
      .op (.band 45 40 oneW), .op (.add 42 42 45), .op (.writeD 42), .op (.shr 41 42),
      .op (.shr 40 40), .op (.inc 47), .op (.dec 44), .op (.nez 46 44)])]
def regSub (a v : Wd) : Prog :=
  seqs [.op (.copy 36 P2W), .op (.dec 36), .op (.band 37 v 36), .op (.sub 37 P2W 37), .op (.band 37 37 36),
    regAdd a 37]
def regAddS (pos : Bool) (a v : Wd) : Prog := if pos then regAdd a v else regSub a v
def KeepW (ws : Wd → Prop) (st st' : St) : Prop := ∀ i, ¬ ws i → st'.w i = st.w i
structure MacCtx (W : ℕ) (st : St) : Prop where
  one : st.w oneW = 1
  K_pos : 1 ≤ st.w KW
  P2 : st.w P2W = 2 ^ st.w KW
  KW_lt : st.w KW < W
  LW_lt : st.w LW < W
variable {x : List Bool} {W S : ℕ}
def stepC (W S : ℕ) : ℕ := opCost W S + ctlCost
theorem regVal_zero (D : List Bool) (a : ℕ) : regVal D a 0 = 0 := by simp [regVal]
theorem regVal_succ (D : List Bool) (a K : ℕ) :
    regVal D a (K + 1) = regVal D a K + (D.getD (a + K) false).toNat * 2 ^ K := by
  simp [regVal, List.range_succ]
theorem regVal_lt (D : List Bool) (a K : ℕ) : regVal D a K < 2 ^ K := by
  induction K with
  | zero => simp [regVal_zero]
  | succ K ih =>
    rw [regVal_succ, pow_succ]
    have : (D.getD (a + K) false).toNat ≤ 1 := Bool.toNat_le _
    nlinarith
theorem regVal_testBit (D : List Bool) (a K t : ℕ) :
    (regVal D a K).testBit t = (decide (t < K) && D.getD (a + t) false) := by
  induction K with
  | zero => simp [regVal_zero]
  | succ K ih =>
    rw [regVal_succ, mul_comm, Nat.add_comm, Nat.testBit_two_pow_mul_add _ (regVal_lt D a K)]
    split_ifs with h
    · rw [ih]; simp [h, show t < K + 1 by omega]
    · rcases Nat.lt_or_ge t (K + 1) with h2 | h2
      · have : t = K := by omega
        subst this
        cases D.getD (a + t) false <;> simp
      · have h3 : t - K ≠ 0 := by omega
        cases hb : D.getD (a + K) false <;> simp [Nat.testBit_eq_decide_div_mod_eq] <;>
          (try omega) <;> simp [Nat.div_eq_of_lt (Nat.one_lt_two_pow h3)] <;> omega
theorem regVal_eq_iff (D : List Bool) (a K n : ℕ) :
    regVal D a K = n ↔ n < 2 ^ K ∧ ∀ t < K, n.testBit t = D.getD (a + t) false := by
  constructor
  · rintro rfl
    refine ⟨regVal_lt D a K, fun t ht => ?_⟩
    simp [regVal_testBit, ht]
  · rintro ⟨hn, h⟩
    apply Nat.eq_of_testBit_eq
    intro t
    rw [regVal_testBit]
    rcases Nat.lt_or_ge t K with ht | ht
    · simp [ht, h t ht]
    · simp [show ¬ t < K by omega, Nat.testBit_lt_two_pow (lt_of_lt_of_le hn
        (Nat.pow_le_pow_right (by norm_num) ht))]
theorem fieldVal_eq_regVal (x : List Bool) (p len : ℕ) : fieldVal x p len = regVal x p len := rfl
theorem fieldVal_natBits (x : List Bool) (p L v : ℕ) (hv : v < 2 ^ L)
    (h : ∀ t < L, x.getD (p + t) false = v.testBit t) : fieldVal x p L = v := by
  rw [fieldVal_eq_regVal, regVal_eq_iff]
  exact ⟨hv, fun t ht => (h t ht).symm⟩
theorem writeReg_length (D : List Bool) (a K v : ℕ) : (writeReg D a K v).length = D.length := by
  simp [writeReg]
theorem writeReg_getD (D : List Bool) (a K v p : ℕ) :
    (writeReg D a K v).getD p false =
      if p < D.length then (if a ≤ p ∧ p < a + K then v.testBit (p - a) else D.getD p false)
      else false := by
  simp only [writeReg, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
  by_cases h1 : p < D.length
  · rw [if_pos h1, List.getElem?_eq_getElem h1]
    by_cases h2 : a ≤ p ∧ p < a + K <;> simp [h2]
  · rw [if_neg h1, List.getElem?_eq_none (by omega)]
    simp
theorem writeReg_getD_outside (D : List Bool) (a K v p : ℕ) (h : p < a ∨ a + K ≤ p) :
    (writeReg D a K v).getD p false = D.getD p false := by
  rw [writeReg_getD]
  split_ifs with h1 h2
  · omega
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : D.length ≤ p)]
theorem regVal_writeReg_same (D : List Bool) (a K v : ℕ) (h : a + K ≤ D.length) :
    regVal (writeReg D a K v) a K = v % 2 ^ K := by
  rw [regVal_eq_iff]
  refine ⟨Nat.mod_lt _ (by positivity), fun t ht => ?_⟩
  rw [writeReg_getD, if_pos (by omega), if_pos (by omega), Nat.testBit_mod_two_pow]
  simp [ht]
theorem regVal_writeReg_disjoint (D : List Bool) (a K v b K' : ℕ) (h : b + K' ≤ a ∨ a + K ≤ b) :
    regVal (writeReg D a K v) b K' = regVal D b K' := by
  rw [regVal_eq_iff]
  refine ⟨regVal_lt _ _ _, fun t ht => ?_⟩
  rw [writeReg_getD_outside _ _ _ _ _ (by omega), regVal_testBit]
  simp [ht]
@[simp] theorem St.set_w (st : St) (d i : Wd) (v : ℕ) :
    (st.set d v).w i = if i = d then v else st.w i := by
  simp [St.set, Function.update_apply]
@[simp] theorem St.set_ia (st : St) (d : Wd) (v : ℕ) : (st.set d v).ia = st.ia := rfl
@[simp] theorem St.set_da (st : St) (d : Wd) (v : ℕ) : (st.set d v).da = st.da := rfl
@[simp] theorem St.set_dirty (st : St) (d : Wd) (v : ℕ) : (st.set d v).dirty = st.dirty := rfl
@[simp] theorem St.set_stk (st : St) (d : Wd) (v : ℕ) : (st.set d v).stk = st.stk := rfl
theorem St.set_self (st : St) (d : Wd) : st.set d (st.w d) = st := by
  cases st; simp [St.set]
theorem St.set_set (st : St) (d : Wd) (u v : ℕ) : (st.set d u).set d v = st.set d v := by
  cases st; simp [St.set]
theorem run_skip (st : St) : Run x W S skip st st (opCost W S) := by
  have h := Run.op (x := x) (W := W) (S := S) (o := .copy 47 47) (st := st) trivial
  simpa [skip, Op.apply, St.set_self] using h
theorem run_incs (d : Wd) (c : ℕ) (st : St) (hd : st.w d < 2 ^ W) :
    Run x W S (incs d c) st (st.set d ((st.w d + c) % 2 ^ W)) ((c + 1) * opCost W S) := by
  induction c with
  | zero =>
    simpa [incs, Nat.mod_eq_of_lt hd, St.set_self] using run_skip (x := x) (W := W) (S := S) st
  | succ c ih =>
    have h := Run.seq ih (Run.op (x := x) (W := W) (S := S) (o := .inc d)
      (st := st.set d ((st.w d + c) % 2 ^ W)) trivial)
    have e : (Op.inc d).apply x W (st.set d ((st.w d + c) % 2 ^ W)) =
        st.set d ((st.w d + (c + 1)) % 2 ^ W) := by
      simp only [Op.apply, St.set_set, St.set_w, if_true]
      congr 1; rw [Nat.mod_add_mod]; ring_nf
    rw [e] at h
    have hc : (c + 1 + 1) * opCost W S = (c + 1) * opCost W S + opCost W S := by ring
    rw [hc]; exact h
theorem setc_spec (d : Wd) (c : ℕ) (hc : c < 2 ^ W) :
    Spec x W S (setc d c) (fun _ => True)
      (fun st st' => st' = st.set d c) (fun _ => (c + 2) * stepC W S) := by
  intro st _
  have h0 := Run.op (x := x) (W := W) (S := S) (o := .zero d) (st := st) trivial
  have h1 := run_incs (x := x) (W := W) (S := S) d c ((Op.zero d).apply x W st)
    (by simp [Op.apply])
  refine ⟨_, _, Run.seq h0 h1, ?_, ?_⟩
  · simp [Op.apply, St.set_set, Nat.mod_eq_of_lt hc]
  · unfold stepC; nlinarith
theorem scr_ne {d : Wd} (hd : ¬ IsScr d) (k : Wd) (hk : 36 ≤ k.val) : d ≠ k := by
  rintro rfl; exact hd hk
theorem dec_mod {W v : ℕ} (h1 : 1 ≤ v) (h2 : v < 2 ^ W) : (v + (2 ^ W - 1)) % 2 ^ W = v - 1 := by
  have hp : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  rw [show v + (2 ^ W - 1) = (v - 1) + 2 ^ W by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
theorem inc_mod {W v : ℕ} (h2 : v + 1 < 2 ^ W) : (v + 1) % 2 ^ W = v + 1 := Nat.mod_eq_of_lt h2
theorem keep_of_scr {d : Wd} (i : Wd) (hi : ¬ (i = d ∨ IsScr i)) (k : Wd) (hk : 36 ≤ k.val) : i ≠ k := by
  rintro rfl; exact hi (Or.inr hk)
def RFInv (x : List Bool) (d : Wd) (st0 st : St) : Prop :=
  ∃ t, t ≤ st0.w LW ∧ st.w 44 = st0.w LW - t ∧ st.w 43 = 2 ^ t ∧ st.w d = fieldVal x st0.ia t ∧
    st.ia = st0.ia + t ∧ st.w 46 = (if st0.w LW - t = 0 then 0 else 1) ∧
    KeepW (fun i => i = d ∨ IsScr i) st0 st ∧ st.da = st0.da ∧ st.dirty = st0.dirty ∧
    st.stk = st0.stk
theorem readField_body (d : Wd) (hd : ¬ IsScr d) (hdL : d ≠ LW) (st0 : St)
    (hW : st0.w LW < W) (hia : st0.ia + st0.w LW < 2 ^ W) :
    Spec x W S (seqs [.op (.readIn 45), .ite 45 (.op (.bor d d 43)) skip, .op (.shl 43 43),
      .op .incIA, .op (.dec 44), .op (.nez 46 44)])
      (fun st => RFInv x d st0 st ∧ st.w 46 % 2 = 1)
      (fun st st' => RFInv x d st0 st' ∧ st'.w 44 < st.w 44) (fun _ => 6 * stepC W S) := by
  intro st ⟨⟨t, ht, h44, h43, hdv, hia', h46, hkeep, hda, hdirty, hstk⟩, hb⟩
  have htL : t < st0.w LW := by
    by_contra hc
    rw [h46, if_pos (by omega)] at hb; simp at hb
  have d43 := scr_ne hd 43 (by decide)
  have d44 := scr_ne hd 44 (by decide)
  have d45 := scr_ne hd 45 (by decide)
  have d46 := scr_ne hd 46 (by decide)
  have hWlt : W < 2 ^ W := Nat.lt_two_pow_self
  have hpt : 2 ^ (t + 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hfv : fieldVal x st0.ia t < 2 ^ t := regVal_lt _ _ _
  have hc : stepC W S = opCost W S + ctlCost := rfl
  by_cases hx : x.getD st.ia false = true
  · refine ⟨_, _, Run.seq (Run.op trivial) (Run.seq (Run.iteT ?_ (Run.op trivial))
      (Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.op trivial)
        (Run.op trivial))))), ?_, ?_⟩
    · simp [Op.apply, hx, -List.getD_eq_getElem?_getD]
    · have e44 : (st.w 44 + (2 ^ W - 1)) % 2 ^ W = st0.w LW - (t + 1) := by
        rw [h44, dec_mod (by omega) (by omega)]; omega
      refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, e44]
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, h43]
        rw [← pow_succ', Nat.mod_eq_of_lt hpt]
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, h43, hdv]
        rw [Nat.or_two_pow_eq_add_of_lt hfv, fieldVal_eq_regVal, fieldVal_eq_regVal, regVal_succ,
          ← hia', hx]
        simp
      · simp only [Op.apply, St.set_ia, hia']
        exact inc_mod (by omega)
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, e44]
      · intro i hi
        have i43 := keep_of_scr i hi 43 (by decide)
        have i44 := keep_of_scr i hi 44 (by decide)
        have i45 := keep_of_scr i hi 45 (by decide)
        have i46 := keep_of_scr i hi 46 (by decide)
        have id : i ≠ d := fun h => hi (Or.inl h)
        simp only [Op.apply, St.set_w, i43, i44, i45, i46, id, if_false]
        exact hkeep i hi
      · simpa [Op.apply] using hda
      · simpa [Op.apply] using hdirty
      · simpa [Op.apply] using hstk
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, e44]
        omega
    · show _ ≤ 6 * stepC W S
      simp only [stepC]; omega
  · refine ⟨_, _, Run.seq (Run.op trivial) (Run.seq (Run.iteF ?_ (run_skip _))
      (Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.op trivial)
        (Run.op trivial))))), ?_, ?_⟩
    · simp [Op.apply, hx, -List.getD_eq_getElem?_getD]
    · have e44 : (st.w 44 + (2 ^ W - 1)) % 2 ^ W = st0.w LW - (t + 1) := by
        rw [h44, dec_mod (by omega) (by omega)]; omega
      refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, e44]
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, h43]
        rw [← pow_succ', Nat.mod_eq_of_lt hpt]
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, h43, hdv]
        rw [fieldVal_eq_regVal, fieldVal_eq_regVal, regVal_succ, ← hia']
        simp only [Bool.not_eq_true] at hx
        simp [hx, -List.getD_eq_getElem?_getD]
      · simp only [Op.apply, St.set_ia, hia']
        exact inc_mod (by omega)
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, e44]
      · intro i hi
        have i43 := keep_of_scr i hi 43 (by decide)
        have i44 := keep_of_scr i hi 44 (by decide)
        have i45 := keep_of_scr i hi 45 (by decide)
        have i46 := keep_of_scr i hi 46 (by decide)
        have id : i ≠ d := fun h => hi (Or.inl h)
        simp only [Op.apply, St.set_w, i43, i44, i45, i46, id, if_false]
        exact hkeep i hi
      · simpa [Op.apply] using hda
      · simpa [Op.apply] using hdirty
      · simpa [Op.apply] using hstk
      · simp only [Op.apply, St.set_w, if_true, hx, Fin.reduceEq, if_false, d43, d44, d45, d46,
          Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, e44]
        omega
    · show _ ≤ 6 * stepC W S
      simp only [stepC]; omega
theorem readField_spec (d : Wd) (hd : ¬ IsScr d) (hdL : d ≠ LW) :
    Spec x W S (readField d)
      (fun st => MacCtx W st ∧ (∀ i, st.w i < 2 ^ W) ∧ st.ia + st.w LW < 2 ^ W)
      (fun st st' => st'.w d = fieldVal x st.ia (st.w LW) ∧
        KeepW (fun i => i = d ∨ IsScr i) st st' ∧
        st'.ia = st.ia + st.w LW ∧ st'.da = st.da ∧ st'.dirty = st.dirty ∧ st'.stk = st.stk)
      (fun st => 10 * (st.w LW + 2) * stepC W S) := by
  intro st ⟨hctx, hw, hia⟩
  have d43 := scr_ne hd 43 (by decide)
  have d44 := scr_ne hd 44 (by decide)
  have d46 := scr_ne hd 46 (by decide)
  have hW : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  have h0 := Run.op (x := x) (W := W) (S := S) (o := .zero d) (st := st) trivial
  obtain ⟨st2, c2, h2, e2, hc2⟩ := setc_spec (x := x) (W := W) (S := S) 43 1
    (by have := hctx.LW_lt; have : W < 2 ^ W := Nat.lt_two_pow_self; omega)
    ((Op.zero d).apply x W st) trivial
  have h3 := Run.op (x := x) (W := W) (S := S) (o := .copy 44 LW) (st := st2) trivial
  have h4 := Run.op (x := x) (W := W) (S := S) (o := .nez 46 44)
    (st := (Op.copy 44 LW).apply x W st2) trivial
  set stp := (Op.nez 46 44).apply x W ((Op.copy 44 LW).apply x W st2) with hstp
  have dL : (LW : Wd) ≠ 44 := by decide
  have hdL0 : d ≠ 0 := hdL
  have pL : stp.w LW = st.w LW := by
    simp [hstp, e2, Op.apply, St.set_w, LW, Ne.symm hdL0]
  have pia : stp.ia = st.ia := by simp [hstp, e2, Op.apply]
  have hLW := hctx.LW_lt
  obtain ⟨st', c', hl, ⟨⟨t, ht, h44, h43, hdv, hia', h46, hkeep, hda, hdirty, hstk⟩, hb⟩, hcl⟩ :=
    Spec.loop (x := x) (W := W) (S := S) (k := 46)
      (pre := fun s => s = stp) (Inv := RFInv x d) (μ := fun _ s => s.w 44)
      (cb := fun _ => 6 * stepC W S)
      (P := seqs [.op (.readIn 45), .ite 45 (.op (.bor d d 43)) skip, .op (.shl 43 43),
        .op .incIA, .op (.dec 44), .op (.nez 46 44)])
      (by
        rintro s rfl
        refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, fun i _ => rfl, rfl, rfl, rfl⟩
        · rw [pL, Nat.sub_zero]; simp [hstp, e2, Op.apply, St.set_w, LW, Ne.symm hdL0]
        · simp [hstp, e2, Op.apply, St.set_w]
        · simp [hstp, e2, Op.apply, St.set_w, d43, d44, d46, Ne.symm d43, Ne.symm d44,
            Ne.symm d46, fieldVal]
        · simp
        · rw [pL, Nat.sub_zero]; simp [hstp, e2, Op.apply, St.set_w, LW, Ne.symm hdL0]
          split_ifs with h1 <;> simp [h1])
      (by
        rintro s0 rfl
        exact readField_body d hd hdL stp (by rw [pL]; exact hLW) (by rw [pia, pL]; exact hia))
      stp rfl
  have htL : t = stp.w LW := by
    by_contra hc
    rw [h46, if_neg (by omega)] at hb; simp at hb
  refine ⟨st', _, Run.seq h0 (Run.seq h2 (Run.seq h3 (Run.seq h4 hl))), ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hdv, htL, pia, pL]
  · intro i hi
    rw [hkeep i hi]
    have i43 := keep_of_scr i hi 43 (by decide)
    have i44 := keep_of_scr i hi 44 (by decide)
    have i46 := keep_of_scr i hi 46 (by decide)
    have id : i ≠ d := fun h => hi (Or.inl h)
    simp [hstp, e2, Op.apply, St.set_w, i43, i44, i46, id]
  · rw [hia', htL, pia, pL]
  · rw [hda]; simp [hstp, e2, Op.apply]
  · rw [hdirty]; simp [hstp, e2, Op.apply]
  · rw [hstk]; simp [hstp, e2, Op.apply]
  · have hμ : stp.w 44 = st.w LW := by
      simp [hstp, e2, Op.apply, St.set_w, LW, Ne.symm hdL0]
    simp only at hcl
    rw [hμ] at hcl
    simp only [stepC] at hc2 hcl ⊢
    nlinarith
def RRInv (d : Wd) (st0 st : St) : Prop :=
  ∃ t, t ≤ st0.w KW ∧ st.w 44 = st0.w KW - t ∧ st.w 43 = 2 ^ t ∧
    st.w d = regVal st0.dirty (st0.w 47) t ∧
    st.w 47 = st0.w 47 + t ∧ st.w 46 = (if st0.w KW - t = 0 then 0 else 1) ∧
    KeepW (fun i => i = d ∨ IsScr i) st0 st ∧ st.ia = st0.ia ∧ st.dirty = st0.dirty ∧
    st.stk = st0.stk
theorem regRead_body (d : Wd) (hd : ¬ IsScr d) (st0 : St)
    (hW : st0.w KW < W) (hia : st0.w 47 + st0.w KW < 2 ^ W) :
    Spec x W S (seqs [.op (.setDA 47), .op (.readD 45), .ite 45 (.op (.bor d d 43)) skip,
      .op (.shl 43 43), .op (.inc 47), .op (.dec 44), .op (.nez 46 44)])
      (fun st => RRInv d st0 st ∧ st.w 46 % 2 = 1)
      (fun st st' => RRInv d st0 st' ∧ st'.w 44 < st.w 44) (fun _ => 7 * stepC W S) := by
  intro st ⟨⟨t, ht, h44, h43, hdv, h47, h46, hkeep, hia', hdirty, hstk⟩, hb⟩
  have htL : t < st0.w KW := by
    by_contra hc
    rw [h46, if_pos (by omega)] at hb; simp at hb
  have d43 := scr_ne hd 43 (by decide)
  have d44 := scr_ne hd 44 (by decide)
  have d45 := scr_ne hd 45 (by decide)
  have d46 := scr_ne hd 46 (by decide)
  have d47 := scr_ne hd 47 (by decide)
  have hWlt : W < 2 ^ W := Nat.lt_two_pow_self
  have hpt : 2 ^ (t + 1) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) (by omega)
  have hfv : regVal st0.dirty (st0.w 47) t < 2 ^ t := regVal_lt _ _ _
  have hx0 : True := trivial
  by_cases hx : st.dirty.getD (st.w 47) false = true
  · have hx' : st0.dirty.getD (st0.w 47 + t) false = true := by rw [← hdirty, ← h47]; exact hx
    refine ⟨_, _, Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.iteT ?_ (Run.op trivial))
      (Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.op trivial)
        (Run.op trivial)))))), ?_, ?_⟩
    · simp [Op.apply, hx, -List.getD_eq_getElem?_getD]
    · have e44 : (st.w 44 + (2 ^ W - 1)) % 2 ^ W = st0.w KW - (t + 1) := by
        rw [h44, dec_mod (by omega) (by omega)]; omega
      refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, e44]
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, h43]
        rw [← pow_succ', Nat.mod_eq_of_lt hpt]
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, h43, hdv]
        rw [Nat.or_two_pow_eq_add_of_lt hfv, regVal_succ, hx']
        simp
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, h47]
        exact inc_mod (by omega)
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, e44]
      · intro i hi
        have i43 := keep_of_scr i hi 43 (by decide)
        have i44 := keep_of_scr i hi 44 (by decide)
        have i45 := keep_of_scr i hi 45 (by decide)
        have i46 := keep_of_scr i hi 46 (by decide)
        have i47 := keep_of_scr i hi 47 (by decide)
        have id : i ≠ d := fun h => hi (Or.inl h)
        simp only [Op.apply, St.set_w, i43, i44, i45, i46, i47, id, if_false]
        exact hkeep i hi
      · simpa [Op.apply] using hia'
      · simpa [Op.apply] using hdirty
      · simpa [Op.apply] using hstk
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, e44]
        omega
    · show _ ≤ 7 * stepC W S
      simp only [stepC]; omega
  · have hx' : st0.dirty.getD (st0.w 47 + t) false = false := by
      rw [← hdirty, ← h47]; simpa using hx
    refine ⟨_, _, Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.iteF ?_ (run_skip _))
      (Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.op trivial)
        (Run.op trivial)))))), ?_, ?_⟩
    · simp [Op.apply, hx, -List.getD_eq_getElem?_getD]
    · have e44 : (st.w 44 + (2 ^ W - 1)) % 2 ^ W = st0.w KW - (t + 1) := by
        rw [h44, dec_mod (by omega) (by omega)]; omega
      refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, e44]
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, h43]
        rw [← pow_succ', Nat.mod_eq_of_lt hpt]
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, h43, hdv]
        rw [regVal_succ, hx']
        simp
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, h47]
        exact inc_mod (by omega)
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, e44]
      · intro i hi
        have i43 := keep_of_scr i hi 43 (by decide)
        have i44 := keep_of_scr i hi 44 (by decide)
        have i45 := keep_of_scr i hi 45 (by decide)
        have i46 := keep_of_scr i hi 46 (by decide)
        have i47 := keep_of_scr i hi 47 (by decide)
        have id : i ≠ d := fun h => hi (Or.inl h)
        simp only [Op.apply, St.set_w, i43, i44, i45, i46, i47, id, if_false]
        exact hkeep i hi
      · simpa [Op.apply] using hia'
      · simpa [Op.apply] using hdirty
      · simpa [Op.apply] using hstk
      · simp only [Op.apply, St.set_w, if_true, Fin.reduceEq, if_false, d43, d44, d45, d46, d47, Ne.symm d43, Ne.symm d44, Ne.symm d45, Ne.symm d46, Ne.symm d47, hx, hx0, e44]
        omega
    · show _ ≤ 7 * stepC W S
      simp only [stepC]; omega
theorem regRead_spec (d a : Wd) (hd : ¬ IsScr d) (hdK : d ≠ KW) (had : a ≠ d) :
    Spec x W S (regRead d a)
      (fun st => MacCtx W st ∧ (∀ i, st.w i < 2 ^ W) ∧ st.w a + st.w KW < 2 ^ W)
      (fun st st' => st'.w d = regVal st.dirty (st.w a) (st.w KW) ∧
        KeepW (fun i => i = d ∨ IsScr i) st st' ∧
        st'.ia = st.ia ∧ st'.dirty = st.dirty ∧ st'.stk = st.stk)
      (fun st => 10 * (st.w KW + 2) * stepC W S) := by
  intro st ⟨hctx, hw, hia⟩
  have d43 := scr_ne hd 43 (by decide)
  have d44 := scr_ne hd 44 (by decide)
  have d46 := scr_ne hd 46 (by decide)
  have d47 := scr_ne hd 47 (by decide)
  have hW : 1 ≤ 2 ^ W := Nat.one_le_two_pow
  have h0 := Run.op (x := x) (W := W) (S := S) (o := .zero d) (st := st) trivial
  have h1 := Run.op (x := x) (W := W) (S := S) (o := .copy 47 a) (st := (Op.zero d).apply x W st)
    trivial
  obtain ⟨st2, c2, h2, e2, hc2⟩ := setc_spec (x := x) (W := W) (S := S) 43 1
    (by have := hctx.KW_lt; have : W < 2 ^ W := Nat.lt_two_pow_self; omega)
    ((Op.copy 47 a).apply x W ((Op.zero d).apply x W st)) trivial
  have h3 := Run.op (x := x) (W := W) (S := S) (o := .copy 44 KW) (st := st2) trivial
  have h4 := Run.op (x := x) (W := W) (S := S) (o := .nez 46 44)
    (st := (Op.copy 44 KW).apply x W st2) trivial
  set stp := (Op.nez 46 44).apply x W ((Op.copy 44 KW).apply x W st2) with hstp
  have hdK0 : d ≠ 7 := hdK
  have pK : stp.w KW = st.w KW := by
    simp [hstp, e2, Op.apply, St.set_w, KW, Ne.symm hdK0]
  have p47 : stp.w 47 = st.w a := by
    simp [hstp, e2, Op.apply, St.set_w, had]
  have pia : stp.ia = st.ia := by simp [hstp, e2, Op.apply]
  have pdirty : stp.dirty = st.dirty := by simp [hstp, e2, Op.apply]
  have hKW := hctx.KW_lt
  obtain ⟨st', c', hl, ⟨⟨t, ht, h44, h43, hdv, h47, h46, hkeep, hia', hdirty, hstk⟩, hb⟩, hcl⟩ :=
    Spec.loop (x := x) (W := W) (S := S) (k := 46)
      (pre := fun s => s = stp) (Inv := RRInv d) (μ := fun _ s => s.w 44)
      (cb := fun _ => 7 * stepC W S)
      (P := seqs [.op (.setDA 47), .op (.readD 45), .ite 45 (.op (.bor d d 43)) skip,
        .op (.shl 43 43), .op (.inc 47), .op (.dec 44), .op (.nez 46 44)])
      (by
        rintro s rfl
        refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, fun i _ => rfl, rfl, rfl, rfl⟩
        · rw [pK, Nat.sub_zero]; simp [hstp, e2, Op.apply, St.set_w, KW, Ne.symm hdK0]
        · simp [hstp, e2, Op.apply, St.set_w]
        · simp [hstp, e2, Op.apply, St.set_w, d43, d44, d46, d47, Ne.symm d43, Ne.symm d44,
            Ne.symm d46, Ne.symm d47, regVal]
        · simp
        · rw [pK, Nat.sub_zero]; simp [hstp, e2, Op.apply, St.set_w, KW, Ne.symm hdK0]
          split_ifs with h1 <;> simp [h1])
      (by
        rintro s0 rfl
        exact regRead_body d hd stp (by rw [pK]; exact hKW) (by rw [p47, pK]; exact hia))
      stp rfl
  have htL : t = stp.w KW := by
    by_contra hc
    rw [h46, if_neg (by omega)] at hb; simp at hb
  refine ⟨st', _, Run.seq h0 (Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 hl)))),
    ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hdv, htL, p47, pK, pdirty]
  · intro i hi
    rw [hkeep i hi]
    have i43 := keep_of_scr i hi 43 (by decide)
    have i44 := keep_of_scr i hi 44 (by decide)
    have i46 := keep_of_scr i hi 46 (by decide)
    have i47 := keep_of_scr i hi 47 (by decide)
    have id : i ≠ d := fun h => hi (Or.inl h)
    simp [hstp, e2, Op.apply, St.set_w, i43, i44, i46, i47, id]
  · rw [hia', pia]
  · rw [hdirty, pdirty]
  · rw [hstk]; simp [hstp, e2, Op.apply]
  · simp only at hcl
    have hμ : stp.w 44 = st.w KW := by
      simp [hstp, e2, Op.apply, St.set_w, KW, Ne.symm hdK0]
    rw [hμ] at hcl
    simp only [stepC] at hc2 hcl ⊢
    nlinarith
theorem log2_two_mul {n : ℕ} (h : n ≠ 0) : Nat.log 2 (2 * n) = Nat.log 2 n + 1 := by
  rw [mul_comm]; exact Nat.log_mul_base (by norm_num) h
def MWInv (d : Wd) (st0 st : St) : Prop :=
  ∃ k, st.w 40 = st0.w 40 * 2 ^ k % 2 ^ W ∧ st.w 41 = st0.w 41 / 2 ^ k ∧
    st.w d = st0.w 40 * (st0.w 41 % 2 ^ k) ∧ st.w 42 = (if st0.w 41 / 2 ^ k = 0 then 0 else 1) ∧
    KeepW (fun i => i = d ∨ IsScr i) st0 st ∧ st.ia = st0.ia ∧ st.da = st0.da ∧
    st.dirty = st0.dirty ∧ st.stk = st0.stk
theorem mulW_body (d : Wd) (hd : ¬ IsScr d) (st0 : St) (hAB : st0.w 40 * st0.w 41 < 2 ^ W) :
    Spec x W S (seqs [.ite 41 (.op (.add d d 40)) skip, .op (.shl 40 40), .op (.shr 41 41),
      .op (.nez 42 41)])
      (fun st => MWInv (W := W) d st0 st ∧ st.w 42 % 2 = 1)
      (fun st st' => MWInv (W := W) d st0 st' ∧
        Nat.log 2 (2 * st'.w 41) < Nat.log 2 (2 * st.w 41)) (fun _ => 4 * stepC W S) := by
  intro st ⟨⟨k, h40, h41, hdv, h42, hkeep, hia, hda, hdirty, hstk⟩, hb⟩
  have hk0 : st0.w 41 / 2 ^ k ≠ 0 := by
    intro hc; rw [h42, if_pos hc] at hb; simp at hb
  have d40 := scr_ne hd 40 (by decide)
  have d41 := scr_ne hd 41 (by decide)
  have d42 := scr_ne hd 42 (by decide)
  have hBk : 2 ^ k ≤ st0.w 41 := by
    by_contra hc; exact hk0 (Nat.div_eq_of_lt (by omega))
  have hA2k : st0.w 40 * 2 ^ k < 2 ^ W := lt_of_le_of_lt (Nat.mul_le_mul_left _ hBk) hAB
  have e40 : st.w 40 = st0.w 40 * 2 ^ k := by rw [h40, Nat.mod_eq_of_lt hA2k]
  have hmod := Nat.mod_pow_succ (x := st0.w 41) (b := 2) (k := k)
  have e41' : (st.w 41 / 2) = st0.w 41 / 2 ^ (k + 1) := by rw [h41, Nat.div_div_eq_div_mul, pow_succ]
  have e40' : (2 * st.w 40) % 2 ^ W = st0.w 40 * 2 ^ (k + 1) % 2 ^ W := by
    rw [e40, pow_succ]; ring_nf
  have hμ : Nat.log 2 (2 * (st.w 41 / 2)) < Nat.log 2 (2 * st.w 41) := by
    rw [log2_two_mul (n := st.w 41) (by rw [h41]; exact hk0)]
    exact Nat.lt_succ_of_le (Nat.log_mono_right (Nat.mul_div_le _ _))
  have hle : st0.w 40 * (st0.w 41 % 2 ^ (k + 1)) ≤ st0.w 40 * st0.w 41 := Nat.mul_le_mul_left _ (Nat.mod_le _ _)
  have hSS : ∀ i : Wd, ¬ (i = d ∨ IsScr i) → i ≠ 40 ∧ i ≠ 41 ∧ i ≠ 42 ∧ i ≠ d := fun i hi =>
    ⟨keep_of_scr i hi 40 (by decide), keep_of_scr i hi 41 (by decide),
      keep_of_scr i hi 42 (by decide), fun h => hi (Or.inl h)⟩
  rcases Nat.mod_two_eq_zero_or_one (st.w 41) with hp | hp
  · refine ⟨_, _, Run.seq (Run.iteF hp (run_skip _)) (Run.seq (Run.op trivial)
      (Run.seq (Run.op trivial) (Run.op trivial))), ⟨⟨k + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      exact e40'
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      exact e41'
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      rw [hdv]; rw [h41] at hp; rw [hmod, hp]; simp
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      rw [e41']
    · intro i hi
      obtain ⟨a1, a2, a3, a4⟩ := hSS i hi
      simp [Op.apply, St.set_w, a1, a2, a3]; exact hkeep i hi
    · simpa [Op.apply] using hia
    · simpa [Op.apply] using hda
    · simpa [Op.apply] using hdirty
    · simpa [Op.apply] using hstk
    · simpa [Op.apply, St.set_w] using hμ
    · show _ ≤ 4 * stepC W S
      simp only [stepC]; omega
  · refine ⟨_, _, Run.seq (Run.iteT hp (Run.op trivial)) (Run.seq (Run.op trivial)
      (Run.seq (Run.op trivial) (Run.op trivial))), ⟨⟨k + 1, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩, ?_⟩
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      exact e40'
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      exact e41'
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      rw [hdv, e40]
      rw [h41] at hp
      have : st0.w 40 * (st0.w 41 % 2 ^ (k + 1)) = st0.w 40 * (st0.w 41 % 2 ^ k) + st0.w 40 * 2 ^ k := by rw [hmod, hp]; ring
      rw [← this, Nat.mod_eq_of_lt (lt_of_le_of_lt hle hAB)]
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_false, if_true, d40, d41, d42, Ne.symm d40, Ne.symm d41, Ne.symm d42]
      rw [e41']
    · intro i hi
      obtain ⟨a1, a2, a3, a4⟩ := hSS i hi
      simp [Op.apply, St.set_w, a1, a2, a3, a4]; exact hkeep i hi
    · simpa [Op.apply] using hia
    · simpa [Op.apply] using hda
    · simpa [Op.apply] using hdirty
    · simpa [Op.apply] using hstk
    · simpa [Op.apply, St.set_w, Ne.symm d41] using hμ
    · show _ ≤ 4 * stepC W S
      simp only [stepC]; omega
theorem mulW_spec (d a b : Wd) (hd : ¬ IsScr d) (hb40 : b ≠ 40) :
    Spec x W S (mulW d a b) (fun st => (∀ i, st.w i < 2 ^ W) ∧ st.w a * st.w b < 2 ^ W)
      (fun st st' => st'.w d = st.w a * st.w b ∧ KeepW (fun i => i = d ∨ IsScr i) st st' ∧
        st'.ia = st.ia ∧ st'.da = st.da ∧ st'.dirty = st.dirty ∧ st'.stk = st.stk)
      (fun _ => 10 * (W + 2) * stepC W S) := by
  intro st ⟨hw, hab⟩
  have d40 := scr_ne hd 40 (by decide)
  have d41 := scr_ne hd 41 (by decide)
  have d42 := scr_ne hd 42 (by decide)
  have h1 := Run.op (x := x) (W := W) (S := S) (o := .copy 40 a) (st := st) trivial
  have h2 := Run.op (x := x) (W := W) (S := S) (o := .copy 41 b) (st := (Op.copy 40 a).apply x W st)
    trivial
  have h3 := Run.op (x := x) (W := W) (S := S) (o := .zero d)
    (st := (Op.copy 41 b).apply x W ((Op.copy 40 a).apply x W st)) trivial
  have h4 := Run.op (x := x) (W := W) (S := S) (o := .nez 42 41)
    (st := (Op.zero d).apply x W ((Op.copy 41 b).apply x W ((Op.copy 40 a).apply x W st))) trivial
  set stp := (Op.nez 42 41).apply x W ((Op.zero d).apply x W ((Op.copy 41 b).apply x W
    ((Op.copy 40 a).apply x W st))) with hstp
  have p40 : stp.w 40 = st.w a := by
    simp [hstp, Op.apply, St.set_w, d40, Ne.symm d40]
  have p41 : stp.w 41 = st.w b := by
    simp [hstp, Op.apply, St.set_w, d41, Ne.symm d41, hb40]
  have hAB : stp.w 40 * stp.w 41 < 2 ^ W := by rw [p40, p41]; exact hab
  obtain ⟨st', c', hl, ⟨⟨k, h40, h41, hdv, h42, hkeep, hia, hda, hdirty, hstk⟩, hbit⟩, hcl⟩ :=
    Spec.loop (x := x) (W := W) (S := S) (k := 42)
      (pre := fun s => s = stp) (Inv := MWInv (W := W) d) (μ := fun _ s => Nat.log 2 (2 * s.w 41))
      (cb := fun _ => 4 * stepC W S)
      (P := seqs [.ite 41 (.op (.add d d 40)) skip, .op (.shl 40 40), .op (.shr 41 41),
        .op (.nez 42 41)])
      (by
        rintro s rfl
        refine ⟨0, ?_, ?_, ?_, ?_, fun i _ => rfl, rfl, rfl, rfl, rfl⟩
        · rw [pow_zero, mul_one, Nat.mod_eq_of_lt (by rw [p40]; exact hw a)]
        · simp
        · simp [hstp, Op.apply, St.set_w, d42, Ne.symm d42, Nat.mod_one]
        · simp [hstp, Op.apply, St.set_w])
      (by
        rintro s0 rfl
        exact mulW_body d hd stp hAB)
      stp rfl
  have hk : stp.w 41 / 2 ^ k = 0 := by
    by_contra hc
    rw [h42, if_neg hc] at hbit; simp at hbit
  refine ⟨st', _, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 hl))),
    ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hdv, Nat.mod_eq_of_lt ((Nat.div_eq_zero_iff_lt (by positivity)).mp hk), p40, p41]
  · intro i hi
    rw [hkeep i hi]
    have i40 := keep_of_scr i hi 40 (by decide)
    have i41 := keep_of_scr i hi 41 (by decide)
    have i42 := keep_of_scr i hi 42 (by decide)
    have id : i ≠ d := fun h => hi (Or.inl h)
    simp [hstp, Op.apply, St.set_w, i40, i41, i42, id]
  · rw [hia]; simp [hstp, Op.apply]
  · rw [hda]; simp [hstp, Op.apply]
  · rw [hdirty]; simp [hstp, Op.apply]
  · rw [hstk]; simp [hstp, Op.apply]
  · simp only at hcl
    have hμ : Nat.log 2 (2 * stp.w 41) ≤ W := by
      rcases Nat.eq_zero_or_pos (stp.w 41) with h0 | h0
      · simp [h0]
      · have : 2 * stp.w 41 < 2 ^ (W + 1) := by rw [p41, pow_succ]; have := hw b; omega
        have := Nat.log_lt_of_lt_pow (by omega) this
        omega
    have : (Nat.log 2 (2 * stp.w 41) + 1) * (4 * stepC W S + ctlCost) ≤
        (W + 1) * (5 * stepC W S) := by
      apply Nat.mul_le_mul (by omega)
      simp only [stepC]; omega
    simp only [stepC] at hcl this ⊢
    nlinarith
theorem carry_step (R V t : ℕ) :
    ((R + V).testBit t = decide ((R / 2 ^ t % 2 + (R % 2 ^ t + V % 2 ^ t) / 2 ^ t + V / 2 ^ t % 2) % 2 = 1)) ∧
    (R % 2 ^ (t + 1) + V % 2 ^ (t + 1)) / 2 ^ (t + 1) =
      (R / 2 ^ t % 2 + (R % 2 ^ t + V % 2 ^ t) / 2 ^ t + V / 2 ^ t % 2) / 2 := by
  set P := 2 ^ t with hP
  have hPpos : 0 < P := by positivity
  have hR := Nat.div_add_mod R P
  have hV := Nat.div_add_mod V P
  have hu := Nat.div_add_mod (R % P + V % P) P
  have hr := Nat.mod_lt (R % P + V % P) hPpos
  set c := (R % P + V % P) / P
  set r := (R % P + V % P) % P
  constructor
  · rw [Nat.testBit_eq_decide_div_mod_eq]
    have : (R + V) / P = R / P + V / P + c := by
      have e : R + V = P * (R / P + V / P + c) + r := by
        nlinarith
      rw [e, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hr]; ring
    rw [this, decide_eq_decide]
    generalize R / P = x
    generalize V / P = y
    omega
  · rw [Nat.mod_pow_succ, Nat.mod_pow_succ, ← hP, pow_succ, ← hP]
    have e : R % P + P * (R / P % 2) + (V % P + P * (V / P % 2)) =
        P * (R / P % 2 + c + V / P % 2) + r := by nlinarith
    rw [e, ← Nat.div_div_eq_div_mul, Nat.mul_add_div hPpos, Nat.div_eq_of_lt hr, add_zero]
theorem writeReg_zero (D : List Bool) (a v : ℕ) : writeReg D a 0 v = D := by
  apply List.ext_getElem (by simp [writeReg])
  intro p h1 h2
  simp [writeReg]
theorem writeReg_succ_set (D : List Bool) (a t v : ℕ) :
    (writeReg D a t v).set (a + t) (v.testBit t) = writeReg D a (t + 1) v := by
  apply List.ext_getElem (by simp [writeReg])
  intro p h1 h2
  simp only [writeReg, List.getElem_set, List.getElem_mapIdx]
  by_cases hp : a + t = p
  · subst hp; simp
  · rw [if_neg hp]
    by_cases hq : a ≤ p ∧ p < a + t
    · rw [if_pos hq, if_pos (by omega)]
    · rw [if_neg hq, if_neg (by omega)]
theorem writeReg_mod (D : List Bool) (a K v : ℕ) : writeReg D a K (v % 2 ^ K) = writeReg D a K v := by
  apply List.ext_getElem (by simp [writeReg])
  intro p h1 h2
  simp only [writeReg, List.getElem_mapIdx]
  split_ifs with h
  · rw [Nat.testBit_mod_two_pow]; simp; omega
  · rfl
def RAInv (st0 st : St) : Prop :=
  ∃ t, t ≤ st0.w KW ∧ st.w 44 = st0.w KW - t ∧ st.w 47 = st0.w 47 + t ∧
    st.w 40 = st0.w 40 / 2 ^ t ∧
    st.w 41 = (regVal st0.dirty (st0.w 47) (st0.w KW) % 2 ^ t + st0.w 40 % 2 ^ t) / 2 ^ t ∧
    st.dirty = writeReg st0.dirty (st0.w 47) t (regVal st0.dirty (st0.w 47) (st0.w KW) + st0.w 40) ∧
    st.w 46 = (if st0.w KW - t = 0 then 0 else 1) ∧
    KeepW IsScr st0 st ∧ st.ia = st0.ia ∧ st.stk = st0.stk
theorem regAdd_body (st0 : St) (hctx : MacCtx W st0) (hlen : st0.w 47 + st0.w KW ≤ st0.dirty.length)
    (hlt : st0.w 47 + st0.w KW < 2 ^ W) :
    Spec x W S (seqs [.op (.setDA 47), .op (.readD 45), .op (.add 42 45 41),
      .op (.band 45 40 oneW), .op (.add 42 42 45), .op (.writeD 42), .op (.shr 41 42),
      .op (.shr 40 40), .op (.inc 47), .op (.dec 44), .op (.nez 46 44)])
      (fun st => RAInv st0 st ∧ st.w 46 % 2 = 1)
      (fun st st' => RAInv st0 st' ∧ st'.w 44 < st.w 44) (fun _ => 11 * stepC W S) := by
  intro st ⟨⟨t, ht, h44, h47, h40, h41, hdirty, h46, hkeep, hia, hstk⟩, hb⟩
  have htK : t < st0.w KW := by
    by_contra hc
    rw [h46, if_pos (by omega)] at hb; simp at hb
  have hone : st.w oneW = 1 := by rw [hkeep oneW (by decide)]; exact hctx.one
  have hone' : st.w 12 = 1 := hone
  have hKW := hctx.KW_lt
  have hW4 : 4 ≤ 2 ^ W := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) (by have := hctx.K_pos; omega)
  set R0 := regVal st0.dirty (st0.w 47) (st0.w KW) with hR0
  set V := st0.w 40 with hV
  obtain ⟨cs1, cs2⟩ := carry_step R0 V t
  have hc1 : (R0 % 2 ^ t + V % 2 ^ t) / 2 ^ t ≤ 1 := by
    have := Nat.mod_lt R0 (show 0 < 2 ^ t by positivity)
    have := Nat.mod_lt V (show 0 < 2 ^ t by positivity)
    have : (R0 % 2 ^ t + V % 2 ^ t) < 2 * 2 ^ t := by omega
    have := (Nat.div_lt_iff_lt_mul (show 0 < 2 ^ t by positivity)).mpr this
    omega
  have hbit : st.dirty.getD (st.w 47) false = R0.testBit t := by
    rw [hdirty, h47, writeReg_getD_outside _ _ _ _ _ (Or.inr le_rfl), hR0, regVal_testBit]
    simp [htK]
  have hb01 : (if R0.testBit t = true then 1 else 0) = R0 / 2 ^ t % 2 := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (R0 / 2 ^ t) with h | h <;> simp [h]
  have hvb : st.w 40 &&& 1 = V / 2 ^ t % 2 := by rw [h40, Nat.and_one_is_mod]
  set cr := (R0 % 2 ^ t + V % 2 ^ t) / 2 ^ t with hcr
  have hs3 : (R0 / 2 ^ t % 2 + cr) % 2 ^ W = R0 / 2 ^ t % 2 + cr := by
    apply Nat.mod_eq_of_lt; have := Nat.mod_lt (R0 / 2 ^ t) two_pos; omega
  have hs5 : (R0 / 2 ^ t % 2 + cr + V / 2 ^ t % 2) % 2 ^ W =
      R0 / 2 ^ t % 2 + cr + V / 2 ^ t % 2 := by
    apply Nat.mod_eq_of_lt
    have := Nat.mod_lt (R0 / 2 ^ t) two_pos; have := Nat.mod_lt (V / 2 ^ t) two_pos; omega
  refine ⟨_, _, Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.op trivial)
    (Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.op trivial)
    (Run.seq (Run.op trivial) (Run.seq (Run.op trivial) (Run.seq (Run.op trivial)
    (Run.seq (Run.op trivial) (Run.op trivial)))))))))), ?_, ?_⟩
  · have e44 : (st.w 44 + (2 ^ W - 1)) % 2 ^ W = st0.w KW - (t + 1) := by
      rw [h44, dec_mod (by omega) (by omega)]; omega
    refine ⟨⟨t + 1, by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_true, if_false, e44]
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_true, if_false, h47]
      exact inc_mod (by omega)
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_true, if_false, h40]
      rw [Nat.div_div_eq_div_mul, pow_succ]
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_true, if_false, hbit, hb01, oneW, hone',
        hvb, h41, hs3, hs5]
      rw [cs2]
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_true, if_false, St.set_dirty, St.set_da,
        hbit, hb01, oneW, hone', hvb, h41, hs3, hs5]
      rw [hdirty, h47, ← writeReg_succ_set, cs1]
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_true, if_false, e44]
    · intro i hi
      have i40 : i ≠ 40 := fun h => hi (by rw [h]; decide)
      have i41 : i ≠ 41 := fun h => hi (by rw [h]; decide)
      have i42 : i ≠ 42 := fun h => hi (by rw [h]; decide)
      have i44 : i ≠ 44 := fun h => hi (by rw [h]; decide)
      have i45 : i ≠ 45 := fun h => hi (by rw [h]; decide)
      have i46 : i ≠ 46 := fun h => hi (by rw [h]; decide)
      have i47 : i ≠ 47 := fun h => hi (by rw [h]; decide)
      simp only [Op.apply, St.set_w, i40, i41, i42, i44, i45, i46, i47, if_false]
      exact hkeep i hi
    · simpa [Op.apply] using hia
    · simpa [Op.apply] using hstk
    · simp only [Op.apply, St.set_w, Fin.reduceEq, if_true, if_false, e44]
      omega
  · show _ ≤ 11 * stepC W S
    simp only [stepC]; omega
theorem MacCtx.of_keep {st st' : St} (h : MacCtx W st) (hk : KeepW IsScr st st') : MacCtx W st' := by
  have e1 := hk oneW (by decide)
  have e2 := hk KW (by decide)
  have e3 := hk P2W (by decide)
  have e4 := hk LW (by decide)
  exact ⟨by rw [e1]; exact h.one, by rw [e2]; exact h.K_pos, by rw [e3, e2]; exact h.P2,
    by rw [e2]; exact h.KW_lt, by rw [e4]; exact h.LW_lt⟩
theorem regAdd_spec (a v : Wd) (ha : ¬ IsScr a) :
    Spec x W S (regAdd a v)
      (fun st => MacCtx W st ∧ (∀ i, st.w i < 2 ^ W) ∧ st.w a + st.w KW ≤ st.dirty.length ∧
        st.w a + st.w KW < 2 ^ W)
      (fun st st' => st'.dirty = writeReg st.dirty (st.w a) (st.w KW)
          ((regVal st.dirty (st.w a) (st.w KW) + st.w v) % 2 ^ st.w KW) ∧
        KeepW IsScr st st' ∧ st'.ia = st.ia ∧ st'.stk = st.stk)
      (fun st => (12 * st.w KW + 17) * stepC W S) := by
  intro st ⟨hctx, hw, hlen, hlt⟩
  have a40 := scr_ne ha 40 (by decide)
  have a41 := scr_ne ha 41 (by decide)
  have h1 := Run.op (x := x) (W := W) (S := S) (o := .copy 40 v) (st := st) trivial
  have h2 := Run.op (x := x) (W := W) (S := S) (o := .zero 41) (st := (Op.copy 40 v).apply x W st)
    trivial
  have h3 := Run.op (x := x) (W := W) (S := S) (o := .copy 47 a)
    (st := (Op.zero 41).apply x W ((Op.copy 40 v).apply x W st)) trivial
  have h4 := Run.op (x := x) (W := W) (S := S) (o := .copy 44 KW)
    (st := (Op.copy 47 a).apply x W ((Op.zero 41).apply x W ((Op.copy 40 v).apply x W st))) trivial
  have h5 := Run.op (x := x) (W := W) (S := S) (o := .nez 46 44)
    (st := (Op.copy 44 KW).apply x W ((Op.copy 47 a).apply x W ((Op.zero 41).apply x W
      ((Op.copy 40 v).apply x W st)))) trivial
  set stp := (Op.nez 46 44).apply x W ((Op.copy 44 KW).apply x W ((Op.copy 47 a).apply x W
    ((Op.zero 41).apply x W ((Op.copy 40 v).apply x W st)))) with hstp
  have hkp : KeepW IsScr st stp := by
    intro i hi
    have i40 : i ≠ 40 := fun h => hi (by rw [h]; decide)
    have i41 : i ≠ 41 := fun h => hi (by rw [h]; decide)
    have i44 : i ≠ 44 := fun h => hi (by rw [h]; decide)
    have i46 : i ≠ 46 := fun h => hi (by rw [h]; decide)
    have i47 : i ≠ 47 := fun h => hi (by rw [h]; decide)
    simp [hstp, Op.apply, St.set_w, i40, i41, i44, i46, i47]
  have pK : stp.w KW = st.w KW := hkp KW (by decide)
  have p47 : stp.w 47 = st.w a := by simp [hstp, Op.apply, St.set_w, a40, a41]
  have p40 : stp.w 40 = st.w v := by simp [hstp, Op.apply, St.set_w]
  have pdirty : stp.dirty = st.dirty := by simp [hstp, Op.apply]
  have pctx : MacCtx W stp := hctx.of_keep hkp
  obtain ⟨st', c', hl, ⟨⟨t, ht, h44, h47, h40, h41, hdirty, h46, hkeep, hia, hstk⟩, hbit⟩, hcl⟩ :=
    Spec.loop (x := x) (W := W) (S := S) (k := 46)
      (pre := fun s => s = stp) (Inv := RAInv) (μ := fun _ s => s.w 44)
      (cb := fun _ => 11 * stepC W S)
      (P := seqs [.op (.setDA 47), .op (.readD 45), .op (.add 42 45 41),
        .op (.band 45 40 oneW), .op (.add 42 42 45), .op (.writeD 42), .op (.shr 41 42),
        .op (.shr 40 40), .op (.inc 47), .op (.dec 44), .op (.nez 46 44)])
      (by
        rintro s rfl
        refine ⟨0, Nat.zero_le _, ?_, ?_, ?_, ?_, ?_, ?_, fun i _ => rfl, rfl, rfl⟩
        · rw [pK, Nat.sub_zero]; simp [hstp, Op.apply, St.set_w, KW]
        · simp
        · simp
        · simp [hstp, Op.apply, St.set_w, Nat.mod_one]
        · rw [writeReg_zero]
        · rw [pK, Nat.sub_zero]; simp [hstp, Op.apply, St.set_w, KW]
          split_ifs with h1 <;> simp [h1])
      (by
        rintro s0 rfl
        exact regAdd_body stp pctx (by rw [p47, pK, pdirty]; exact hlen) (by rw [p47, pK]; exact hlt))
      stp rfl
  have htK : t = stp.w KW := by
    by_contra hc
    rw [h46, if_neg (by omega)] at hbit; simp at hbit
  refine ⟨st', _, Run.seq h1 (Run.seq h2 (Run.seq h3 (Run.seq h4 (Run.seq h5 hl)))),
    ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hdirty, htK, ← writeReg_mod, pK, p47, pdirty, p40]
  · intro i hi; rw [hkeep i hi, hkp i hi]
  · rw [hia]; simp [hstp, Op.apply]
  · rw [hstk]; simp [hstp, Op.apply]
  · simp only at hcl
    have hμ : stp.w 44 = st.w KW := by simp [hstp, Op.apply, St.set_w, KW]
    rw [hμ] at hcl
    simp only [stepC] at hcl ⊢
    nlinarith
theorem regSub_spec (a v : Wd) (ha : ¬ IsScr a) (hv : ¬ IsScr v) :
    Spec x W S (regSub a v)
      (fun st => MacCtx W st ∧ (∀ i, st.w i < 2 ^ W) ∧ st.w a + st.w KW ≤ st.dirty.length ∧
        st.w a + st.w KW < 2 ^ W)
      (fun st st' => st'.dirty = writeReg st.dirty (st.w a) (st.w KW)
          ((regVal st.dirty (st.w a) (st.w KW) + (2 ^ st.w KW - st.w v % 2 ^ st.w KW))
            % 2 ^ st.w KW) ∧
        KeepW IsScr st st' ∧ st'.ia = st.ia ∧ st'.stk = st.stk)
      (fun st => 20 * (st.w KW + 2) * stepC W S) := by
  intro st ⟨hctx, hw, hlen, hlt⟩
  set K := st.w KW with hK
  have hP2 : st.w P2W = 2 ^ K := hctx.P2
  have hP2' : st.w 8 = 2 ^ K := hctx.P2
  have hKW := hctx.KW_lt
  have hKpos := hctx.K_pos
  have hKW2 : 2 ^ K < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hKW
  have hK2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hKpos
  set st5 := (Op.band 37 37 36).apply x W ((Op.sub 37 P2W 37).apply x W ((Op.band 37 v 36).apply x W
    ((Op.dec 36).apply x W ((Op.copy 36 P2W).apply x W st)))) with hst5
  have e36 : st5.w 36 = 2 ^ K - 1 := by
    simp [hst5, Op.apply, St.set_w, P2W, hP2']; exact dec_mod (by omega) hKW2
  have e37 : st5.w 37 = (2 ^ K - st.w v % 2 ^ K) % 2 ^ K := by
    have hm : (2 ^ K + (2 ^ W - 1)) % 2 ^ W = 2 ^ K - 1 := dec_mod (by omega) hKW2
    simp only [hst5, Op.apply, St.set_w, P2W, Fin.reduceEq, if_true, if_false, hP2', hm]
    have hvm : st.w v &&& (2 ^ K - 1) = st.w v % 2 ^ K := Nat.and_two_pow_sub_one_eq_mod _ _
    have hv36 := scr_ne hv 36 (by decide)
    · simp only [hv36, if_false, hvm]
      have hlt' : st.w v % 2 ^ K < 2 ^ K := Nat.mod_lt _ (by positivity)
      rw [show (2 ^ K + (2 ^ W - st.w v % 2 ^ K)) % 2 ^ W = 2 ^ K - st.w v % 2 ^ K by
        rw [show 2 ^ K + (2 ^ W - st.w v % 2 ^ K) = (2 ^ K - st.w v % 2 ^ K) + 2 ^ W by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]]
      exact Nat.and_two_pow_sub_one_eq_mod _ _
  have hk5 : KeepW IsScr st st5 := by
    intro i hi
    have i36 : i ≠ 36 := fun h => hi (by rw [h]; decide)
    have i37 : i ≠ 37 := fun h => hi (by rw [h]; decide)
    simp [hst5, Op.apply, St.set_w, i36, i37]
  have a5 : st5.w a = st.w a := hk5 a ha
  have K5 : st5.w KW = K := hk5 KW (by decide)
  have d5 : st5.dirty = st.dirty := by simp [hst5, Op.apply]
  have hw5 : ∀ i, st5.w i < 2 ^ W := by
    intro i
    by_cases hi : IsScr i
    · by_cases i36 : i = 36
      · rw [i36, e36]; omega
      · by_cases i37 : i = 37
        · rw [i37, e37]; have := Nat.mod_lt (2 ^ K - st.w v % 2 ^ K) (show 0 < 2 ^ K by positivity)
          omega
        · simp only [hst5, Op.apply, St.set_w, i36, i37, if_false]; exact hw i
    · rw [hk5 i hi]; exact hw i
  obtain ⟨st', c', hr, ⟨hd', hk', hia', hstk'⟩, hc'⟩ := regAdd_spec (x := x) (W := W) (S := S) a 37 ha st5
    ⟨hctx.of_keep hk5, hw5, by rw [a5, K5, d5]; exact hlen, by rw [a5, K5]; exact hlt⟩
  refine ⟨st', _, Run.seq (Run.op (x := x) (W := W) (S := S) (o := .copy 36 P2W) (st := st) trivial)
      (Run.seq (Run.op (o := .dec 36) trivial) (Run.seq (Run.op (o := .band 37 v 36) trivial)
        (Run.seq (Run.op (o := .sub 37 P2W 37) trivial) (Run.seq (Run.op (o := .band 37 37 36) trivial)
          hr)))), ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hd', a5, K5, d5, e37, Nat.add_mod_mod]
  · intro i hi; rw [hk' i hi, hk5 i hi]
  · rw [hia']; simp [hst5, Op.apply]
  · rw [hstk']; simp [hst5, Op.apply]
  · simp only [K5] at hc'
    simp only [stepC] at hc' ⊢
    nlinarith
theorem regAddS_spec (pos : Bool) (a v : Wd) (ha : ¬ IsScr a) (hv : ¬ IsScr v) :
    Spec x W S (regAddS pos a v)
      (fun st => MacCtx W st ∧ (∀ i, st.w i < 2 ^ W) ∧ st.w a + st.w KW ≤ st.dirty.length ∧
        st.w a + st.w KW < 2 ^ W)
      (fun st st' => st'.dirty = writeReg st.dirty (st.w a) (st.w KW)
          (if pos then (regVal st.dirty (st.w a) (st.w KW) + st.w v) % 2 ^ st.w KW
           else (regVal st.dirty (st.w a) (st.w KW) + (2 ^ st.w KW - st.w v % 2 ^ st.w KW))
              % 2 ^ st.w KW) ∧
        KeepW IsScr st st' ∧ st'.ia = st.ia ∧ st'.stk = st.stk)
      (fun st => 20 * (st.w KW + 2) * stepC W S) := by
  cases pos
  · simpa [regAddS] using regSub_spec (x := x) (W := W) (S := S) a v ha hv
  · refine Spec.conseq (regAdd_spec (x := x) (W := W) (S := S) a v ha) (fun st h => h)
      (fun st st' _ h => by simpa using h) (fun st _ => ?_)
    simp only [stepC]; nlinarith
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
inductive RName where
  | out (v : NodeRef) (ℓ : ℕ)
  | help (lam i a : ℕ)
abbrev Regs (N : ℕ) := RName → ZMod N
def defaultGate : SymGate := ⟨[], []⟩
def gateAt (C : SymCircuit) (v : NodeRef) : SymGate :=
  (C.layers.getD (v.layer - 1) []).getD v.index defaultGate
def modOf (f : ℕ) : ℕ := 2 ^ (Nat.log 2 f + 1)
variable (C : SymCircuit) (N : ℕ)
def NodeOK (bound : ℕ) (v : NodeRef) : Prop := C.ValidRef bound v
instance (bound : ℕ) (v : NodeRef) : Decidable (NodeOK C bound v) := by
  unfold NodeOK SymCircuit.ValidRef; infer_instance
def gateIdx (ρ : Regs N) (g : SymGate) (ℓ : ℕ) : ℕ :=
  (g.inputs.map (fun u => (ρ (.out u ℓ)).val)).sum % modOf g.inputs.length
def hitCount (g : SymGate) (j a : ℕ) : ℕ :=
  ((Finset.range (g.inputs.length + 1)).filter
    (fun t => g.table.getD t false = true ∧
      (a + t) % modOf g.inputs.length = j % modOf g.inputs.length)).card
def stepI (ℓ : ℕ) (sgn : ZMod N) (ρ : Regs N) : Regs N := fun r =>
  match r with
  | .out v ℓ' =>
    if ℓ' = ℓ ∧ NodeOK C (ℓ + 1) v ∧ v.layer = ℓ then
      ρ r + sgn * ρ (.help v.layer v.index (gateIdx N ρ (gateAt C v) (ℓ - 1)))
    else if ℓ' = ℓ ∧ NodeOK C ℓ v then ρ r + sgn * ρ (.out v (ℓ - 1))
    else ρ r
  | .help _ _ _ => ρ r
def stepIII (ℓ : ℕ) (sgn : ZMod N) (ρ : Regs N) : Regs N := fun r =>
  match r with
  | .out v ℓ' =>
    if ℓ' = ℓ ∧ NodeOK C ℓ v then ρ r + sgn * ρ (.out v (ℓ - 1)) else ρ r
  | .help lam i a =>
    if lam = ℓ ∧ NodeOK C (ℓ + 1) ⟨lam, i⟩ ∧ a < modOf (gateAt C ⟨lam, i⟩).inputs.length then
      ρ r + sgn * (hitCount (gateAt C ⟨lam, i⟩) (gateIdx N ρ (gateAt C ⟨lam, i⟩) (ℓ - 1)) a : ZMod N)
    else ρ r
def stepV (ℓ : ℕ) (sgn : ZMod N) (ρ : Regs N) : Regs N := fun r =>
  match r with
  | .out v ℓ' =>
    if ℓ' = ℓ ∧ NodeOK C (ℓ + 1) v ∧ v.layer = ℓ then
      ρ r + sgn * ρ (.help v.layer v.index (gateIdx N ρ (gateAt C v) (ℓ - 1)))
    else ρ r
  | .help _ _ _ => ρ r
def stepIn (x : List Bool) (sgn : ZMod N) (ρ : Regs N) : Regs N := fun r =>
  match r with
  | .out v ℓ' =>
    if ℓ' = 0 ∧ v.layer = 0 ∧ v.index < C.numInputs then
      ρ r + sgn * (if x.getD v.index false then 1 else 0)
    else ρ r
  | .help _ _ _ => ρ r
def cookA (x : List Bool) : ℕ → Bool → Regs N → Regs N
  | 0, true => stepIn C N x 1
  | 0, false => stepIn C N x (-1)
  | ℓ + 1, true => fun ρ =>
      stepV C N (ℓ + 1) 1 (cookA x ℓ false (stepIII C N (ℓ + 1) 1
        (cookA x ℓ true (stepI C N (ℓ + 1) (-1) ρ))))
  | ℓ + 1, false => fun ρ =>
      stepI C N (ℓ + 1) 1 (cookA x ℓ false (stepIII C N (ℓ + 1) (-1)
        (cookA x ℓ true (stepV C N (ℓ + 1) (-1) ρ))))
def nodeVal (x : List Bool) (v : NodeRef) : Bool := nodeValue (C.allValues x) v
def ModsDivide : Prop :=
  ∀ lam, ∀ g ∈ C.layers.getD lam [], modOf g.inputs.length ∣ N
theorem foldl_vals_prefix (ls : List (List SymGate)) : ∀ init : List (List Bool),
    ∃ suf, ls.foldl (fun vals layer => vals ++ [layer.map (SymGate.eval vals)]) init = init ++ suf ∧
      suf.length = ls.length := by
  induction ls with
  | nil => intro init; exact ⟨[], by simp, rfl⟩
  | cons l ls ih =>
    intro init
    obtain ⟨suf, h1, h2⟩ := ih (init ++ [l.map (SymGate.eval init)])
    refine ⟨[l.map (SymGate.eval init)] ++ suf, ?_, ?_⟩
    · rw [List.foldl_cons, h1, List.append_assoc]
    · simp [h2]
theorem getD_append_left' {α : Type} (l l' : List α) (d : α) (n : ℕ) (h : n < l.length) :
    (l ++ l').getD n d = l.getD n d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]
theorem nodeVal_input (C : SymCircuit) (x : List Bool) (v : NodeRef) (h : v.layer = 0) :
    nodeValue (C.allValues x) v = x.getD v.index false := by
  obtain ⟨suf, h1, _⟩ := foldl_vals_prefix C.layers [x]
  unfold nodeValue SymCircuit.allValues
  rw [h1, h, getD_append_left' _ _ _ _ (by simp)]
  simp
theorem nodeVal_gate (C : SymCircuit) (x : List Bool) (hC : C.WellFormed) (v : NodeRef)
    (h1 : 1 ≤ v.layer) (h2 : v.index < C.layerSize v.layer) :
    nodeValue (C.allValues x) v =
      ((C.layers.getD (v.layer - 1) []).getD v.index ⟨[], []⟩).table.getD
        ((((C.layers.getD (v.layer - 1) []).getD v.index ⟨[], []⟩).inputs.map
          (nodeValue (C.allValues x))).count true) false := by
  obtain ⟨lam, i⟩ := v
  simp only at h1 h2 ⊢
  obtain ⟨L, rfl⟩ : ∃ L, lam = L + 1 := ⟨lam - 1, by omega⟩
  simp only [SymCircuit.layerSize] at h2
  simp only [Nat.add_sub_cancel]
  have hlt : L < C.layers.length := by
    by_contra hc
    rw [List.getD_eq_default _ _ (by omega)] at h2
    simp at h2
  have hlay : C.layers.getD L [] = C.layers[L] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  rw [hlay] at h2 ⊢
  have hsplit : C.layers = C.layers.take L ++ (C.layers[L] :: C.layers.drop (L + 1)) := by
    rw [← List.drop_eq_getElem_cons hlt, List.take_append_drop]
  obtain ⟨suf1, hP, hP1⟩ := foldl_vals_prefix (C.layers.take L) [x]
  set P := (C.layers.take L).foldl (fun vals layer => vals ++ [layer.map (SymGate.eval vals)]) [x]
    with hPdef
  have hPlen : P.length = L + 1 := by
    rw [hP]; simp [hP1]; omega
  obtain ⟨suf2, hF, _⟩ := foldl_vals_prefix (C.layers.drop (L + 1))
    (P ++ [C.layers[L].map (SymGate.eval P)])
  have hFull : C.allValues x = P ++ [C.layers[L].map (SymGate.eval P)] ++ suf2 := by
    unfold SymCircuit.allValues
    conv_lhs => rw [hsplit]
    rw [List.foldl_append, List.foldl_cons, ← hPdef, hF]
  have hgi : (C.layers[L]).getD i ⟨[], []⟩ = (C.layers[L])[i] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rw [hgi]
  have hmem : (C.layers[L])[i] ∈ C.layers.getD L [] := by rw [hlay]; exact List.getElem_mem h2
  have hagree : ∀ u ∈ ((C.layers[L])[i]).inputs,
      nodeValue P u = nodeValue (C.allValues x) u := by
    intro u hu
    have hv := hC.input_valid L _ hmem u hu
    unfold nodeValue
    rw [hFull, List.append_assoc, getD_append_left' _ _ _ _ (by rw [hPlen]; exact hv.1)]
  have hev : SymGate.eval P ((C.layers[L])[i]) =
      ((C.layers[L])[i]).table.getD
        ((((C.layers[L])[i]).inputs.map (nodeValue (C.allValues x))).count true) false := by
    unfold SymGate.eval
    rw [List.map_congr_left hagree]
  rw [← hev]
  unfold nodeValue
  rw [hFull, List.append_assoc, List.getD_append_right _ _ _ _ (by simp only [hPlen]; omega)]
  simp [hPlen, List.getD_eq_getElem?_getD, h2]
def lvl : RName → ℕ
  | .out _ ℓ' => ℓ'
  | .help lam _ _ => lam
variable {C N}
theorem gateIdx_congr {ρ ρ' : Regs N} (g : SymGate) (k : ℕ)
    (h : ∀ u, ρ (.out u k) = ρ' (.out u k)) : gateIdx N ρ g k = gateIdx N ρ' g k := by
  unfold gateIdx; simp only [h]
theorem stepI_frame (L : ℕ) (s : ZMod N) (ρ : Regs N) (r : RName) (h : lvl r ≠ L) :
    stepI C N L s ρ r = ρ r := by
  cases r with
  | out v ℓ' => simp only [lvl] at h; simp [stepI, h]
  | help => rfl
theorem stepV_frame (L : ℕ) (s : ZMod N) (ρ : Regs N) (r : RName) (h : lvl r ≠ L) :
    stepV C N L s ρ r = ρ r := by
  cases r with
  | out v ℓ' => simp only [lvl] at h; simp [stepV, h]
  | help => rfl
theorem stepIII_frame (L : ℕ) (s : ZMod N) (ρ : Regs N) (r : RName) (h : lvl r ≠ L) :
    stepIII C N L s ρ r = ρ r := by
  cases r with
  | out v ℓ' => simp only [lvl] at h; simp [stepIII, h]
  | help lam i a => simp only [lvl] at h; simp [stepIII, h]
theorem stepIn_frame (x : List Bool) (s : ZMod N) (ρ : Regs N) (r : RName) (h : lvl r ≠ 0) :
    stepIn C N x s ρ r = ρ r := by
  cases r with
  | out v ℓ' => simp only [lvl] at h; simp [stepIn, h]
  | help => rfl
theorem stepI_help (L : ℕ) (s : ZMod N) (ρ : Regs N) (a b c : ℕ) :
    stepI C N L s ρ (.help a b c) = ρ (.help a b c) := rfl
theorem stepV_help (L : ℕ) (s : ZMod N) (ρ : Regs N) (a b c : ℕ) :
    stepV C N L s ρ (.help a b c) = ρ (.help a b c) := rfl
theorem stepI_out (L : ℕ) (s : ZMod N) (ρ : Regs N) (v : NodeRef) (ℓ' : ℕ) :
    stepI C N L s ρ (.out v ℓ') =
      if ℓ' = L ∧ NodeOK C (L + 1) v ∧ v.layer = L then
        ρ (.out v ℓ') + s * ρ (.help v.layer v.index (gateIdx N ρ (gateAt C v) (L - 1)))
      else if ℓ' = L ∧ NodeOK C L v then ρ (.out v ℓ') + s * ρ (.out v (L - 1))
      else ρ (.out v ℓ') := rfl
theorem stepV_out (L : ℕ) (s : ZMod N) (ρ : Regs N) (v : NodeRef) (ℓ' : ℕ) :
    stepV C N L s ρ (.out v ℓ') =
      if ℓ' = L ∧ NodeOK C (L + 1) v ∧ v.layer = L then
        ρ (.out v ℓ') + s * ρ (.help v.layer v.index (gateIdx N ρ (gateAt C v) (L - 1)))
      else ρ (.out v ℓ') := rfl
theorem stepIII_out (L : ℕ) (s : ZMod N) (ρ : Regs N) (v : NodeRef) (ℓ' : ℕ) :
    stepIII C N L s ρ (.out v ℓ') =
      if ℓ' = L ∧ NodeOK C L v then ρ (.out v ℓ') + s * ρ (.out v (L - 1)) else ρ (.out v ℓ') :=
  rfl
theorem stepIII_help (L : ℕ) (s : ZMod N) (ρ : Regs N) (lam i a : ℕ) :
    stepIII C N L s ρ (.help lam i a) =
      if lam = L ∧ NodeOK C (L + 1) ⟨lam, i⟩ ∧ a < modOf (gateAt C ⟨lam, i⟩).inputs.length then
        ρ (.help lam i a) + s * (hitCount (gateAt C ⟨lam, i⟩)
          (gateIdx N ρ (gateAt C ⟨lam, i⟩) (L - 1)) a : ZMod N)
      else ρ (.help lam i a) := rfl
theorem stepIn_out (x : List Bool) (s : ZMod N) (ρ : Regs N) (v : NodeRef) (ℓ' : ℕ) :
    stepIn C N x s ρ (.out v ℓ') =
      if ℓ' = 0 ∧ v.layer = 0 ∧ v.index < C.numInputs then
        ρ (.out v ℓ') + s * (if x.getD v.index false then 1 else 0)
      else ρ (.out v ℓ') := rfl
def Agree (M : ℕ) (ρ ρ' : Regs N) : Prop := ∀ r, lvl r ≤ M → ρ r = ρ' r
theorem stepI_local {M L : ℕ} (hL : L ≤ M) (s : ZMod N) {ρ ρ' : Regs N} (h : Agree M ρ ρ') :
    Agree M (stepI C N L s ρ) (stepI C N L s ρ') := by
  intro r hr
  cases r with
  | help => exact h _ hr
  | out v ℓ' =>
    rw [stepI_out, stepI_out]
    have e1 := h (.out v ℓ') hr
    have hg := gateIdx_congr (N := N) (gateAt C v) (L - 1)
      (fun u => h (.out u (L - 1)) (by simp [lvl]; omega)) (ρ := ρ) (ρ' := ρ')
    split_ifs with h1 h2
    · rw [e1, hg, h (.help _ _ _) (by simp [lvl]; omega)]
    · rw [e1, h (.out v (L - 1)) (by simp [lvl]; omega)]
    · exact e1
theorem stepV_local {M L : ℕ} (hL : L ≤ M) (s : ZMod N) {ρ ρ' : Regs N} (h : Agree M ρ ρ') :
    Agree M (stepV C N L s ρ) (stepV C N L s ρ') := by
  intro r hr
  cases r with
  | help => exact h _ hr
  | out v ℓ' =>
    rw [stepV_out, stepV_out]
    have e1 := h (.out v ℓ') hr
    have hg := gateIdx_congr (N := N) (gateAt C v) (L - 1)
      (fun u => h (.out u (L - 1)) (by simp [lvl]; omega)) (ρ := ρ) (ρ' := ρ')
    split_ifs with h1
    · rw [e1, hg, h (.help _ _ _) (by simp [lvl]; omega)]
    · exact e1
theorem stepIII_local {M L : ℕ} (hL : L ≤ M) (s : ZMod N) {ρ ρ' : Regs N} (h : Agree M ρ ρ') :
    Agree M (stepIII C N L s ρ) (stepIII C N L s ρ') := by
  intro r hr
  cases r with
  | help lam i a =>
    rw [stepIII_help, stepIII_help]
    have e1 := h (.help lam i a) hr
    have hg := gateIdx_congr (N := N) (gateAt C ⟨lam, i⟩) (L - 1)
      (fun u => h (.out u (L - 1)) (by simp [lvl]; omega)) (ρ := ρ) (ρ' := ρ')
    split_ifs with h1
    · rw [e1, hg]
    · exact e1
  | out v ℓ' =>
    rw [stepIII_out, stepIII_out]
    have e1 := h (.out v ℓ') hr
    split_ifs with h1
    · rw [e1, h (.out v (L - 1)) (by simp [lvl]; omega)]
    · exact e1
theorem stepIn_local {M : ℕ} (x : List Bool) (s : ZMod N) {ρ ρ' : Regs N} (h : Agree M ρ ρ') :
    Agree M (stepIn C N x s ρ) (stepIn C N x s ρ') := by
  intro r hr
  cases r with
  | help => exact h _ hr
  | out v ℓ' =>
    rw [stepIn_out, stepIn_out, h (.out v ℓ') hr]
theorem cookA_frame (x : List Bool) : ∀ (ℓ : ℕ) (b : Bool) (ρ : Regs N) (r : RName),
    ℓ < lvl r → cookA C N x ℓ b ρ r = ρ r := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro b ρ r hr
    cases b <;> exact stepIn_frame x _ ρ r (by omega)
  | succ ℓ ih =>
    intro b ρ r hr
    cases b
    · simp only [cookA]
      rw [stepI_frame _ _ _ _ (by omega), ih _ _ _ (by omega), stepIII_frame _ _ _ _ (by omega),
        ih _ _ _ (by omega), stepV_frame _ _ _ _ (by omega)]
    · simp only [cookA]
      rw [stepV_frame _ _ _ _ (by omega), ih _ _ _ (by omega), stepIII_frame _ _ _ _ (by omega),
        ih _ _ _ (by omega), stepI_frame _ _ _ _ (by omega)]
theorem cookA_local (x : List Bool) : ∀ (ℓ : ℕ) (b : Bool) (M : ℕ), ℓ ≤ M →
    ∀ ρ ρ' : Regs N, Agree M ρ ρ' → Agree M (cookA C N x ℓ b ρ) (cookA C N x ℓ b ρ') := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro b M _ ρ ρ' h
    cases b <;> exact stepIn_local x _ h
  | succ ℓ ih =>
    intro b M hM ρ ρ' h
    cases b
    · simp only [cookA]
      exact stepI_local hM _ (ih _ _ (by omega) _ _ (stepIII_local hM _
        (ih _ _ (by omega) _ _ (stepV_local hM _ h))))
    · simp only [cookA]
      exact stepV_local hM _ (ih _ _ (by omega) _ _ (stepIII_local hM _
        (ih _ _ (by omega) _ _ (stepI_local hM _ h))))
theorem stepI_cancel {L : ℕ} (hL : 1 ≤ L) {s s' : ZMod N} (hs : s + s' = 0) (ρ : Regs N) :
    stepI C N L s' (stepI C N L s ρ) = ρ := by
  funext r
  cases r with
  | help => rfl
  | out v ℓ' =>
    have hg := gateIdx_congr (N := N) (gateAt C v) (L - 1)
      (fun u => stepI_frame (C := C) L s ρ (.out u (L - 1)) (by simp [lvl]; omega))
    rw [stepI_out, hg, stepI_help, stepI_frame L s ρ (.out v (L - 1)) (by simp [lvl]; omega),
      stepI_out]
    have hs' : s' = -s := by linear_combination hs
    subst hs'
    split_ifs <;> ring
theorem stepV_cancel {L : ℕ} (hL : 1 ≤ L) {s s' : ZMod N} (hs : s + s' = 0) (ρ : Regs N) :
    stepV C N L s' (stepV C N L s ρ) = ρ := by
  funext r
  cases r with
  | help => rfl
  | out v ℓ' =>
    have hg := gateIdx_congr (N := N) (gateAt C v) (L - 1)
      (fun u => stepV_frame (C := C) L s ρ (.out u (L - 1)) (by simp [lvl]; omega))
    rw [stepV_out, hg, stepV_help, stepV_out]
    have hs' : s' = -s := by linear_combination hs
    subst hs'
    split_ifs <;> ring
theorem stepIII_cancel {L : ℕ} (hL : 1 ≤ L) {s s' : ZMod N} (hs : s + s' = 0) (ρ : Regs N) :
    stepIII C N L s' (stepIII C N L s ρ) = ρ := by
  have hs' : s' = -s := by linear_combination hs
  subst hs'
  funext r
  cases r with
  | help lam i a =>
    have hg := gateIdx_congr (N := N) (gateAt C ⟨lam, i⟩) (L - 1)
      (fun u => stepIII_frame (C := C) L s ρ (.out u (L - 1)) (by simp [lvl]; omega))
    rw [stepIII_help, hg, stepIII_help]
    split_ifs <;> ring
  | out v ℓ' =>
    rw [stepIII_out, stepIII_frame L s ρ (.out v (L - 1)) (by simp [lvl]; omega), stepIII_out]
    split_ifs <;> ring
theorem stepIn_cancel (x : List Bool) {s s' : ZMod N} (hs : s + s' = 0) (ρ : Regs N) :
    stepIn C N x s' (stepIn C N x s ρ) = ρ := by
  have hs' : s' = -s := by linear_combination hs
  subst hs'
  funext r
  cases r with
  | help => rfl
  | out v ℓ' =>
    rw [stepIn_out, stepIn_out]
    split_ifs <;> ring
theorem cookA_inv_both (x : List Bool) : ∀ ℓ : ℕ,
    (∀ ρ : Regs N, cookA C N x ℓ false (cookA C N x ℓ true ρ) = ρ) ∧
    (∀ ρ : Regs N, cookA C N x ℓ true (cookA C N x ℓ false ρ) = ρ) := by
  intro ℓ
  induction ℓ with
  | zero =>
    exact ⟨fun ρ => stepIn_cancel x (by ring) ρ, fun ρ => stepIn_cancel x (by ring) ρ⟩
  | succ ℓ ih =>
    refine ⟨fun ρ => ?_, fun ρ => ?_⟩
    · simp only [cookA]
      rw [stepV_cancel (by omega) (by ring), ih.2, stepIII_cancel (by omega) (by ring), ih.1,
        stepI_cancel (by omega) (by ring)]
    · simp only [cookA]
      rw [stepI_cancel (by omega) (by ring), ih.2, stepIII_cancel (by omega) (by ring), ih.1,
        stepV_cancel (by omega) (by ring)]
variable (C N)
variable {C N}
theorem val_cast_eq {m : ℕ} [NeZero N] (hm : m ∣ N) (z : ZMod N) :
    ((z.val : ℕ) : ZMod m) = ZMod.castHom hm (ZMod m) z := by
  rw [ZMod.castHom_apply, ZMod.cast_eq_val]
theorem idx_shift {m : ℕ} [NeZero N] (hm : m ∣ N) (l : List NodeRef) (a : NodeRef → ZMod N)
    (b : NodeRef → Bool) :
    (((l.map (fun u => (a u + if b u then 1 else 0).val)).sum : ℕ) : ZMod m) =
      (((l.map (fun u => (a u).val)).sum : ℕ) : ZMod m) + (((l.map b).count true : ℕ) : ZMod m) := by
  induction l with
  | nil => simp
  | cons u l ih =>
    have e : (((a u + if b u then 1 else 0).val : ℕ) : ZMod m) =
        ((a u).val : ZMod m) + (if b u then 1 else 0) := by
      rw [val_cast_eq hm, val_cast_eq hm, map_add]
      split_ifs <;> simp only [map_one, map_zero, add_zero]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, ih, e, List.count_cons]
    cases b u <;> simp <;> ring
theorem hitCount_eq (g : SymGate) (i₀ j s : ℕ) (hs : s ≤ g.inputs.length)
    (hj : ((j : ℕ) : ZMod (modOf g.inputs.length)) = (i₀ : ZMod (modOf g.inputs.length)) + s) :
    hitCount g j i₀ = if g.table.getD s false then 1 else 0 := by
  have hm : g.inputs.length < modOf g.inputs.length := by
    unfold modOf; exact Nat.lt_pow_succ_log_self (by norm_num) _
  unfold hitCount
  have key : (Finset.range (g.inputs.length + 1)).filter
      (fun t => g.table.getD t false = true ∧
        (i₀ + t) % modOf g.inputs.length = j % modOf g.inputs.length) =
      if g.table.getD s false then {s} else ∅ := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_range]
    have hiff : t ≤ g.inputs.length →
        ((i₀ + t) % modOf g.inputs.length = j % modOf g.inputs.length ↔ t = s) := by
      intro htl
      rw [← ZMod.natCast_eq_natCast_iff', hj, Nat.cast_add]
      constructor
      · intro h
        have h' : ((t : ℕ) : ZMod (modOf g.inputs.length)) = (s : ZMod _) := by
          linear_combination h
        rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt (by omega),
          Nat.mod_eq_of_lt (by omega)] at h'
        exact h'
      · rintro rfl; rfl
    constructor
    · rintro ⟨ht, htab, heq⟩
      rw [hiff (by omega)] at heq; subst heq
      rw [if_pos htab]; exact Finset.mem_singleton_self _
    · intro h
      split_ifs at h with hst
      · rw [Finset.mem_singleton] at h; subst h
        exact ⟨by omega, hst, (hiff hs).2 rfl⟩
      · simp at h
  rw [key]
  split_ifs <;> simp
theorem count_le_length {α : Type} (l : List α) (f : α → Bool) :
    (l.map f).count true ≤ l.length := by
  calc (l.map f).count true ≤ (l.map f).length := List.count_le_length
    _ = l.length := List.length_map _
theorem cookA_out_aux (x : List Bool) (hC : C.WellFormed) (hN : ModsDivide C N) [NeZero N] :
    ∀ (ℓ : ℕ) (ρ : Regs N) (v : NodeRef), NodeOK C (ℓ + 1) v →
      cookA C N x ℓ true ρ (.out v ℓ) = ρ (.out v ℓ) + (if nodeVal C x v then 1 else 0) := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro ρ v hv
    obtain ⟨hl, hi⟩ := hv
    have hl0 : v.layer = 0 := by omega
    simp only [cookA]
    rw [stepIn_out, if_pos ⟨rfl, hl0, by rw [hl0] at hi; exact hi⟩]
    unfold nodeVal
    rw [nodeVal_input C x v hl0, one_mul]
  | succ ℓ ih =>
    intro ρ v hv
    obtain ⟨lam, i⟩ := v
    set ρ1 := stepI C N (ℓ + 1) (-1) ρ with hρ1
    set ρ2 := cookA C N x ℓ true ρ1 with hρ2
    set ρ3 := stepIII C N (ℓ + 1) 1 ρ2 with hρ3
    set ρ4 := cookA C N x ℓ false ρ3 with hρ4
    have F1 : ∀ r, lvl r ≤ ℓ → ρ4 r = ρ1 r := by
      intro r hr
      have hag : Agree ℓ ρ3 ρ2 := fun r hr => stepIII_frame _ _ _ _ (by omega)
      rw [hρ4, cookA_local x ℓ false ℓ le_rfl ρ3 ρ2 hag r hr, hρ2, (cookA_inv_both x ℓ).1 ρ1]
    have F2 : ∀ r, ℓ < lvl r → ρ4 r = ρ3 r := fun r hr => cookA_frame x ℓ false ρ3 r hr
    have F3 : ∀ r, ℓ < lvl r → ρ2 r = ρ1 r := fun r hr => cookA_frame x ℓ true ρ1 r hr
    have F4 : ∀ u, ρ1 (.out u ℓ) = ρ (.out u ℓ) := fun u => stepI_frame _ _ _ _ (by simp [lvl])
    have hgoal : cookA C N x (ℓ + 1) true ρ = stepV C N (ℓ + 1) 1 ρ4 := rfl
    rw [hgoal]
    obtain ⟨hl, hi⟩ := hv
    simp only at hl hi
    by_cases hlam : lam = ℓ + 1
    · subst hlam
      have hok : NodeOK C (ℓ + 1 + 1) ⟨ℓ + 1, i⟩ := ⟨hl, hi⟩
      have hnok : ¬ NodeOK C (ℓ + 1) ⟨ℓ + 1, i⟩ := fun h => by have := h.1; simp at this
      set g := gateAt C ⟨ℓ + 1, i⟩ with hg
      have hgmem : g ∈ C.layers.getD ℓ [] := by
        simp only [SymCircuit.layerSize] at hi
        show (C.layers.getD (ℓ + 1 - 1) []).getD i defaultGate ∈ C.layers.getD ℓ []
        rw [Nat.add_sub_cancel, List.getD_eq_getElem _ _ hi]
        exact List.getElem_mem hi
      have hinp : ∀ u ∈ g.inputs, NodeOK C (ℓ + 1) u := fun u hu => hC.input_valid ℓ g hgmem u hu
      have hmd : modOf g.inputs.length ∣ N := hN ℓ g hgmem
      set i₀ := gateIdx N ρ g ℓ with hi₀
      have hidx4 : gateIdx N ρ4 g ℓ = i₀ := by
        rw [gateIdx_congr g ℓ (fun u => F1 (.out u ℓ) (by simp [lvl])),
          gateIdx_congr g ℓ (fun u => F4 u)]
      set s := (g.inputs.map (nodeVal C x)).count true with hs
      have hidx2 : ((gateIdx N ρ2 g ℓ : ℕ) : ZMod (modOf g.inputs.length)) =
          ((i₀ : ℕ) : ZMod (modOf g.inputs.length)) + (s : ZMod (modOf g.inputs.length)) := by
        have hmap : g.inputs.map (fun u => (ρ2 (.out u ℓ)).val) =
            g.inputs.map (fun u => (ρ (.out u ℓ) + if nodeVal C x u then 1 else 0).val) := by
          apply List.map_congr_left
          intro u hu
          rw [hρ2, ih ρ1 u (hinp u hu), F4]
        unfold gateIdx
        rw [hi₀, gateIdx, ZMod.natCast_mod, ZMod.natCast_mod, hmap, idx_shift hmd]
      have hhit : hitCount g (gateIdx N ρ2 g ℓ) i₀ = if nodeVal C x ⟨ℓ + 1, i⟩ then 1 else 0 := by
        rw [hitCount_eq g i₀ _ s (count_le_length _ _) hidx2]
        unfold nodeVal
        rw [nodeVal_gate C x hC ⟨ℓ + 1, i⟩ (by simp) hi]
        rfl
      have hi₀lt : i₀ < modOf g.inputs.length := by
        rw [hi₀, gateIdx]; exact Nat.mod_lt _ (by unfold modOf; positivity)
      rw [stepV_out, if_pos ⟨rfl, hok, rfl⟩]
      simp only [Nat.add_sub_cancel]
      rw [← hg, hidx4]
      rw [F2 _ (by simp [lvl]), F2 _ (by simp [lvl]), hρ3, stepIII_out, if_neg (fun h => hnok h.2),
        stepIII_help, if_pos ⟨rfl, hok, hi₀lt⟩, F3 _ (by simp [lvl]), F3 _ (by simp [lvl]), hρ1,
        stepI_help, stepI_out, if_pos ⟨rfl, hok, rfl⟩]
      simp only [Nat.add_sub_cancel]
      rw [← hg, ← hi₀, hhit]
      split_ifs <;> simp
    · have hok : NodeOK C (ℓ + 1) ⟨lam, i⟩ := ⟨by simp; omega, hi⟩
      rw [stepV_out, if_neg (fun h => hlam h.2.2), F2 _ (by simp [lvl]), hρ3, stepIII_out,
        if_pos ⟨rfl, hok⟩, F3 _ (by simp [lvl])]
      simp only [Nat.add_sub_cancel]
      rw [hρ2, ih ρ1 _ hok, F4, hρ1, stepI_out, if_neg (fun h => hlam h.2.2), if_pos ⟨rfl, hok⟩]
      simp only [Nat.add_sub_cancel]
      ring
variable (C N)
theorem cookA_inv (x : List Bool) (hC : C.WellFormed) (hx : x.length = C.numInputs)
    (hN : ModsDivide C N) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (ρ : Regs N) :
    cookA C N x ℓ false (cookA C N x ℓ true ρ) = ρ :=
  (cookA_inv_both x ℓ).1 ρ
theorem cookA_out [NeZero N] (x : List Bool) (hC : C.WellFormed) (hx : x.length = C.numInputs)
    (hN : ModsDivide C N) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (ρ : Regs N) (v : NodeRef)
    (hv : NodeOK C (ℓ + 1) v) :
    cookA C N x ℓ true ρ (.out v ℓ) = ρ (.out v ℓ) + (if nodeVal C x v then 1 else 0) :=
  cookA_out_aux x hC hN ℓ ρ v hv
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
def gateLen (L : ℕ) (g : SymGate) : ℕ := L + 2 * L * g.inputs.length + (g.inputs.length + 1)
def layerLen (L : ℕ) (layer : List SymGate) : ℕ := L + (layer.map (gateLen L)).sum
def layerPos (C : SymCircuit) (lam : ℕ) : ℕ :=
  4 * C.fieldWidth + 1 + C.numInputs +
    ((C.layers.take (lam - 1)).map (layerLen C.fieldWidth)).sum
def gatePos (C : SymCircuit) (lam i : ℕ) : ℕ :=
  layerPos C lam + C.fieldWidth +
    (((C.layers.getD (lam - 1) []).take i).map (gateLen C.fieldWidth)).sum
def outPos (C : SymCircuit) : ℕ := layerPos C (C.depth + 1)
def capL (w d : ℕ) : ℕ := Nat.log 2 (w + d + 2) + 1
def rSlot (L d : ℕ) (v : NodeRef) (ℓ : ℕ) : ℕ := v.index + 2 ^ L * v.layer + 2 ^ L * (d + 1) * ℓ
def rAddr (L d : ℕ) (v : NodeRef) (ℓ : ℕ) : ℕ := 2 ^ L + L * rSlot L d v ℓ
def hBase (L d : ℕ) : ℕ := 2 ^ L + L * (2 ^ L * (d + 1) * (d + 1))
def hAddr (C : SymCircuit) (lam i a : ℕ) : ℕ :=
  hBase C.fieldWidth C.depth + C.fieldWidth * (gatePos C lam i + a)
def capacity (w d : ℕ) : ℕ :=
  hBase (capL w d) d + capL w d * (8 * capL w d * (w + d + 2))
def InLayout (C : SymCircuit) : RName → Prop
  | .out v ℓ => ℓ ≤ C.depth ∧ NodeOK C (ℓ + 1) v
  | .help lam i a => 1 ≤ lam ∧ NodeOK C (C.depth + 1) ⟨lam, i⟩ ∧
      a < modOf (gateAt C ⟨lam, i⟩).inputs.length
instance (C : SymCircuit) (r : RName) : Decidable (InLayout C r) := by
  cases r <;> unfold InLayout <;> infer_instance
def regAddr (C : SymCircuit) : RName → ℕ
  | .out v ℓ => rAddr C.fieldWidth C.depth v ℓ
  | .help lam i a => hAddr C lam i a
def decode (C : SymCircuit) (D : List Bool) : Regs (2 ^ C.fieldWidth) := fun r =>
  if InLayout C r then (regVal D (regAddr C r) C.fieldWidth : ZMod (2 ^ C.fieldWidth)) else 0
def raddrP (d lam i lev : Wd) : Prog :=
  seqs [mulW 35 P2W lam, .op (.add 35 35 i), mulW 19 9 lev, .op (.add 35 35 19),
    mulW 19 KW 35, .op (.add d 10 19)]
def haddrP (d pos a : Wd) : Prog :=
  seqs [.op (.add 35 pos a), mulW 19 KW 35, .op (.add d 11 19)]
def skipGate : Prog :=
  seqs [readField 24, mulW 35 LW 24, .op (.shl 35 35), .op (.add 35 35 24), .op (.inc 35),
    .op (.getIA 19), .op (.add 19 19 35), .op (.setIA 19)]
def copyNode (pos : Bool) : Prog :=
  seqs [raddrP 30 20 21 13, raddrP 31 20 21 14, regRead 32 31, regAddS pos 30 32]
def copyLayer0 (pos : Bool) : Prog :=
  seqs [.op (.zero 20), .op (.zero 21), .op (.lt 34 21 1),
    .loop 34 (seqs [copyNode pos, .op (.inc 21), .op (.lt 34 21 1)])]
def walkLayers (cp : Option Bool) : Prog :=
  seqs [.op (.setIA 4), setc 20 1, .op (.lt 34 20 13),
    .loop 34 (seqs [readField 22, .op (.zero 21), .op (.lt 33 21 22),
      .loop 33 (seqs [(match cp with | some pos => copyNode pos | none => skip), skipGate,
        .op (.inc 21), .op (.lt 33 21 22)]),
      .op (.inc 20), .op (.lt 34 20 13)])]
def computeIdx : Prog :=
  seqs [readField 24, setc 25 2, .op (.copy 35 24), .op (.inc 35), .op (.lt 34 25 35),
    .loop 34 (seqs [.op (.shl 25 25), .op (.lt 34 25 35)]),
    .op (.zero 26), .op (.zero 31), .op (.lt 34 31 24),
    .loop 34 (seqs [readField 28, readField 29, raddrP 30 28 29 14, regRead 32 30,
      .op (.add 26 26 32), .op (.inc 31), .op (.lt 34 31 24)]),
    .op (.copy 35 25), .op (.dec 35), .op (.band 27 26 35)]
inductive Kind where
  | I | III | V
  deriving DecidableEq
def processGate (k : Kind) (pos : Bool) : Prog :=
  match k with
  | .III =>
    seqs [computeIdx, .op (.copy 28 24), .op (.inc 28), .op (.zero 31), .op (.lt 34 31 28),
      .loop 34 (seqs [.op (.readIn 29),
        .ite 29 (seqs [.op (.sub 32 27 31), .op (.copy 35 25), .op (.dec 35),
          .op (.band 32 32 35), haddrP 30 23 32, regAddS pos 30 oneW]) skip,
        .op .incIA, .op (.inc 31), .op (.lt 34 31 28)])]
  | _ =>
    seqs [computeIdx, haddrP 30 23 27, regRead 32 30, raddrP 30 20 21 13, regAddS pos 30 32]
def gateLoop (k : Kind) (pos : Bool) : Prog :=
  seqs [.op (.copy 20 13), readField 22, .op (.zero 21), .op (.lt 33 21 22),
    .loop 33 (seqs [.op (.getIA 23), processGate k pos, .op (.setIA 23), skipGate,
      .op (.inc 21), .op (.lt 33 21 22)])]
def stepProg (k : Kind) (pos : Bool) : Prog :=
  match k with
  | .V => seqs [walkLayers none, gateLoop .V pos]
  | k => seqs [copyLayer0 pos, walkLayers (some pos), gateLoop k pos]
def stepInProg (pos : Bool) : Prog :=
  seqs [.op (.zero 21), .op (.lt 34 21 1),
    .loop 34 (seqs [.op (.zero 20), raddrP 30 20 21 20, .op (.sub 35 4 1), .op (.add 35 35 21),
      .op (.setIA 35), .op (.readIn 32), regAddS pos 30 32, .op (.inc 21), .op (.lt 34 21 1)])]
def frameC (bwd : Bool) (ph : ℕ) : ℕ := (if bwd then 4 else 0) + ph
def callChild (cb : Bool) : Prog :=
  seqs [.op (.eqz 18 14),
    .ite 18 (stepInProg (!cb))
      (seqs [.op (.push (frameC cb 0)), .op (.copy 13 14), .op (.inc 15)])]
def phase0 (bwd : Bool) : Prog :=
  seqs [stepProg (if bwd then .V else .I) false, .op (.push (frameC bwd 1)), callChild false]
def phase1 (bwd : Bool) : Prog :=
  seqs [stepProg .III (!bwd), .op (.push (frameC bwd 2)), callChild true]
def phase2 (bwd : Bool) : Prog :=
  seqs [stepProg (if bwd then .I else .V) true, .op (.inc 13), .op (.dec 15)]
def dispatch (bwd : Bool) : Prog :=
  seqs [.op (.copy 18 17), .ite 18 (phase1 bwd)
    (seqs [.op (.shr 18 18), .ite 18 (phase2 bwd) (phase0 bwd)])]
def runA (bwd : Bool) : Prog :=
  seqs [.op (.eqz 18 16),
    .ite 18 (stepInProg (!bwd))
      (seqs [.op (.copy 13 16), .op (.push (frameC bwd 0)), setc 15 1, .op (.nez 18 15),
        .loop 18 (seqs [.op (.pop 17), .op (.copy 14 13), .op (.dec 14),
          .op (.copy 18 17), .op (.shr 18 18), .op (.shr 18 18),
          .ite 18 (dispatch true) (dispatch false), .op (.nez 18 15)])])]
def setupCtx : Prog :=
  seqs [.op (.getIA LW), .op .incIA, readField 1, readField 2, readField 3, .op (.getIA 4),
    .op (.add 4 4 1), .op (.copy KW LW), setc oneW 1, setc P2W 1, .op (.copy 35 LW),
    .op (.nez 34 35), .loop 34 (seqs [.op (.shl P2W P2W), .op (.dec 35), .op (.nez 34 35)]),
    .op (.copy 35 2), .op (.inc 35), mulW 9 P2W 35, .op (.copy 10 P2W),
    mulW 33 9 35, mulW 32 KW 33, .op (.add 11 10 32),
    .op (.add 13 2 oneW), walkLayers none, .op (.getIA 5)]
def outPass : Prog :=
  seqs [.op (.setIA 5), .op (.zero 31), .op (.lt 34 31 3),
    .loop 34 (seqs [readField 28, readField 29, raddrP 30 28 29 2, .op (.setDA 30),
      .op (.readD 32), .op (.setDA 31), .op (.readD 33), .op (.bxor 33 33 32), .op (.writeD 33),
      .op (.inc 31), .op (.lt 34 31 3)])]
def mainProg : Prog :=
  seqs [setupCtx, outPass, .op (.copy 16 2), runA false, outPass, runA true]
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
def wOf (C : SymCircuit) : ℕ := 8 * C.fieldWidth
structure Ctx (C : SymCircuit) (xin : List Bool) (W : ℕ) (st : St) : Prop where
  wf : C.WellFormed
  xlen : xin.length = C.numInputs
  W_eq : W = wOf C
  bound : ∀ i, st.w i < 2 ^ W
  ia_lt : st.ia < 2 ^ W
  da_lt : st.da < 2 ^ W
  dlen : st.dirty.length = capacity C.wireCount C.depth
  w0 : st.w 0 = C.fieldWidth
  w1 : st.w 1 = C.numInputs
  w2 : st.w 2 = C.depth
  w3 : st.w 3 = C.outputs.length
  w4 : st.w 4 = 4 * C.fieldWidth + 1 + C.numInputs
  w5 : st.w 5 = outPos C
  w7 : st.w 7 = C.fieldWidth
  w8 : st.w 8 = 2 ^ C.fieldWidth
  w9 : st.w 9 = 2 ^ C.fieldWidth * (C.depth + 1)
  w10 : st.w 10 = 2 ^ C.fieldWidth
  w11 : st.w 11 = hBase C.fieldWidth C.depth
  w12 : st.w 12 = 1
def RegFrame (C : SymCircuit) (D D' : List Bool) : Prop :=
  D'.length = D.length ∧
    ∀ p, (∀ r, InLayout C r → ¬ (regAddr C r ≤ p ∧ p < regAddr C r + C.fieldWidth)) →
      D'.getD p false = D.getD p false
theorem RegFrame.refl (C : SymCircuit) (D : List Bool) : RegFrame C D D :=
  ⟨rfl, fun _ _ => rfl⟩
theorem RegFrame.trans {C : SymCircuit} {D1 D2 D3 : List Bool} (h1 : RegFrame C D1 D2)
    (h2 : RegFrame C D2 D3) : RegFrame C D1 D3 :=
  ⟨h2.1.trans h1.1, fun p hp => (h2.2 p hp).trans (h1.2 p hp)⟩
abbrev NC (C : SymCircuit) : ℕ := 2 ^ C.fieldWidth
def sgnOf (C : SymCircuit) (pos : Bool) : ZMod (NC C) := if pos then 1 else -1
def stepFn (C : SymCircuit) (k : Kind) (pos : Bool) (ℓ : ℕ) : Regs (NC C) → Regs (NC C) :=
  match k with
  | .I => stepI C (NC C) ℓ (sgnOf C pos)
  | .III => stepIII C (NC C) ℓ (sgnOf C pos)
  | .V => stepV C (NC C) ℓ (sgnOf C pos)
def stepBound (C : SymCircuit) (W S : ℕ) : ℕ :=
  2000 * (W + 2) * (C.wireCount + C.depth + 1) * stepC W S
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
def IsAt (x : List Bool) (p : ℕ) (l : List Bool) : Prop :=
  ∃ A B : List Bool, x = A ++ l ++ B ∧ A.length = p
theorem IsAt.self (x : List Bool) : IsAt x 0 x := ⟨[], [], by simp, rfl⟩
theorem IsAt.getD {x : List Bool} {p : ℕ} {l : List Bool} (h : IsAt x p l) (t : ℕ)
    (ht : t < l.length) : x.getD (p + t) false = l.getD t false := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  rw [List.append_assoc, List.getD_append_right _ _ _ _ (by omega), Nat.add_sub_cancel_left,
    List.getD_append _ _ _ _ ht]
theorem IsAt.pos {x : List Bool} {p q : ℕ} {l : List Bool} (h : IsAt x p l) (hpq : p = q) :
    IsAt x q l := hpq ▸ h
theorem IsAt.left {x : List Bool} {p : ℕ} {l1 l2 : List Bool} (h : IsAt x p (l1 ++ l2)) :
    IsAt x p l1 := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  exact ⟨A, l2 ++ B, by simp, rfl⟩
theorem IsAt.right {x : List Bool} {p : ℕ} {l1 l2 : List Bool} (h : IsAt x p (l1 ++ l2)) :
    IsAt x (p + l1.length) l2 := by
  obtain ⟨A, B, rfl, rfl⟩ := h
  exact ⟨A ++ l1, B, by simp, by simp⟩
theorem IsAt.flatMap {α : Type} {x : List Bool} {p : ℕ} (f : α → List Bool) (l : List α)
    (h : IsAt x p (l.flatMap f)) (i : ℕ) (hi : i < l.length) :
    IsAt x (p + ((l.take i).map (fun a => (f a).length)).sum) (f l[i]) := by
  have hl : l = l.take i ++ (l[i] :: l.drop (i + 1)) := by
    simp
  rw [hl, List.flatMap_append, List.flatMap_cons] at h
  have h2 := h.right.left
  simpa [List.length_flatMap] using h2
theorem sum_testBit_eq_mod (v : ℕ) : ∀ L : ℕ,
    ((List.range L).map (fun t => (v.testBit t).toNat * 2 ^ t)).sum = v % 2 ^ L
  | 0 => by simp [Nat.mod_one]
  | L + 1 => by
    rw [List.sum_range_succ, sum_testBit_eq_mod v L, Nat.mod_pow_succ,
      Nat.testBit_eq_decide_div_mod_eq]
    rcases Nat.mod_two_eq_zero_or_one (v / 2 ^ L) with h | h <;> simp [h]
theorem fieldVal_natBits' (x : List Bool) (p L v : ℕ) (hv : v < 2 ^ L)
    (h : ∀ t < L, x.getD (p + t) false = v.testBit t) : fieldVal x p L = v := by
  unfold fieldVal
  rw [← Nat.mod_eq_of_lt hv, ← sum_testBit_eq_mod v L]
  congr 1
  apply List.map_congr_left
  intro t ht
  rw [h t (List.mem_range.mp ht)]
theorem fieldVal_isAt {x : List Bool} {p L v : ℕ} (h : IsAt x p (natBits L v)) (hv : v < 2 ^ L) :
    fieldVal x p L = v := by
  apply fieldVal_natBits' x p L v hv
  intro t ht
  rw [h.getD t (by simp [natBits]; omega)]
  simp [natBits, List.getD_eq_getElem?_getD, ht]
theorem bits_length (L : ℕ) (g : SymGate) (htab : g.table.length = g.inputs.length + 1) :
    (SymGate.bits L g).length = gateLen L g := by
  simp [SymGate.bits, natBits, NodeRef.bits, List.length_flatMap, htab, gateLen]
  ring
def block (L : ℕ) (layer : List SymGate) : List Bool :=
  natBits L layer.length ++ layer.flatMap (SymGate.bits L)
theorem WF_tab {C : SymCircuit} (hC : C.WellFormed) (layer : List SymGate) (hl : layer ∈ C.layers)
    (g : SymGate) (hg : g ∈ layer) : g.table.length = g.inputs.length + 1 := by
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_iff_getElem.mp hl
  apply hC.table_length ℓ
  rwa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hℓ, Option.getD_some]
theorem block_length {C : SymCircuit} (hC : C.WellFormed) (L : ℕ) (layer : List SymGate)
    (hl : layer ∈ C.layers) : (block L layer).length = layerLen L layer := by
  simp only [block, List.length_append, natBits, List.length_map, List.length_range,
    List.length_flatMap, layerLen]
  congr 1
  congr 1
  apply List.map_congr_left
  intro g hg
  exact bits_length L g (WF_tab hC layer hl g hg)
theorem enc_head (C : SymCircuit) (xin : List Bool) :
    IsAt (C.encode xin) 0 (List.replicate C.fieldWidth true) ∧
    IsAt (C.encode xin) C.fieldWidth [false] ∧
    IsAt (C.encode xin) (C.fieldWidth + 1) (natBits C.fieldWidth C.numInputs) ∧
    IsAt (C.encode xin) (2 * C.fieldWidth + 1) (natBits C.fieldWidth C.depth) ∧
    IsAt (C.encode xin) (3 * C.fieldWidth + 1) (natBits C.fieldWidth C.outputs.length) ∧
    IsAt (C.encode xin) (4 * C.fieldWidth + 1) xin := by
  have h0 : IsAt (C.encode xin) 0 (C.encode xin) := IsAt.self _
  conv at h0 => arg 3; unfold SymCircuit.encode
  have e1 := h0.left
  have e2 := e1.left
  have e3 := e2.left
  have e4 := e3.left
  have e5 := e4.left
  have e6 := e5.left
  have e7 := e6.left
  refine ⟨e7, ?_, ?_, ?_, ?_, ?_⟩
  · exact e6.right.pos (by simp)
  · exact e5.right.pos (by simp)
  · exact e4.right.pos (by simp [natBits]; omega)
  · exact e3.right.pos (by simp [natBits]; omega)
  · exact e2.right.pos (by simp [natBits]; omega)
theorem enc_split (C : SymCircuit) (xin : List Bool) (hx : xin.length = C.numInputs) :
    IsAt (C.encode xin) 0 (List.replicate C.fieldWidth true) ∧
    IsAt (C.encode xin) C.fieldWidth [false] ∧
    IsAt (C.encode xin) (C.fieldWidth + 1) (natBits C.fieldWidth C.numInputs) ∧
    IsAt (C.encode xin) (2 * C.fieldWidth + 1) (natBits C.fieldWidth C.depth) ∧
    IsAt (C.encode xin) (3 * C.fieldWidth + 1) (natBits C.fieldWidth C.outputs.length) ∧
    IsAt (C.encode xin) (4 * C.fieldWidth + 1) xin ∧
    IsAt (C.encode xin) (4 * C.fieldWidth + 1 + C.numInputs)
      (C.layers.flatMap (block C.fieldWidth)) ∧
    IsAt (C.encode xin)
      (4 * C.fieldWidth + 1 + C.numInputs + (C.layers.flatMap (block C.fieldWidth)).length)
      (C.outputs.flatMap (NodeRef.bits C.fieldWidth)) := by
  have h0 : IsAt (C.encode xin) 0 (C.encode xin) := IsAt.self _
  conv at h0 => arg 3; unfold SymCircuit.encode
  have e1 := h0.left
  have e2 := e1.left
  have e3 := e2.left
  have e4 := e3.left
  have e5 := e4.left
  have e6 := e5.left
  have e7 := e6.left
  refine ⟨e7, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact e6.right.pos (by simp)
  · exact e5.right.pos (by simp)
  · exact e4.right.pos (by simp [natBits]; omega)
  · exact e3.right.pos (by simp [natBits]; omega)
  · exact e2.right.pos (by simp [natBits]; omega)
  · exact e1.right.pos (by simp [natBits, hx]; omega)
  · exact h0.right.pos (by simp [natBits, hx, block]; omega)
theorem sum_take_congr {α : Type} (l : List α) (f g : α → ℕ) (h : ∀ a ∈ l, f a = g a) (k : ℕ) :
    ((l.take k).map f).sum = ((l.take k).map g).sum := by
  congr 1
  exact List.map_congr_left (fun a ha => h a (List.mem_of_mem_take ha))
theorem layer_mem (C : SymCircuit) (lam : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth) :
    C.layers.getD (lam - 1) [] = C.layers[lam - 1]'(by unfold SymCircuit.depth at hd; omega) :=
  List.getD_eq_getElem _ _ _
theorem layer_isAt (C : SymCircuit) (xin : List Bool) (hC : C.WellFormed)
    (hx : xin.length = C.numInputs) (lam : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth) :
    IsAt (C.encode xin) (layerPos C lam)
      (block C.fieldWidth (C.layers[lam - 1]'(by unfold SymCircuit.depth at hd; omega))) := by
  have h := (enc_split C xin hx).2.2.2.2.2.2.1
  have h2 := h.flatMap (block C.fieldWidth) C.layers (lam - 1)
    (by unfold SymCircuit.depth at hd; omega)
  refine h2.pos ?_
  unfold layerPos
  congr 1
  exact sum_take_congr _ _ _ (fun a ha => block_length hC _ a ha) _
theorem gate_isAt (C : SymCircuit) (xin : List Bool) (hC : C.WellFormed)
    (hx : xin.length = C.numInputs) (lam : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth) (i : ℕ)
    (hi : i < C.layerSize lam) :
    IsAt (C.encode xin) (gatePos C lam i) (SymGate.bits C.fieldWidth (gateAt C ⟨lam, i⟩)) := by
  have hlen : lam - 1 < C.layers.length := by unfold SymCircuit.depth at hd; omega
  have hmem : C.layers[lam - 1] ∈ C.layers := List.getElem_mem hlen
  have hsz : C.layerSize lam = C.layers[lam - 1].length := by
    obtain ⟨μ, rfl⟩ : ∃ μ, lam = μ + 1 := ⟨lam - 1, by omega⟩
    have hlen' : μ < C.layers.length := by omega
    simp [SymCircuit.layerSize, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen']
  rw [hsz] at hi
  have h := (layer_isAt C xin hC hx lam hl hd).right
  have h2 := h.flatMap (SymGate.bits C.fieldWidth) _ i hi
  have hg : gateAt C ⟨lam, i⟩ = C.layers[lam - 1][i] := by
    simp [gateAt, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen,
      List.getElem?_eq_getElem hi]
  rw [hg]
  refine h2.pos ?_
  unfold gatePos
  rw [layer_mem C lam hl hd]
  simp only [natBits, List.length_map, List.length_range]
  congr 1
  exact sum_take_congr _ _ _ (fun g hg => bits_length _ g (WF_tab hC _ hmem g hg)) _
theorem block_flat_length (C : SymCircuit) (hC : C.WellFormed) :
    (C.layers.flatMap (block C.fieldWidth)).length =
      (C.layers.map (layerLen C.fieldWidth)).sum := by
  rw [List.length_flatMap]
  congr 1
  exact List.map_congr_left (fun a ha => block_length hC _ a ha)
theorem outPos_eq (C : SymCircuit) :
    outPos C = 4 * C.fieldWidth + 1 + C.numInputs + (C.layers.map (layerLen C.fieldWidth)).sum := by
  unfold outPos layerPos SymCircuit.depth
  simp
theorem out_isAt (C : SymCircuit) (xin : List Bool) (hC : C.WellFormed)
    (hx : xin.length = C.numInputs) (k : ℕ) (hk : k < C.outputs.length) :
    IsAt (C.encode xin) (outPos C + 2 * C.fieldWidth * k)
      (NodeRef.bits C.fieldWidth C.outputs[k]) := by
  have h := (enc_split C xin hx).2.2.2.2.2.2.2
  have h2 := h.flatMap (NodeRef.bits C.fieldWidth) C.outputs k hk
  refine h2.pos ?_
  rw [block_flat_length C hC, outPos_eq]
  simp [NodeRef.bits, natBits, Nat.min_eq_left hk.le]
  ring
theorem getD_mem_or {α : Type} (l : List α) (i : ℕ) (d : α) : l.getD i d ∈ l ∨ l.getD i d = d := by
  by_cases h : i < l.length
  · left; rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem h
  · right; rw [List.getD_eq_default _ _ (by omega)]
theorem sum_take_mono {α : Type} (l : List α) (f : α → ℕ) {a b : ℕ} (hab : a ≤ b) :
    ((l.take a).map f).sum ≤ ((l.take b).map f).sum := by
  obtain ⟨c, rfl⟩ : ∃ c, b = a + c := ⟨b - a, by omega⟩
  rw [List.take_add, List.map_append, List.sum_append]
  omega
theorem len_le_sum (layer : List SymGate) :
    layer.length ≤ (layer.map (fun g => g.inputs.length + 1)).sum := by
  induction layer with
  | nil => simp
  | cons g l ih => simp only [List.length_cons, List.map_cons, List.sum_cons]; omega
variable (C : SymCircuit)
theorem n_le_w : C.numInputs ≤ C.wireCount := by unfold SymCircuit.wireCount; omega
theorem nOut_le_w : C.outputs.length ≤ C.wireCount := by unfold SymCircuit.wireCount; omega
theorem layer_sum_le_w (layer : List SymGate) (hl : layer ∈ C.layers) :
    (layer.map (fun g => g.inputs.length + 1)).sum ≤ C.wireCount := by
  unfold SymCircuit.wireCount
  have := List.le_sum_of_mem (List.mem_map_of_mem (f := fun layer : List SymGate =>
    (layer.map fun g => g.inputs.length + 1).sum) hl)
  omega
theorem layerSize_le_w (lam : ℕ) : C.layerSize lam ≤ C.wireCount := by
  cases lam with
  | zero => exact n_le_w C
  | succ μ =>
    simp only [SymCircuit.layerSize]
    rcases getD_mem_or C.layers μ [] with h | h
    · exact (len_le_sum _).trans (layer_sum_le_w C _ h)
    · rw [h]; simp
theorem fanin_le_w (lam i : ℕ) : (gateAt C ⟨lam, i⟩).inputs.length ≤ C.wireCount := by
  show ((C.layers.getD (lam - 1) []).getD i defaultGate).inputs.length ≤ C.wireCount
  rcases getD_mem_or (C.layers.getD (lam - 1) []) i defaultGate with h | h
  · rcases getD_mem_or C.layers (lam - 1) [] with h' | h'
    · have h1 := layer_sum_le_w C _ h'
      have h2 := List.le_sum_of_mem (List.mem_map_of_mem (f := fun g : SymGate =>
        g.inputs.length + 1) h)
      omega
    · rw [h'] at h; simp at h
  · rw [h]; simp [defaultGate]
theorem fw_lt : C.wireCount + C.depth + 2 < 2 ^ C.fieldWidth := by
  unfold SymCircuit.fieldWidth
  exact Nat.lt_pow_succ_log_self (by norm_num) _
theorem gate_input_valid (hC : C.WellFormed) (lam i : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth)
    (hi : i < C.layerSize lam) (r : NodeRef) (hr : r ∈ (gateAt C ⟨lam, i⟩).inputs) :
    C.ValidRef lam r := by
  have hlen : lam - 1 < C.layers.length := by unfold SymCircuit.depth at hd; omega
  have hsz : C.layerSize lam = (C.layers.getD (lam - 1) []).length := by
    obtain ⟨μ, rfl⟩ : ∃ μ, lam = μ + 1 := ⟨lam - 1, by omega⟩
    simp [SymCircuit.layerSize]
  have hmem : gateAt C ⟨lam, i⟩ ∈ C.layers.getD (lam - 1) [] := by
    show (C.layers.getD (lam - 1) []).getD i defaultGate ∈ _
    rw [List.getD_eq_getElem (C.layers.getD (lam - 1) []) defaultGate (show i < _ by omega)]
    exact List.getElem_mem _
  have := hC.input_valid (lam - 1) _ hmem r hr
  rwa [show lam - 1 + 1 = lam by omega] at this
end CS494
end

section
set_option autoImplicit false
namespace CS494
open CatalyticSorting494.Sorting
variable (C : SymCircuit) (xin : List Bool)
theorem fw_pos : 1 ≤ C.fieldWidth := by unfold SymCircuit.fieldWidth; omega
theorem fw_bound : C.wireCount + C.depth + 2 < 2 ^ C.fieldWidth := fw_lt C
theorem capL_eq : capL C.wireCount C.depth = C.fieldWidth := rfl
theorem enc_unary (p : ℕ) (hp : p ≤ C.fieldWidth) :
    (C.encode xin).getD p false = decide (p < C.fieldWidth) := by
  have h := enc_head C xin
  rcases Nat.lt_or_ge p C.fieldWidth with hlt | hge
  · have := h.1.getD p (by simpa using hlt)
    rw [zero_add] at this
    rw [this]; simp [List.getD_eq_getElem?_getD, hlt]
  · have hp' : p = C.fieldWidth := by omega
    subst hp'
    have := h.2.1.getD 0 (by simp)
    rw [add_zero] at this
    rw [this]; simp
theorem enc_header :
    fieldVal (C.encode xin) (C.fieldWidth + 1) C.fieldWidth = C.numInputs ∧
    fieldVal (C.encode xin) (2 * C.fieldWidth + 1) C.fieldWidth = C.depth ∧
    fieldVal (C.encode xin) (3 * C.fieldWidth + 1) C.fieldWidth = C.outputs.length := by
  have h := enc_head C xin
  have hw := fw_lt C
  refine ⟨fieldVal_isAt h.2.2.1 (by have := n_le_w C; omega),
    fieldVal_isAt h.2.2.2.1 (by omega), fieldVal_isAt h.2.2.2.2.1 (by have := nOut_le_w C; omega)⟩
theorem enc_input (hx : xin.length = C.numInputs) (i : ℕ) (hi : i < C.numInputs) :
    (C.encode xin).getD (4 * C.fieldWidth + 1 + i) false = xin.getD i false :=
  (enc_head C xin).2.2.2.2.2.getD i (by omega)
theorem layerPos_one : layerPos C 1 = 4 * C.fieldWidth + 1 + C.numInputs := by
  simp [layerPos]
theorem gatePos_zero (lam : ℕ) : gatePos C lam 0 = layerPos C lam + C.fieldWidth := by
  simp [gatePos]
theorem layerSize_eq (lam : ℕ) (hl : 1 ≤ lam) :
    C.layerSize lam = (C.layers.getD (lam - 1) []).length := by
  obtain ⟨μ, rfl⟩ : ∃ μ, lam = μ + 1 := ⟨lam - 1, by omega⟩
  simp [SymCircuit.layerSize]
theorem gatePos_succ (lam i : ℕ) (hl : 1 ≤ lam) (hi : i < C.layerSize lam) :
    gatePos C lam (i + 1) = gatePos C lam i + gateLen C.fieldWidth (gateAt C ⟨lam, i⟩) := by
  rw [layerSize_eq C lam hl] at hi
  show _ = _ + gateLen C.fieldWidth ((C.layers.getD (lam - 1) []).getD i defaultGate)
  unfold gatePos
  rw [List.take_add_one, List.getElem?_eq_getElem hi, List.getD_eq_getElem _ _ hi]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil]
  ring
theorem layerPos_succ (lam : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth) :
    layerPos C (lam + 1) = gatePos C lam (C.layerSize lam) := by
  have hlen : lam - 1 < C.layers.length := by unfold SymCircuit.depth at hd; omega
  rw [layerSize_eq C lam hl]
  unfold gatePos layerPos
  rw [List.take_of_length_le (le_refl _)]
  rw [show lam + 1 - 1 = (lam - 1) + 1 by omega, List.take_add_one,
    List.getElem?_eq_getElem hlen, List.getD_eq_getElem _ _ hlen]
  simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, layerLen]
  ring
theorem enc_layerSize (hC : C.WellFormed) (hx : xin.length = C.numInputs) (lam : ℕ)
    (hl : 1 ≤ lam) (hd : lam ≤ C.depth) :
    fieldVal (C.encode xin) (layerPos C lam) C.fieldWidth = C.layerSize lam := by
  have h := (layer_isAt C xin hC hx lam hl hd).left
  have hlen : lam - 1 < C.layers.length := by unfold SymCircuit.depth at hd; omega
  have hs : C.layerSize lam = C.layers[lam - 1].length := by
    rw [layerSize_eq C lam hl, List.getD_eq_getElem _ _ hlen]
  rw [hs]
  exact fieldVal_isAt h (by have := layerSize_le_w C lam; have := fw_lt C; omega)
theorem enc_gate (hC : C.WellFormed) (hx : xin.length = C.numInputs) (lam i : ℕ)
    (hl : 1 ≤ lam) (hd : lam ≤ C.depth) (hi : i < C.layerSize lam) :
    let g := gateAt C ⟨lam, i⟩
    let L := C.fieldWidth
    let p := gatePos C lam i
    fieldVal (C.encode xin) p L = g.inputs.length ∧
    (∀ k, k < g.inputs.length →
      fieldVal (C.encode xin) (p + L + 2 * L * k) L = (g.inputs.getD k ⟨0, 0⟩).layer ∧
      fieldVal (C.encode xin) (p + L + 2 * L * k + L) L = (g.inputs.getD k ⟨0, 0⟩).index) ∧
    (∀ t, t ≤ g.inputs.length →
      (C.encode xin).getD (p + L + 2 * L * g.inputs.length + t) false = g.table.getD t false) := by
  dsimp only
  have hG := gate_isAt C xin hC hx lam hl hd i hi
  have hfan := fanin_le_w C lam i
  have hvalid := gate_input_valid C hC lam i hl hd hi
  set g := gateAt C ⟨lam, i⟩ with hg
  have hw := fw_lt C
  unfold SymGate.bits at hG
  refine ⟨fieldVal_isAt hG.left.left (by omega), ?_, ?_⟩
  · intro k hk
    have hr := hG.left.right.flatMap (NodeRef.bits C.fieldWidth) _ k hk
    have hpos : gatePos C lam i + (natBits C.fieldWidth g.inputs.length).length +
        ((List.take k g.inputs).map (fun a => (NodeRef.bits C.fieldWidth a).length)).sum =
        gatePos C lam i + C.fieldWidth + 2 * C.fieldWidth * k := by
      simp [NodeRef.bits, natBits, Nat.min_eq_left hk.le]; ring
    rw [hpos] at hr
    unfold NodeRef.bits at hr
    have hv := hvalid _ (List.getElem_mem hk)
    have hlsz := layerSize_le_w C (g.inputs[k]).layer
    rw [List.getD_eq_getElem _ _ hk]
    refine ⟨fieldVal_isAt hr.left (by have := hv.1; omega), ?_⟩
    have := fieldVal_isAt hr.right (by have := hv.2; omega)
    simpa [natBits] using this
  · intro t ht
    have htab : g.table.length = g.inputs.length + 1 := by
      have hlen : lam - 1 < C.layers.length := by unfold SymCircuit.depth at hd; omega
      have hmem : C.layers[lam - 1] ∈ C.layers := List.getElem_mem hlen
      apply WF_tab hC _ hmem
      show (C.layers.getD (lam - 1) []).getD i defaultGate ∈ _
      rw [List.getD_eq_getElem _ _ hlen]
      rw [layerSize_eq C lam hl, List.getD_eq_getElem _ _ hlen] at hi
      rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
    have := hG.right.getD t (by omega)
    rw [← this]
    congr 1
    simp [NodeRef.bits, natBits, List.length_flatMap]
    ring
theorem enc_out (hC : C.WellFormed) (hx : xin.length = C.numInputs) (k : ℕ)
    (hk : k < C.outputs.length) :
    fieldVal (C.encode xin) (outPos C + 2 * C.fieldWidth * k) C.fieldWidth =
        (C.outputs.getD k ⟨0, 0⟩).layer ∧
      fieldVal (C.encode xin) (outPos C + 2 * C.fieldWidth * k + C.fieldWidth) C.fieldWidth =
        (C.outputs.getD k ⟨0, 0⟩).index := by
  have h := out_isAt C xin hC hx k hk
  unfold NodeRef.bits at h
  have hv := hC.output_valid _ (List.getElem_mem hk)
  have hw := fw_lt C
  have hlsz := layerSize_le_w C (C.outputs[k]).layer
  rw [List.getD_eq_getElem _ _ hk]
  refine ⟨fieldVal_isAt h.left (by have := hv.1; omega), ?_⟩
  have := fieldVal_isAt h.right (by have := hv.2; omega)
  simpa [natBits] using this
theorem layerLen_le (L : ℕ) (layer : List SymGate) :
    layerLen L layer ≤ L + (2 * L + 1) * (layer.map (fun g => g.inputs.length + 1)).sum := by
  unfold layerLen
  rw [← List.sum_map_mul_left]
  have := List.sum_le_sum (l := layer) (f := gateLen L)
    (g := fun g => (2 * L + 1) * (g.inputs.length + 1)) (fun g _ => by unfold gateLen; nlinarith)
  omega
theorem outPos_bound (hC : C.WellFormed) :
    outPos C + 2 * C.fieldWidth * C.outputs.length ≤
      8 * C.fieldWidth * (C.wireCount + C.depth + 2) := by
  rw [outPos_eq]
  set L := C.fieldWidth
  have hsum : (C.layers.map (layerLen L)).sum ≤
      (C.layers.map (fun _ => L)).sum + (2 * L + 1) *
        (C.layers.map fun layer => (layer.map fun g => g.inputs.length + 1).sum).sum := by
    rw [← List.sum_map_mul_left, ← List.sum_map_add]
    exact List.sum_le_sum (fun a _ => layerLen_le L a)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at hsum
  have hd : C.layers.length = C.depth := rfl
  have hL : 1 ≤ L := fw_pos C
  have hw : C.wireCount = C.numInputs +
      (C.layers.map fun layer => (layer.map fun g => g.inputs.length + 1).sum).sum +
      C.outputs.length := rfl
  set G := (C.layers.map fun layer => (layer.map fun g => g.inputs.length + 1).sum).sum
  rw [hd] at hsum
  nlinarith
theorem gatePos_mono (lam : ℕ) {i j : ℕ} (hij : i ≤ j) : gatePos C lam i ≤ gatePos C lam j := by
  unfold gatePos
  have := sum_take_mono (C.layers.getD (lam - 1) []) (gateLen C.fieldWidth) hij
  omega
theorem layerPos_mono {a b : ℕ} (hab : a ≤ b) : layerPos C a ≤ layerPos C b := by
  unfold layerPos
  have := sum_take_mono C.layers (layerLen C.fieldWidth) (show a - 1 ≤ b - 1 by omega)
  omega
theorem gate_end_layer (lam i : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth)
    (hi : i < C.layerSize lam) :
    gatePos C lam i + gateLen C.fieldWidth (gateAt C ⟨lam, i⟩) ≤ layerPos C (lam + 1) := by
  rw [← gatePos_succ C lam i hl hi, layerPos_succ C lam hl hd]
  exact gatePos_mono C lam hi
theorem gate_end (hC : C.WellFormed) (lam i : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth)
    (hi : i < C.layerSize lam) :
    gatePos C lam i + gateLen C.fieldWidth (gateAt C ⟨lam, i⟩) ≤ outPos C :=
  (gate_end_layer C lam i hl hd hi).trans (layerPos_mono C (by omega))
theorem modOf_le_gateLen (L : ℕ) (hL : 1 ≤ L) (g : SymGate) :
    modOf g.inputs.length ≤ gateLen L g := by
  unfold modOf gateLen
  rcases Nat.eq_zero_or_pos g.inputs.length with h | h
  · rw [h]; simp; omega
  · have := Nat.pow_log_le_self 2 (show g.inputs.length ≠ 0 by omega)
    rw [pow_succ]
    nlinarith
theorem layerSize_lt (lam : ℕ) : C.layerSize lam < 2 ^ C.fieldWidth := by
  have := layerSize_le_w C lam; have := fw_lt C; omega
theorem fanin_lt (lam i : ℕ) : (gateAt C ⟨lam, i⟩).inputs.length < 2 ^ C.fieldWidth := by
  have := fanin_le_w C lam i; have := fw_lt C; omega
theorem out_slot_bound (v : NodeRef) (ℓ : ℕ) (hr : InLayout C (.out v ℓ)) :
    rSlot C.fieldWidth C.depth v ℓ + 1 ≤ 2 ^ C.fieldWidth * (C.depth + 1) * (C.depth + 1) := by
  obtain ⟨hℓ, hl, hi⟩ := hr
  have hB := layerSize_lt C v.layer
  unfold rSlot
  set B := 2 ^ C.fieldWidth
  have h1 : B * v.layer ≤ B * C.depth := Nat.mul_le_mul_left _ (by simp at hl; omega)
  have h2 : B * (C.depth + 1) * ℓ ≤ B * (C.depth + 1) * C.depth := Nat.mul_le_mul_left _ hℓ
  have h3 : B * (C.depth + 1) * (C.depth + 1) = B + B * C.depth + B * (C.depth + 1) * C.depth := by
    ring
  omega
theorem out_addr_end (v : NodeRef) (ℓ : ℕ) (hr : InLayout C (.out v ℓ)) :
    rAddr C.fieldWidth C.depth v ℓ + C.fieldWidth ≤ hBase C.fieldWidth C.depth := by
  have := Nat.mul_le_mul_left C.fieldWidth (out_slot_bound C v ℓ hr)
  unfold rAddr hBase
  rw [Nat.mul_add, mul_one] at this
  omega
theorem help_pos_end (lam i a : ℕ) (hr : InLayout C (.help lam i a)) :
    gatePos C lam i + a + 1 ≤ layerPos C (lam + 1) := by
  obtain ⟨hl, ⟨hlt, hi⟩, ha⟩ := hr
  have := gate_end_layer C lam i hl (by simp at hlt; omega) hi
  have := modOf_le_gateLen C.fieldWidth (fw_pos C) (gateAt C ⟨lam, i⟩)
  omega
theorem regAddr_bound (hC : C.WellFormed) (r : RName) (hr : InLayout C r) :
    regAddr C r + C.fieldWidth ≤ capacity C.wireCount C.depth := by
  unfold capacity
  rw [capL_eq]
  cases r with
  | out v ℓ =>
    have := out_addr_end C v ℓ hr
    simp only [regAddr]; omega
  | help lam i a =>
    have h1 := help_pos_end C lam i a hr
    have h2 := layerPos_mono C (show lam + 1 ≤ C.depth + 1 by
      obtain ⟨_, ⟨hlt, _⟩, _⟩ := hr; simp at hlt; omega)
    have h3 := outPos_bound C hC
    have h4 : gatePos C lam i + a + 1 ≤ 8 * C.fieldWidth * (C.wireCount + C.depth + 2) := by
      unfold outPos at h3; omega
    have := Nat.mul_le_mul_left C.fieldWidth h4
    simp only [regAddr, hAddr]
    rw [Nat.mul_add, mul_one] at this
    omega
theorem hBase_ge : 2 ^ C.fieldWidth ≤ hBase C.fieldWidth C.depth := by
  unfold hBase; omega
theorem regAddr_ge (hC : C.WellFormed) (r : RName) (hr : InLayout C r) :
    C.outputs.length + 1 ≤ regAddr C r := by
  have h1 := nOut_le_w C
  have h2 := fw_lt C
  have h3 := hBase_ge C
  cases r with
  | out v ℓ => simp only [regAddr, rAddr]; omega
  | help lam i a => simp only [regAddr, hAddr]; omega
theorem rSlot_inj (v v' : NodeRef) (ℓ ℓ' : ℕ) (hr : InLayout C (.out v ℓ))
    (hr' : InLayout C (.out v' ℓ'))
    (h : rSlot C.fieldWidth C.depth v ℓ = rSlot C.fieldWidth C.depth v' ℓ') : v = v' ∧ ℓ = ℓ' := by
  obtain ⟨hℓ, hl, hi⟩ := hr
  obtain ⟨hℓ', hl', hi'⟩ := hr'
  have hB := layerSize_lt C v.layer
  have hB' := layerSize_lt C v'.layer
  set B := 2 ^ C.fieldWidth
  have e : ∀ (u : NodeRef) (m : ℕ), rSlot C.fieldWidth C.depth u m =
      u.index + B * (u.layer + (C.depth + 1) * m) := by
    intro u m; unfold rSlot; ring
  rw [e, e] at h
  have hi1 : v.index = v'.index := by
    have := congrArg (· % B) h
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hq : v.layer + (C.depth + 1) * ℓ = v'.layer + (C.depth + 1) * ℓ' := by
    have := congrArg (· / B) h
    have hBpos : 0 < B := by omega
    rw [Nat.add_mul_div_left _ _ hBpos, Nat.add_mul_div_left _ _ hBpos,
      Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at this
    omega
  have hl1 : v.layer = v'.layer := by
    have := congrArg (· % (C.depth + 1)) hq
    simp only [Nat.add_mul_mod_self_left] at this
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have hll : ℓ = ℓ' := by
    rw [hl1] at hq
    have := Nat.eq_of_mul_eq_mul_left (show 0 < C.depth + 1 by omega) (by omega : (C.depth + 1) * ℓ = (C.depth + 1) * ℓ')
    exact this
  refine ⟨?_, hll⟩
  cases v; cases v'; simp_all
theorem gate_before (lam i lam' i' : ℕ) (hl : 1 ≤ lam) (hd : lam ≤ C.depth)
    (hi : i < C.layerSize lam)
    (hlt : lam < lam' ∨ (lam = lam' ∧ i < i')) :
    gatePos C lam i + gateLen C.fieldWidth (gateAt C ⟨lam, i⟩) ≤ gatePos C lam' i' := by
  rcases hlt with h | ⟨rfl, h⟩
  · have h1 := gate_end_layer C lam i hl hd hi
    have h2 := layerPos_mono C (show lam + 1 ≤ lam' by omega)
    have h3 : layerPos C lam' ≤ gatePos C lam' i' := by unfold gatePos; omega
    omega
  · rw [← gatePos_succ C lam i hl hi]
    exact gatePos_mono C lam h
theorem regAddr_disjoint (hC : C.WellFormed) (r r' : RName) (hr : InLayout C r)
    (hr' : InLayout C r') (hne : r ≠ r') :
    regAddr C r + C.fieldWidth ≤ regAddr C r' ∨ regAddr C r' + C.fieldWidth ≤ regAddr C r := by
  have key : ∀ s s' : ℕ, s ≠ s' → ∀ base : ℕ,
      base + C.fieldWidth * s + C.fieldWidth ≤ base + C.fieldWidth * s' ∨
      base + C.fieldWidth * s' + C.fieldWidth ≤ base + C.fieldWidth * s := by
    intro s s' hs base
    rcases Nat.lt_or_gt_of_ne hs with h | h
    · left; have := Nat.mul_le_mul_left C.fieldWidth (show s + 1 ≤ s' by omega)
      rw [Nat.mul_add, mul_one] at this; omega
    · right; have := Nat.mul_le_mul_left C.fieldWidth (show s' + 1 ≤ s by omega)
      rw [Nat.mul_add, mul_one] at this; omega
  cases r with
  | out v ℓ =>
    cases r' with
    | out v' ℓ' =>
      simp only [regAddr, rAddr]
      apply key
      intro h
      obtain ⟨rfl, rfl⟩ := rSlot_inj C v v' ℓ ℓ' hr hr' h
      exact hne rfl
    | help lam i a =>
      left
      have := out_addr_end C v ℓ hr
      simp only [regAddr, hAddr]; omega
  | help lam i a =>
    cases r' with
    | out v' ℓ' =>
      right
      have := out_addr_end C v' ℓ' hr'
      simp only [regAddr, hAddr]; omega
    | help lam' i' a' =>
      simp only [regAddr, hAddr]
      apply key
      obtain ⟨hl, ⟨hlt, hi⟩, ha⟩ := hr
      obtain ⟨hl', ⟨hlt', hi'⟩, ha'⟩ := hr'
      simp only at hlt hlt' hi hi'
      have hm := modOf_le_gateLen C.fieldWidth (fw_pos C) (gateAt C ⟨lam, i⟩)
      have hm' := modOf_le_gateLen C.fieldWidth (fw_pos C) (gateAt C ⟨lam', i'⟩)
      by_cases heq : lam = lam' ∧ i = i'
      · obtain ⟨rfl, rfl⟩ := heq
        intro h
        exact hne (by congr; omega)
      · have : lam < lam' ∨ (lam = lam' ∧ i < i') ∨ lam' < lam ∨ (lam' = lam ∧ i' < i) := by
          omega
        rcases this with h | h | h | h
        · have := gate_before C lam i lam' i' hl (by omega) hi (Or.inl h); omega
        · have := gate_before C lam i lam' i' hl (by omega) hi (Or.inr h); omega
        · have := gate_before C lam' i' lam i hl' (by omega) hi' (Or.inl h); omega
        · have := gate_before C lam' i' lam i hl' (by omega) hi' (Or.inr h); omega
theorem capacity_lt : capacity C.wireCount C.depth < 2 ^ (wOf C) := by
  unfold capacity wOf hBase
  rw [capL_eq]
  have hw := fw_lt C
  have hL : C.fieldWidth < 2 ^ C.fieldWidth := Nat.lt_two_pow_self
  have hL1 := fw_pos C
  rw [show 8 * C.fieldWidth = C.fieldWidth * 8 by ring, pow_mul]
  generalize hBdef : 2 ^ C.fieldWidth = B at hw hL ⊢
  generalize C.fieldWidth = L at hL hL1 ⊢
  generalize C.depth = d at hw ⊢
  generalize C.wireCount = w at hw ⊢
  have hB2 : 2 ≤ B := by omega
  have hd1 : d + 1 ≤ B := by omega
  have hw2 : w + d + 2 ≤ B := by omega
  have e1 : L * (B * (d + 1) * (d + 1)) ≤ B * (B * B * B) :=
    Nat.mul_le_mul hL.le (Nat.mul_le_mul (Nat.mul_le_mul (le_refl B) hd1) hd1)
  have e2 : L * (L * 8 * (w + d + 2)) ≤ 8 * (B * B * B) := by
    calc L * (L * 8 * (w + d + 2)) = 8 * (L * L * (w + d + 2)) := by ring
      _ ≤ 8 * (B * B * B) := Nat.mul_le_mul_left 8
          (Nat.mul_le_mul (Nat.mul_le_mul hL.le hL.le) hw2)
  have e3 : 2 * (B * B * B) ≤ B * (B * B * B) := Nat.mul_le_mul_right _ hB2
  have e4 : 1 ≤ B * B * B := Nat.one_le_iff_ne_zero.mpr (by positivity)
  have e5 : B ≤ B * (B * B * B) := by
    calc B = B * 1 := by ring
      _ ≤ B * (B * B * B) := Nat.mul_le_mul_left _ e4
  have e6 : 16 ≤ B ^ 4 := by
    have := Nat.pow_le_pow_left hB2 4; simpa using this
  have e7 : B * (B * B * B) * 16 ≤ B ^ 8 := by
    calc B * (B * B * B) * 16 ≤ B * (B * B * B) * B ^ 4 := Nat.mul_le_mul_left _ e6
      _ = B ^ 8 := by ring
  have e8 : 0 < B * (B * B * B) := by positivity
  omega
end CS494
end


