-- Prove2me | solution 1 for CountingLinExt33.lemma_7
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T05:31:19.155803+00:00
-- url     : https://prove2.me/submissions/432780b0-77d9-4993-9873-7ffd82f98d9e

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_a3.hex_b8.Def_CountingLinExt33_Main_Orders
import Definitions.hex_fc.hex_c5.Def_CountingLinExt33_Combinatorics
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

set_option autoImplicit false

namespace CountingLinExt33.Lemma7Proof

open CountingLinExt33 CountingLinExt33.Main MinrankTW

/-! ## Layer A: General polynomial-steps to logarithmic time & space (`RunsWithin`) -/

private theorem logLen_pos (v : ℕ) : 1 ≤ logLen v := by
  unfold logLen; omega

private theorem logLen_zero : logLen 0 = 1 := by
  simp [logLen]

private theorem logLen_mono {a b : ℕ} (h : a ≤ b) : logLen a ≤ logLen b := by
  unfold logLen
  have hs : a.size ≤ b.size :=
    Nat.size_le.mpr (lt_of_le_of_lt h (Nat.size_le.mp le_rfl))
  omega

private theorem logLen_le_succ (v : ℕ) : logLen v ≤ v + 1 := by
  unfold logLen
  have hs : v.size ≤ v := Nat.size_le.mpr Nat.lt_two_pow_self
  omega

private theorem logLen_add_le (a b : ℕ) : logLen (a + b) ≤ max (logLen a) (logLen b) + 1 := by
  unfold logLen
  set s := max a.size b.size
  have ha : a < 2 ^ s :=
    lt_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.pow_le_pow_right (by omega) (le_max_left _ _))
  have hb : b < 2 ^ s :=
    lt_of_lt_of_le (Nat.size_le.mp le_rfl) (Nat.pow_le_pow_right (by omega) (le_max_right _ _))
  have hab : a + b < 2 ^ (s + 1) := by
    rw [Nat.pow_succ]; omega
  have hsz : (a + b).size ≤ s + 1 := Nat.size_le.mpr hab
  have hmax : s + 1 = max (a.size + 1) (b.size + 1) := by
    dsimp [s]; omega
  omega

private def instrConstBound : Instr → ℕ
  | .const i v => max i v
  | .add i j k => max i (max j k)
  | .sub i j k => max i (max j k)
  | .half i j => max i j
  | .load i j => max i j
  | .store i j => max i j
  | .jz i l => max i l
  | .halt => 0

private def progConstBound (P : List Instr) : ℕ :=
  P.foldl (fun acc ins => max acc (instrConstBound ins)) 0

private theorem instrConstBound_le_progConstBound (P : List Instr) (pc : ℕ) (ins : Instr)
    (h : P[pc]? = some ins) : instrConstBound ins ≤ progConstBound P := by
  have hmem : ins ∈ P := List.mem_of_getElem? h
  suffices ∀ (l : List Instr) (init : ℕ), ins ∈ l →
      instrConstBound ins ≤ l.foldl (fun acc x => max acc (instrConstBound x)) init by
    exact this P 0 hmem
  intro l
  induction l with
  | nil => intro _ hm; cases hm
  | cons hd tl ih =>
    intro init hm
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hm with rfl | htl
    · have hle : ∀ (xs : List Instr) (a : ℕ),
          a ≤ xs.foldl (fun acc x => max acc (instrConstBound x)) a := by
        intro xs
        induction xs with
        | nil => intro a; exact le_rfl
        | cons x xs ihx =>
          intro a; simp only [List.foldl_cons]
          exact le_trans (le_max_left _ _) (ihx _)
      exact le_trans (le_max_right _ _) (hle tl _)
    · exact ih _ htl

private def memLogBound (m : ℕ → ℕ) (L : ℕ) : Prop :=
  ∀ i, m i ≠ 0 → logLen i ≤ L ∧ logLen (m i) ≤ L

private theorem memLogBound_val {m : ℕ → ℕ} {L : ℕ} (h : memLogBound m L) (hL : 1 ≤ L) (i : ℕ) :
    logLen (m i) ≤ L := by
  by_cases hi : m i = 0
  · rw [hi, logLen_zero]; exact hL
  · exact (h i hi).2

private theorem memLogBound_mono {m : ℕ → ℕ} {L₁ L₂ : ℕ} (h : memLogBound m L₁) (hle : L₁ ≤ L₂) :
    memLogBound m L₂ := fun i hi =>
  ⟨le_trans (h i hi).1 hle, le_trans (h i hi).2 hle⟩

private theorem memLogBound_update {m : ℕ → ℕ} {L a v : ℕ} (hm : memLogBound m L)
    (ha : logLen a ≤ L) (hv : logLen v ≤ L) :
    memLogBound (Function.update m a v) L := by
  intro i hi
  by_cases hia : i = a
  · subst hia
    rw [Function.update_self]
    exact ⟨ha, hv⟩
  · rw [Function.update_of_ne hia] at hi ⊢
    exact hm i hi

private theorem step_memLogBound_and_cost (P : List Instr) (c : Config) (L : ℕ)
    (hm : memLogBound c.mem L) (hP : logLen (progConstBound P) ≤ L) (hL : 1 ≤ L) :
    memLogBound (step P c).mem (L + 1) ∧ stepCost P c ≤ 1 + 7 * (L + 1) := by
  have hm1 : memLogBound c.mem (L + 1) := memLogBound_mono hm (Nat.le_succ L)
  have hval : ∀ x, logLen (c.mem x) ≤ L := memLogBound_val hm hL
  cases hpc : P[c.pc]? with
  | none =>
    simp only [step, stepCost, hpc]
    exact ⟨hm1, by omega⟩
  | some ins =>
    have hb : instrConstBound ins ≤ progConstBound P := instrConstBound_le_progConstBound P c.pc ins hpc
    have hlogb : logLen (instrConstBound ins) ≤ L := le_trans (logLen_mono hb) hP
    cases ins with
    | halt =>
      simp only [step, stepCost, hpc]
      exact ⟨hm1, by omega⟩
    | const i v =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left i v)) hlogb
      have hv : logLen v ≤ L := le_trans (logLen_mono (le_max_right i v)) hlogb
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | add i j k =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hlogb
      have hk : logLen k ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hlogb
      have hmj := hval j
      have hmk := hval k
      have hsum : logLen (c.mem j + c.mem k) ≤ L + 1 :=
        le_trans (logLen_add_le _ _) (by omega)
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) hsum, by omega⟩
    | sub i j k =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_left _ _) (le_max_right _ _))) hlogb
      have hk : logLen k ≤ L :=
        le_trans (logLen_mono (le_trans (le_max_right _ _) (le_max_right _ _))) hlogb
      have hmj := hval j
      have hmk := hval k
      have hsub : logLen (c.mem j - c.mem k) ≤ L := le_trans (logLen_mono (Nat.sub_le _ _)) hmj
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | half i j =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmj := hval j
      have hhf : logLen (c.mem j / 2) ≤ L := le_trans (logLen_mono (Nat.div_le_self _ _)) hmj
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | load i j =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmj := hval j
      have hmjj := hval (c.mem j)
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | store i j =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hj : logLen j ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmi := hval i
      have hmj := hval j
      simp only [step, stepCost, hpc]
      exact ⟨memLogBound_update hm1 (by omega) (by omega), by omega⟩
    | jz i l =>
      have hi : logLen i ≤ L := le_trans (logLen_mono (le_max_left _ _)) hlogb
      have hl : logLen l ≤ L := le_trans (logLen_mono (le_max_right _ _)) hlogb
      have hmi := hval i
      simp only [step, stepCost, hpc]
      constructor
      · split_ifs <;> exact hm1
      · omega

private theorem run_memLogBound_and_cost (P : List Instr) :
    ∀ (t : ℕ) (c : Config) (L : ℕ),
      memLogBound c.mem L → logLen (progConstBound P) ≤ L → 1 ≤ L →
      memLogBound (run P c t).mem (L + t) ∧ runCost P c t ≤ t * (1 + 7 * (L + t)) := by
  intro t
  induction t with
  | zero =>
    intro c L hm _ _
    simp [run, runCost, hm]
  | succ t ih =>
    intro c L hm hP hL
    have ⟨hm1, hc1⟩ := step_memLogBound_and_cost P c L hm hP hL
    have ⟨hm2, hc2⟩ := ih (step P c) (L + 1) hm1 (by omega) (by omega)
    rw [run, runCost]
    have hL1 : L + 1 + t = L + (t + 1) := by omega
    rw [hL1] at hm2 hc2
    refine ⟨hm2, ?_⟩
    have hstep : 1 + 7 * (L + 1) ≤ 1 + 7 * (L + (t + 1)) := by omega
    have hmul : (t + 1) * (1 + 7 * (L + (t + 1))) =
        (1 + 7 * (L + (t + 1))) + t * (1 + 7 * (L + (t + 1))) := by ring
    omega

private theorem run_add (P : List Instr) (c : Config) (t₁ t₂ : ℕ) :
    run P c (t₁ + t₂) = run P (run P c t₁) t₂ := by
  induction t₁ generalizing c with
  | zero => simp [run]
  | succ t₁ ih =>
    rw [Nat.succ_add, run, run]
    exact ih (step P c)

private theorem step_of_halted (P : List Instr) (c : Config) (h : IsHalted P c) :
    step P c = c := by
  rcases h with h | h <;> simp [step, h]

private theorem run_of_halted (P : List Instr) (c : Config) (h : IsHalted P c) (k : ℕ) :
    run P c k = c := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run, step_of_halted P c h, ih]

private theorem run_eq_min_of_halted (P : List Instr) (c : Config) (T : ℕ)
    (hHalt : IsHalted P (run P c T)) (t : ℕ) :
    run P c t = run P c (min t T) := by
  by_cases hle : t ≤ T
  · rw [Nat.min_eq_left hle]
  · rw [Nat.min_eq_right (by omega)]
    have hsplit : t = T + (t - T) := by omega
    rw [hsplit, run_add, run_of_halted P _ hHalt]

private theorem step_diff_at_most_one (P : List Instr) (c : Config) :
    ∃ a : ℕ, ∀ i, i ≠ a → (step P c).mem i = c.mem i := by
  cases hpc : P[c.pc]? with
  | none => exact ⟨0, fun _ _ => by simp [step, hpc]⟩
  | some ins =>
    cases ins with
    | halt => exact ⟨0, fun _ _ => by simp [step, hpc]⟩
    | const i v => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | add i j k => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | sub i j k => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | half i j => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | load i j => exact ⟨i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | store i j => exact ⟨c.mem i, fun x hx => by simp [step, hpc, Function.update_of_ne hx]⟩
    | jz i l =>
      refine ⟨0, fun x _ => ?_⟩
      simp only [step, hpc]
      split_ifs <;> rfl

private theorem run_written_set (P : List Instr) :
    ∀ (t : ℕ) (c : Config),
      ∃ W : Finset ℕ, W.card ≤ t ∧
        ∀ k ≤ t, ∀ i, (run P c k).mem i ≠ c.mem i → i ∈ W := by
  intro t
  induction t with
  | zero =>
    intro c
    exact ⟨∅, le_rfl, fun k hk i hne => by
      have hk0 : k = 0 := by omega
      subst hk0; exact absurd rfl hne⟩
  | succ t ih =>
    intro c
    obtain ⟨a, ha⟩ := step_diff_at_most_one P c
    obtain ⟨W', hW'card, hW'mem⟩ := ih (step P c)
    refine ⟨insert a W', ?_, ?_⟩
    · exact le_trans (Finset.card_insert_le a W') (by omega)
    · intro k hk i hne
      cases k with
      | zero => exact absurd rfl hne
      | succ k' =>
        rw [run] at hne
        by_cases hstep : (run P (step P c) k').mem i = (step P c).mem i
        · have hne' : (step P c).mem i ≠ c.mem i := by rw [← hstep]; exact hne
          by_cases hia : i = a
          · subst hia; exact Finset.mem_insert_self _ _
          · exact absurd (ha i hia) hne'
        · exact Finset.mem_insert_of_mem (hW'mem k' (by omega) i hstep)

private theorem runsWithin_of_steps (P : List Instr) (input : List ℕ) (M T L0 : ℕ)
    (Q : (ℕ → ℕ) → Prop)
    (hM : ∀ i, inputMem input i ≤ M)
    (hL0_const : logLen (progConstBound P) ≤ L0)
    (hL0_len : logLen input.length ≤ L0)
    (hL0_val : logLen M ≤ L0)
    (hL0_pos : 1 ≤ L0)
    (hHalt : IsHalted P (run P ⟨0, inputMem input⟩ T))
    (hQ : Q (run P ⟨0, inputMem input⟩ T).mem)
    (B : ℕ)
    (hB_time : T * (1 + 7 * (L0 + T)) ≤ B)
    (hB_space : (input.length + T) * (2 * (L0 + T)) ≤ B) :
    RunsWithin P input (B : ℝ) Q := by
  have hm0 : memLogBound (inputMem input) L0 := by
    intro i hi
    have hlt : i < input.length := by
      by_contra hge
      have hge' : input.length ≤ i := Nat.le_of_not_lt hge
      have h0 : inputMem input i = 0 := by
        simp [inputMem, List.getElem?_eq_none hge']
      exact hi h0
    exact ⟨le_trans (logLen_mono (Nat.le_of_lt hlt)) hL0_len,
           le_trans (logLen_mono (hM i)) hL0_val⟩
  have hfloor : ⌊(B : ℝ)⌋₊ = B := Nat.floor_natCast B
  rw [RunsWithin, hfloor]
  constructor
  · -- HaltsWithin
    have ⟨_, hcost⟩ := run_memLogBound_and_cost P T ⟨0, inputMem input⟩ L0 hm0 hL0_const hL0_pos
    exact ⟨T, hHalt, le_trans hcost hB_time, hQ⟩
  · -- SpaceWithin
    classical
    obtain ⟨W, hWcard, hWmem⟩ := run_written_set P T ⟨0, inputMem input⟩
    let s0 : Finset ℕ := Finset.range input.length ∪ W
    let s : Finset ℕ := s0.filter (fun i => ∃ k ≤ T, (run P ⟨0, inputMem input⟩ k).mem i ≠ 0)
    let b : ℕ → ℕ := fun i => (Finset.range (T + 1)).sup (fun k => (run P ⟨0, inputMem input⟩ k).mem i)
    refine ⟨s, b, ?_, ?_, ?_⟩
    · intro t i hne
      have heq := run_eq_min_of_halted P ⟨0, inputMem input⟩ T hHalt t
      rw [heq] at hne
      set k := min t T
      have hk : k ≤ T := Nat.min_le_right t T
      refine Finset.mem_filter.mpr ⟨?_, ⟨k, hk, hne⟩⟩
      by_cases h0 : inputMem input i = 0
      · have hdiff : (run P ⟨0, inputMem input⟩ k).mem i ≠ inputMem input i := by
          rw [h0]; exact hne
        exact Finset.mem_union_right _ (hWmem k hk i hdiff)
      · have hlt : i < input.length := by
          by_contra hge
          have hge' : input.length ≤ i := Nat.le_of_not_lt hge
          exact h0 (by simp [inputMem, List.getElem?_eq_none hge'])
        exact Finset.mem_union_left _ (Finset.mem_range.mpr hlt)
    · intro t i
      have heq := run_eq_min_of_halted P ⟨0, inputMem input⟩ T hHalt t
      rw [heq]
      exact Finset.le_sup (f := fun k => (run P ⟨0, inputMem input⟩ k).mem i)
        (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.min_le_right t T)))
    · have hterm : ∀ i ∈ s, logLen i + logLen (b i) ≤ 2 * (L0 + T) := by
        intro i hi
        obtain ⟨_, k, hk, hkne⟩ := Finset.mem_filter.mp hi
        have hmi := (run_memLogBound_and_cost P k ⟨0, inputMem input⟩ L0 hm0 hL0_const hL0_pos).1 i hkne
        have hli : logLen i ≤ L0 + T := le_trans hmi.1 (by omega)
        have hlb : logLen (b i) ≤ L0 + T := by
          have hne_range : (Finset.range (T + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (by omega)⟩
          obtain ⟨k', hk'mem, hk'eq⟩ :=
            Finset.exists_mem_eq_sup (Finset.range (T + 1)) hne_range
              (fun k => (run P ⟨0, inputMem input⟩ k).mem i)
          have hk' : k' ≤ T := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk'mem)
          have hmb := (run_memLogBound_and_cost P k' ⟨0, inputMem input⟩ L0 hm0 hL0_const hL0_pos).1
          dsimp only [b]
          rw [hk'eq]
          exact le_trans (memLogBound_val hmb (by omega) i) (by omega)
        omega
      have hsum : ∑ i ∈ s, (logLen i + logLen (b i)) ≤ s.card * (2 * (L0 + T)) := by
        calc ∑ i ∈ s, (logLen i + logLen (b i))
            ≤ ∑ _i ∈ s, (2 * (L0 + T)) := Finset.sum_le_sum hterm
          _ = s.card * (2 * (L0 + T)) := by simp
      have hscard : s.card ≤ input.length + T := by
        calc s.card ≤ s0.card := Finset.card_filter_le _ _
          _ ≤ (Finset.range input.length).card + W.card := Finset.card_union_le _ _
          _ = input.length + W.card := by simp
          _ ≤ input.length + T := by omega
      exact le_trans hsum (le_trans (Nat.mul_le_mul_right _ hscard) hB_space)

/-! ## Layer B: Structured RAM Combinators (`Stmt`, `compile`, `Exec`) -/

private inductive Stmt where
  | nop
  | op (i : Instr)
  | seq (s₁ s₂ : Stmt)
  | ifz (r : ℕ) (t e : Stmt)
  | whileNZ (r : ℕ) (body : Stmt)

private def Stmt.len : Stmt → ℕ
  | .nop => 0
  | .op _ => 1
  | .seq s₁ s₂ => s₁.len + s₂.len
  | .ifz _ t e => 1 + e.len + 1 + t.len
  | .whileNZ _ body => 1 + body.len + 1

private def Stmt.compile (rz : ℕ) (base : ℕ) : Stmt → List Instr
  | .nop => []
  | .op i => [i]
  | .seq s₁ s₂ =>
    s₁.compile rz base ++ s₂.compile rz (base + s₁.len)
  | .ifz r t e =>
    let tBase := base + 1 + e.len + 1
    [.jz r tBase] ++ e.compile rz (base + 1) ++ [.jz rz (tBase + t.len)] ++ t.compile rz tBase
  | .whileNZ r body =>
    let exitPC := base + 1 + body.len + 1
    [.jz r exitPC] ++ body.compile rz (base + 1) ++ [.jz rz base]

private theorem Stmt.compile_length (rz : ℕ) (s : Stmt) :
    ∀ base, (s.compile rz base).length = s.len := by
  induction s with
  | nop => intro base; rfl
  | op _ => intro base; rfl
  | seq s₁ s₂ ih₁ ih₂ =>
    intro base
    simp only [Stmt.compile, Stmt.len, List.length_append, ih₁, ih₂]
  | ifz r t e iht ihe =>
    intro base
    simp only [Stmt.compile, Stmt.len, List.length_append, List.length_singleton, iht, ihe]
  | whileNZ r body ihb =>
    intro base
    simp only [Stmt.compile, Stmt.len, List.length_append, List.length_singleton, ihb]

private def HasCodeAt (P : List Instr) (base : ℕ) (code : List Instr) : Prop :=
  ∀ k (hk : k < code.length), P[base + k]? = some code[k]

private theorem hasCodeAt_append_left {P : List Instr} {base : ℕ} {c₁ c₂ : List Instr}
    (h : HasCodeAt P base (c₁ ++ c₂)) : HasCodeAt P base c₁ := by
  intro k hk
  have hlt : k < (c₁ ++ c₂).length := by simp; omega
  have hget := h k hlt
  simp only [List.getElem_append_left hk] at hget
  exact hget

private theorem hasCodeAt_append_right {P : List Instr} {base : ℕ} {c₁ c₂ : List Instr}
    (h : HasCodeAt P base (c₁ ++ c₂)) : HasCodeAt P (base + c₁.length) c₂ := by
  intro k hk
  have hlt : c₁.length + k < (c₁ ++ c₂).length := by simp; omega
  have hget := h (c₁.length + k) hlt
  rw [← Nat.add_assoc] at hget
  have hge : c₁.length ≤ c₁.length + k := Nat.le_add_right _ _
  rw [List.getElem_append_right hge] at hget
  simpa using hget

private theorem hasCodeAt_head {P : List Instr} {base : ℕ} {ins : Instr} {rest : List Instr}
    (h : HasCodeAt P base ([ins] ++ rest)) : P[base]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

private theorem hasCodeAt_single {P : List Instr} {base : ℕ} {ins : Instr}
    (h : HasCodeAt P base [ins]) : P[base]? = some ins := by
  have h0 := h 0 (by simp)
  simpa using h0

private theorem hasCodeAt_self_append (c rest : List Instr) :
    HasCodeAt (c ++ rest) 0 c := by
  intro k hk
  simp only [Nat.zero_add]
  have hlt : k < (c ++ rest).length := by simp; omega
  rw [List.getElem?_eq_getElem hlt, List.getElem_append_left hk]

private def Exec (P : List Instr) (rz base : ℕ) (s : Stmt) (m₁ m₂ : ℕ → ℕ) (t : ℕ) : Prop :=
  run P ⟨base, m₁⟩ t = ⟨base + s.len, m₂⟩

private theorem exec_nop {P : List Instr} {rz base : ℕ} (m : ℕ → ℕ) :
    Exec P rz base .nop m m 0 := by
  simp [Exec, Stmt.len, run]

private theorem exec_const {P : List Instr} {rz base i v : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.const i v)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.const i v)) m (Function.update m i v) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_add {P : List Instr} {rz base i j k : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.add i j k)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.add i j k)) m (Function.update m i (m j + m k)) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_sub {P : List Instr} {rz base i j k : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.sub i j k)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.sub i j k)) m (Function.update m i (m j - m k)) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_load {P : List Instr} {rz base i j : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.load i j)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.load i j)) m (Function.update m i (m (m j))) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_store {P : List Instr} {rz base i j : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.store i j)).compile rz base)) (m : ℕ → ℕ) :
    Exec P rz base (.op (.store i j)) m (Function.update m (m i) (m j)) 1 := by
  have h0 := hasCodeAt_single hc
  simp [Exec, Stmt.len, run, step, h0]

private theorem exec_seq {P : List Instr} {rz base : ℕ} {s₁ s₂ : Stmt}
    {m₁ m₂ m₃ : ℕ → ℕ} {t₁ t₂ : ℕ}
    (h₁ : Exec P rz base s₁ m₁ m₂ t₁)
    (h₂ : Exec P rz (base + s₁.len) s₂ m₂ m₃ t₂) :
    Exec P rz base (.seq s₁ s₂) m₁ m₃ (t₁ + t₂) := by
  unfold Exec at h₁ h₂ ⊢
  rw [run_add, h₁, h₂]
  simp [Stmt.len, Nat.add_assoc]

private theorem hasCodeAt_seq_left {P : List Instr} {rz base : ℕ} {s₁ s₂ : Stmt}
    (hc : HasCodeAt P base ((Stmt.seq s₁ s₂).compile rz base)) :
    HasCodeAt P base (s₁.compile rz base) :=
  hasCodeAt_append_left hc

private theorem hasCodeAt_seq_right {P : List Instr} {rz base : ℕ} {s₁ s₂ : Stmt}
    (hc : HasCodeAt P base ((Stmt.seq s₁ s₂).compile rz base)) :
    HasCodeAt P (base + s₁.len) (s₂.compile rz (base + s₁.len)) := by
  have h := hasCodeAt_append_right hc
  rwa [Stmt.compile_length] at h

private theorem hasCodeAt_ifz_else {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base)) :
    HasCodeAt P (base + 1) (e.compile rz (base + 1)) := by
  simp only [Stmt.compile, List.append_assoc] at hc
  exact hasCodeAt_append_left (hasCodeAt_append_right hc)

private theorem hasCodeAt_ifz_then {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base)) :
    HasCodeAt P (base + 1 + e.len + 1) (t.compile rz (base + 1 + e.len + 1)) := by
  simp only [Stmt.compile] at hc
  have h1 := hasCodeAt_append_right hc
  have hlen : base + (([Instr.jz r (base + 1 + e.len + 1)] ++ e.compile rz (base + 1)) ++
      [Instr.jz rz (base + 1 + e.len + 1 + t.len)]).length = base + 1 + e.len + 1 := by
    simp only [List.length_append, List.length_singleton, Stmt.compile_length]; omega
  rw [hlen] at h1
  exact h1

private theorem exec_ifz_zero {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    {m₁ m₂ : ℕ → ℕ} {tt : ℕ}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base))
    (hr : m₁ r = 0)
    (ht : Exec P rz (base + 1 + e.len + 1) t m₁ m₂ tt) :
    Exec P rz base (.ifz r t e) m₁ m₂ (1 + tt) := by
  have h0 : P[base]? = some (.jz r (base + 1 + e.len + 1)) := by
    simp only [Stmt.compile, List.append_assoc] at hc
    exact hasCodeAt_head hc
  unfold Exec at ht ⊢
  rw [run_add]
  have hstep1 : run P ⟨base, m₁⟩ 1 = ⟨base + 1 + e.len + 1, m₁⟩ := by
    simp [run, step, h0, hr]
  rw [hstep1, ht]
  congr 1
  simp only [Stmt.len]
  omega

private theorem exec_ifz_nz {P : List Instr} {rz base r : ℕ} {t e : Stmt}
    {m₁ m₂ : ℕ → ℕ} {te : ℕ}
    (hc : HasCodeAt P base ((Stmt.ifz r t e).compile rz base))
    (hr : m₁ r ≠ 0)
    (he : Exec P rz (base + 1) e m₁ m₂ te)
    (hz : m₂ rz = 0) :
    Exec P rz base (.ifz r t e) m₁ m₂ (1 + te + 1) := by
  have h0 : P[base]? = some (.jz r (base + 1 + e.len + 1)) := by
    simp only [Stmt.compile, List.append_assoc] at hc
    exact hasCodeAt_head hc
  set tBase := base + 1 + e.len + 1
  have hjmp : P[base + 1 + e.len]? = some (.jz rz (tBase + t.len)) := by
    simp only [Stmt.compile] at hc
    have h1 := hasCodeAt_append_left hc
    have h2 := hasCodeAt_append_right h1
    have h3 := hasCodeAt_single h2
    have hidx : base + ([Instr.jz r tBase] ++ e.compile rz (base + 1)).length = base + 1 + e.len := by
      simp only [List.length_append, List.length_singleton, Stmt.compile_length]; omega
    change P[base + ([Instr.jz r tBase] ++ e.compile rz (base + 1)).length]? = some (.jz rz (tBase + t.len)) at h3
    rw [hidx] at h3
    exact h3
  unfold Exec at he ⊢
  rw [run_add, run_add]
  have hstep1 : run P ⟨base, m₁⟩ 1 = ⟨base + 1, m₁⟩ := by
    simp [run, step, h0, hr]
  rw [hstep1, he]
  have hstep2 : run P ⟨base + 1 + e.len, m₂⟩ 1 = ⟨tBase + t.len, m₂⟩ := by
    simp [run, step, hjmp, hz]
  rw [hstep2]
  congr 1
  simp only [Stmt.len, tBase]
  omega

private theorem hasCodeAt_while_body {P : List Instr} {rz base r : ℕ} {body : Stmt}
    (hc : HasCodeAt P base ((Stmt.whileNZ r body).compile rz base)) :
    HasCodeAt P (base + 1) (body.compile rz (base + 1)) := by
  simp only [Stmt.compile, List.append_assoc] at hc
  exact hasCodeAt_append_left (hasCodeAt_append_right hc)

private theorem exec_whileNZ {P : List Instr} {rz base r : ℕ} {body : Stmt}
    (hc : HasCodeAt P base ((Stmt.whileNZ r body).compile rz base))
    (Inv : (ℕ → ℕ) → Prop) (rank : (ℕ → ℕ) → ℕ) (stepBound : ℕ)
    (hstep : ∀ m, Inv m → m r ≠ 0 →
      ∃ m' tb, Exec P rz (base + 1) body m m' tb ∧ tb ≤ stepBound ∧
        Inv m' ∧ m' rz = 0 ∧ rank m' < rank m) :
    ∀ k m, Inv m → rank m ≤ k →
      ∃ m' t, Exec P rz base (.whileNZ r body) m m' t ∧
        t ≤ k * (stepBound + 2) + 1 ∧ Inv m' ∧ m' r = 0 := by
  set exitPC := base + 1 + body.len + 1
  have h0 : P[base]? = some (.jz r exitPC) := by
    simp only [Stmt.compile, List.append_assoc] at hc
    exact hasCodeAt_head hc
  have hback : P[base + 1 + body.len]? = some (.jz rz base) := by
    simp only [Stmt.compile] at hc
    have h1 := hasCodeAt_append_right hc
    have h2 := hasCodeAt_single h1
    have hidx : base + ([Instr.jz r exitPC] ++ body.compile rz (base + 1)).length = base + 1 + body.len := by
      simp only [List.length_append, List.length_singleton, Stmt.compile_length]; omega
    change P[base + ([Instr.jz r exitPC] ++ body.compile rz (base + 1)).length]? = some (.jz rz base) at h2
    rw [hidx] at h2
    exact h2
  have hlen : base + (Stmt.whileNZ r body).len = exitPC := by
    simp only [Stmt.len, exitPC]; omega
  intro k
  induction k with
  | zero =>
    intro m hm hrank
    by_cases hr : m r = 0
    · refine ⟨m, 1, ?_, by omega, hm, hr⟩
      unfold Exec; rw [hlen]
      simp [run, step, h0, hr]
    · obtain ⟨m', _, _, _, _, _, hlt⟩ := hstep m hm hr
      omega
  | succ k ih =>
    intro m hm hrank
    by_cases hr : m r = 0
    · refine ⟨m, 1, ?_, by omega, hm, hr⟩
      unfold Exec; rw [hlen]
      simp [run, step, h0, hr]
    · obtain ⟨m₁, tb, hbody, htb, hm₁, hrz₁, hlt⟩ := hstep m hm hr
      obtain ⟨m₂, trec, hrec, htrec, hm₂, hr₂⟩ := ih m₁ hm₁ (by omega)
      refine ⟨m₂, 1 + tb + 1 + trec, ?_, ?_, hm₂, hr₂⟩
      · unfold Exec at hbody hrec ⊢
        rw [run_add, run_add, run_add]
        have hs1 : run P ⟨base, m⟩ 1 = ⟨base + 1, m⟩ := by simp [run, step, h0, hr]
        rw [hs1, hbody]
        have hs2 : run P ⟨base + 1 + body.len, m₁⟩ 1 = ⟨base, m₁⟩ := by
          simp [run, step, hback, hrz₁]
        rw [hs2, hrec]
      · have hmul : (k + 1) * (stepBound + 2) + 1 = k * (stepBound + 2) + 1 + (stepBound + 2) := by ring
        omega

/-! ## Layer C: Combinatorial Star-Packing Invariant & Local Improvement -/

private structure PackingInv {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (role center deg : Fin n → ℕ) : Prop where
  outside : ∀ u : Fin n, u ∉ C → role u = 0
  role_le : ∀ u : Fin n, role u ≤ 2
  center_self : ∀ u : Fin n, role u = 1 → center u = u.val
  center_deg : ∀ u : Fin n, role u = 1 →
    deg u = (C.filter (fun w => role w = 2 ∧ center w = u.val)).card ∧
    1 ≤ deg u ∧ deg u ≤ 5
  leaf_valid : ∀ u : Fin n, role u = 2 →
    ∃ c : Fin n, c ∈ C ∧ role c = 1 ∧ center u = c.val ∧ c ≠ u ∧ (f u = c ∨ f c = u)

private def covCount {n : ℕ} (C : Finset (Fin n)) (role : Fin n → ℕ) : ℕ :=
  (C.filter (fun u => role u ≠ 0)).card

private def badCount {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n)
    (role center : Fin n → ℕ) : ℕ :=
  (C.filter (fun u => role u = 2 ∧ (f u).val ≠ center u)).card

private def packingRank {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n)
    (role center : Fin n → ℕ) : ℕ :=
  2 * (n - covCount C role) + badCount C f role center

private theorem covCount_le {n : ℕ} (C : Finset (Fin n)) (role : Fin n → ℕ) :
    covCount C role ≤ n := by
  calc covCount C role ≤ C.card := Finset.card_filter_le _ _
    _ ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ C
    _ = n := by simp

private theorem packingInv_init {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) :
    PackingInv G C f (fun _ => 0) (fun _ => 0) (fun _ => 0) where
  outside _ _ := rfl
  role_le _ := by omega
  center_self _ h := by omega
  center_deg _ h := by omega
  leaf_valid _ h := by omega

private theorem packingRank_init {n : ℕ} (C : Finset (Fin n)) (f : Fin n → Fin n) :
    packingRank C f (fun _ => 0) (fun _ => 0) = 2 * n := by
  simp [packingRank, covCount, badCount]

private theorem isStarPartition_of_full {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {role center deg : Fin n → ℕ}
    (hf : IsStarMap G C f)
    (hinv : PackingInv G C f role center deg)
    (hfull : ∀ u ∈ C, role u ≠ 0) :
    IsStarPartition G C (labelBlocks C center) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Every block is a star block
    intro S hS
    obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hS
    have hv_nz : role v ≠ 0 := hfull v hvC
    have hv_le : role v ≤ 2 := hinv.role_le v
    have hc_ex : ∃ c : Fin n, c ∈ C ∧ role c = 1 ∧ center v = c.val := by
      by_cases hv1 : role v = 1
      · exact ⟨v, hvC, hv1, hinv.center_self v hv1⟩
      · have hv2 : role v = 2 := by omega
        obtain ⟨c, hcC, hrc, hcv, _, _⟩ := hinv.leaf_valid v hv2
        exact ⟨c, hcC, hrc, hcv⟩
    obtain ⟨c, hcC, hrc, hcv⟩ := hc_ex
    have hcc : center c = c.val := hinv.center_self c hrc
    have hdeg := hinv.center_deg c hrc
    set L := C.filter (fun w => role w = 2 ∧ center w = c.val)
    set B := C.filter (fun w => center w = center v)
    have hBeq : B = insert c L := by
      ext w
      simp only [B, L, hcv, Finset.mem_filter, Finset.mem_insert]
      constructor
      · intro ⟨hwC, hwc⟩
        by_cases hwe : w = c
        · exact Or.inl hwe
        · refine Or.inr ⟨hwC, ?_, hwc⟩
          have hwnz := hfull w hwC
          have hwle := hinv.role_le w
          by_cases hw1 : role w = 1
          · have hww := hinv.center_self w hw1
            have : w.val = c.val := by omega
            exact absurd (Fin.ext this) hwe
          · omega
      · intro h
        rcases h with rfl | ⟨hwC, _, hwc⟩
        · exact ⟨hcC, hcc⟩
        · exact ⟨hwC, hwc⟩
    have hcnotL : c ∉ L := by
      simp [L, hrc]
    have hcard : B.card = deg c + 1 := by
      rw [hBeq, Finset.card_insert_of_notMem hcnotL, ← hdeg.1]
    refine ⟨by omega, by omega, c, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hcC, by rw [hcc, hcv]⟩
    · intro w hw hwc
      rw [hBeq, Finset.mem_insert] at hw
      rcases hw with rfl | hwL
      · exact absurd rfl hwc
      · obtain ⟨hwC, hwr2, hwcent⟩ := Finset.mem_filter.mp hwL
        obtain ⟨c', _, _, hc'v, _, hedge⟩ := hinv.leaf_valid w hwr2
        have hc'eq : c' = c := Fin.ext (by omega)
        rcases hc'eq with rfl
        rcases hedge with hfw | hfc
        · exact (by simpa [hfw] using (hf.1 w hwC).2.1 : G.Adj w c').symm
        · exact by simpa [hfc] using (hf.1 c' hcC).2.1
  · -- Disjointness of distinct blocks
    intro S hS T hT hne
    obtain ⟨u, huC, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨v, hvC, rfl⟩ := Finset.mem_image.mp hT
    rw [Finset.disjoint_left]
    intro w hwS hwT
    have hwu := (Finset.mem_filter.mp hwS).2
    have hwv := (Finset.mem_filter.mp hwT).2
    have huv : center u = center v := by omega
    apply hne
    ext x
    simp [huv]
  · -- Covering C
    ext w
    simp only [labelBlocks, Finset.mem_biUnion, Finset.mem_image, id_eq]
    constructor
    · rintro ⟨S, ⟨v, _, rfl⟩, hwS⟩
      exact (Finset.mem_filter.mp hwS).1
    · intro hwC
      exact ⟨C.filter (fun x => center x = center w), ⟨w, hwC, rfl⟩,
        Finset.mem_filter.mpr ⟨hwC, rfl⟩⟩

private theorem exists_bad_leaf {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {role center deg : Fin n → ℕ}
    (hf : IsStarMap G C f)
    (hinv : PackingInv G C f role center deg)
    {v z : Fin n} (hvC : v ∈ C) (hv0 : role v = 0) (hz : z = f v)
    (hrz : role z = 1) (hdegz : deg z = 5) :
    ∃ w : Fin n, w ∈ C ∧ role w = 2 ∧ center w = z.val ∧ (f w).val ≠ z.val := by
  by_contra hall
  push Not at hall
  set L := C.filter (fun w => role w = 2 ∧ center w = z.val)
  have hLcard : L.card = 5 := by
    have := (hinv.center_deg z hrz).1
    dsimp only [L]
    omega
  have hvnotL : v ∉ L := by simp [L, hv0]
  have hsub : insert v L ⊆ C.filter (fun w => f w = z) := by
    intro w hw
    rw [Finset.mem_insert] at hw
    rcases hw with rfl | hwL
    · exact Finset.mem_filter.mpr ⟨hvC, hz.symm⟩
    · obtain ⟨hwC, hwr, hwc⟩ := Finset.mem_filter.mp hwL
      have hfw : (f w).val = z.val := hall w hwC hwr hwc
      exact Finset.mem_filter.mpr ⟨hwC, Fin.ext hfw⟩
  have h6 : 6 ≤ (C.filter (fun w => f w = z)).card := by
    calc 6 = L.card + 1 := by omega
      _ = (insert v L).card := (Finset.card_insert_of_notMem hvnotL).symm
      _ ≤ (C.filter (fun w => f w = z)).card := Finset.card_le_card hsub
  have hzC : z ∈ C := hz ▸ (hf.1 v hvC).1
  have h5 : (C.filter (fun w => f w = z)).card ≤ 5 := hf.2 z hzC
  omega

-- Helper for cardinality change of a Finset.filter when predicate changes at a few points
private theorem filter_card_insert_point {α : Type*} [DecidableEq α] (C : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a : α)
    (haC : a ∈ C) (hpa : ¬ p a) (hqa : q a)
    (heq : ∀ x ∈ C, x ≠ a → (q x ↔ p x)) :
    (C.filter q).card = (C.filter p).card + 1 := by
  have hset : C.filter q = insert a (C.filter p) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_insert]
    by_cases hxa : x = a
    · subst hxa; simp [haC, hpa, hqa]
    · constructor
      · rintro ⟨hxC, hqx⟩; exact Or.inr ⟨hxC, (heq x hxC hxa).mp hqx⟩
      · rintro (rfl | ⟨hxC, hpx⟩)
        · exact absurd rfl hxa
        · exact ⟨hxC, (heq x hxC hxa).mpr hpx⟩
  have hnot : a ∉ C.filter p := by simp [hpa]
  rw [hset, Finset.card_insert_of_notMem hnot]

private theorem filter_card_erase_point {α : Type*} [DecidableEq α] (C : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a : α)
    (haC : a ∈ C) (hpa : p a) (hqa : ¬ q a)
    (heq : ∀ x ∈ C, x ≠ a → (q x ↔ p x)) :
    (C.filter q).card + 1 = (C.filter p).card := by
  have := filter_card_insert_point C q p a haC hqa hpa (fun x hx hne => (heq x hx hne).symm)
  omega

private theorem filter_card_swap_points {α : Type*} [DecidableEq α] (C : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a b : α)
    (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (hpa : p a) (hqa : ¬ q a) (hpb : ¬ p b) (hqb : q b)
    (heq : ∀ x ∈ C, x ≠ a → x ≠ b → (q x ↔ p x)) :
    (C.filter q).card = (C.filter p).card := by
  classical
  let mid : α → Prop := fun x => p x ∧ x ≠ a
  have h1 : (C.filter mid).card + 1 = (C.filter p).card :=
    filter_card_erase_point C p mid a haC hpa (by simp [mid]) (fun x _ hxa => by simp [mid, hxa])
  have h2 : (C.filter q).card = (C.filter mid).card + 1 :=
    filter_card_insert_point C mid q b hbC (by simp [mid, hpb]) hqb (fun x hx hxb => by
      by_cases hxa : x = a
      · subst hxa; simp [mid, hqa]
      · simp [mid, hxa, heq x hx hxa hxb])
  omega

private theorem filter_card_insert_two {α : Type*} [DecidableEq α] (C : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a b : α)
    (haC : a ∈ C) (hbC : b ∈ C) (hab : a ≠ b)
    (hpa : ¬ p a) (hqa : q a) (hpb : ¬ p b) (hqb : q b)
    (heq : ∀ x ∈ C, x ≠ a → x ≠ b → (q x ↔ p x)) :
    (C.filter q).card = (C.filter p).card + 2 := by
  classical
  let mid : α → Prop := fun x => p x ∨ x = a
  have h1 : (C.filter mid).card = (C.filter p).card + 1 :=
    filter_card_insert_point C p mid a haC hpa (Or.inr rfl) (fun x _ hxa => by simp [mid, hxa])
  have h2 : (C.filter q).card = (C.filter mid).card + 1 :=
    filter_card_insert_point C mid q b hbC (by simp [mid, hpb, hab.symm]) hqb (fun x hx hxb => by
      by_cases hxa : x = a
      · subst hxa; simp [mid, hqa]
      · simp [mid, hxa, heq x hx hxa hxb])
  omega

private theorem filter_card_le_add_one {α : Type*} [DecidableEq α] (C : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q] (a : α)
    (heq : ∀ x ∈ C, x ≠ a → q x → p x) :
    (C.filter q).card ≤ (C.filter p).card + 1 := by
  have hsub : C.filter q ⊆ insert a (C.filter p) := by
    intro x hx
    obtain ⟨hxC, hqx⟩ := Finset.mem_filter.mp hx
    by_cases hxa : x = a
    · subst hxa; exact Finset.mem_insert_self _ _
    · exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hxC, heq x hxC hxa hqx⟩)
  calc (C.filter q).card ≤ (insert a (C.filter p)).card := Finset.card_le_card hsub
    _ ≤ (C.filter p).card + 1 := Finset.card_insert_le _ _

private theorem filter_card_le_of_imp {α : Type*} [DecidableEq α] (C : Finset α)
    (p q : α → Prop) [DecidablePred p] [DecidablePred q]
    (himp : ∀ x ∈ C, q x → p x) :
    (C.filter q).card ≤ (C.filter p).card :=
  Finset.card_le_card (fun x hx =>
    let ⟨hxC, hqx⟩ := Finset.mem_filter.mp hx
    Finset.mem_filter.mpr ⟨hxC, himp x hxC hqx⟩)

-- Case 1: role z = 0 -> make z center, v leaf of z
private theorem improve_case1 {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {role center deg : Fin n → ℕ}
    (hf : IsStarMap G C f) (hinv : PackingInv G C f role center deg)
    {v : Fin n} (hvC : v ∈ C) (hv0 : role v = 0)
    (hrz : role (f v) = 0) :
    let z := f v
    let role' := Function.update (Function.update role z 1) v 2
    let center' := Function.update (Function.update center z z.val) v z.val
    let deg' := Function.update deg z 1
    PackingInv G C f role' center' deg' ∧
      packingRank C f role' center' < packingRank C f role center := by
  dsimp only
  set z := f v
  have hzC : z ∈ C := (hf.1 v hvC).1
  have hzv : z ≠ v := (hf.1 v hvC).2.2
  have hvz : v ≠ z := hzv.symm
  set role' := Function.update (Function.update role z 1) v 2
  set center' := Function.update (Function.update center z z.val) v z.val
  set deg' := Function.update deg z 1
  have hinv' : PackingInv G C f role' center' deg' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ hvC)
      have huz : u ≠ z := fun h => hu (h ▸ hzC)
      simp [role', Function.update_of_ne huv, Function.update_of_ne huz, hinv.outside u hu]
    · intro u
      by_cases huv : u = v
      · subst huv; simp [role']
      · by_cases huz : u = z
        · subst huz; simp [role', Function.update_of_ne hzv]
        · simp [role', Function.update_of_ne huv, Function.update_of_ne huz]; exact hinv.role_le u
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huz : u = z
        · subst huz; simp [center', Function.update_of_ne hzv]
        · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huz] at hu1 ⊢
          exact hinv.center_self u hu1
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huz : u = z
        · subst huz
          have hfilter : C.filter (fun w => role' w = 2 ∧ center' w = z.val) = {v} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hwr, hwc⟩
              by_cases hwv : w = v
              · exact hwv
              · by_cases hwz : w = z
                · subst hwz; simp [role', Function.update_of_ne hzv] at hwr
                · simp only [role', center', Function.update_of_ne hwv, Function.update_of_ne hwz] at hwr hwc
                  obtain ⟨c, _, hrc, hcw, _, _⟩ := hinv.leaf_valid w hwr
                  have hcz : c = z := Fin.ext (by omega)
                  subst hcz; omega
            · rintro rfl
              exact ⟨hvC, by simp [role'], by simp [center']⟩
          simp [deg', hfilter]
        · simp only [role', deg', Function.update_of_ne huv, Function.update_of_ne huz] at hu1 ⊢
          have hfeq : C.filter (fun w => role' w = 2 ∧ center' w = u.val) =
              C.filter (fun w => role w = 2 ∧ center w = u.val) := by
            ext w; simp only [Finset.mem_filter]
            by_cases hwv : w = v
            · subst hwv
              have hne : z.val ≠ u.val := fun h => huz (Fin.ext h).symm
              simp [role', center', hv0, hne]
            · by_cases hwz : w = z
              · subst hwz; simp [role', Function.update_of_ne hzv, hrz]
              · simp [role', center', Function.update_of_ne hwv, Function.update_of_ne hwz]
          rw [hfeq]; exact hinv.center_deg u hu1
    · intro u hu2
      by_cases huv : u = v
      · subst huv
        exact ⟨z, hzC, by simp [role', Function.update_of_ne hzv], by simp [center'], hzv, Or.inl rfl⟩
      · by_cases huz : u = z
        · subst huz; simp [role', Function.update_of_ne hzv] at hu2
        · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huz] at hu2 ⊢
          obtain ⟨c, hcC, hrc, hcu, hcne, hedge⟩ := hinv.leaf_valid u hu2
          have hcv : c ≠ v := fun h => by rw [h] at hrc; omega
          have hcz : c ≠ z := fun h => by rw [h] at hrc; omega
          exact ⟨c, hcC, by simp [role', Function.update_of_ne hcv, Function.update_of_ne hcz, hrc],
            hcu, hcne, hedge⟩
  refine ⟨hinv', ?_⟩
  have hcov : covCount C role' = covCount C role + 2 := by
    unfold covCount
    exact filter_card_insert_two C _ _ v z hvC hzC hvz
      (by simp [hv0]) (by simp [role']) (by simp [hrz]) (by simp [role', Function.update_of_ne hzv])
      (fun x _ hxv hxz => by simp [role', Function.update_of_ne hxv, Function.update_of_ne hxz])
  have hbad : badCount C f role' center' ≤ badCount C f role center := by
    unfold badCount
    apply filter_card_le_of_imp
    intro x _ ⟨hxr, hxc⟩
    by_cases hxv : x = v
    · subst hxv; simp [center', z] at hxc
    · by_cases hxz : x = z
      · subst hxz; simp [role', Function.update_of_ne hzv] at hxr
      · simp only [role', center', Function.update_of_ne hxv, Function.update_of_ne hxz] at hxr hxc
        exact ⟨hxr, hxc⟩
  have hcle : covCount C role' ≤ n := covCount_le C role'
  unfold packingRank
  omega

-- Case 2: role z = 1 and deg z < 5 -> attach v as leaf of z
private theorem improve_case2 {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {role center deg : Fin n → ℕ}
    (hf : IsStarMap G C f) (hinv : PackingInv G C f role center deg)
    {v : Fin n} (hvC : v ∈ C) (hv0 : role v = 0)
    (hrz : role (f v) = 1) (hdegz : deg (f v) < 5) :
    let z := f v
    let role' := Function.update role v 2
    let center' := Function.update center v z.val
    let deg' := Function.update deg z (deg z + 1)
    PackingInv G C f role' center' deg' ∧
      packingRank C f role' center' < packingRank C f role center := by
  dsimp only
  set z := f v
  have hzC : z ∈ C := (hf.1 v hvC).1
  have hzv : z ≠ v := (hf.1 v hvC).2.2
  have hvz : v ≠ z := hzv.symm
  set role' := Function.update role v 2
  set center' := Function.update center v z.val
  set deg' := Function.update deg z (deg z + 1)
  have hinv' : PackingInv G C f role' center' deg' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ hvC)
      simp [role', Function.update_of_ne huv, hinv.outside u hu]
    · intro u
      by_cases huv : u = v
      · subst huv; simp [role']
      · simp [role', Function.update_of_ne huv]; exact hinv.role_le u
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · simp only [role', center', Function.update_of_ne huv] at hu1 ⊢
        exact hinv.center_self u hu1
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · simp only [role', Function.update_of_ne huv] at hu1
        have hdu := hinv.center_deg u hu1
        by_cases huz : u = z
        · subst huz
          have hcard : (C.filter (fun w => role' w = 2 ∧ center' w = z.val)).card =
              (C.filter (fun w => role w = 2 ∧ center w = z.val)).card + 1 :=
            filter_card_insert_point C _ _ v hvC (by simp [hv0]) (by simp [role', center'])
              (fun w _ hwv => by simp [role', center', Function.update_of_ne hwv])
          simp only [deg', Function.update_self]
          omega
        · have hfeq : C.filter (fun w => role' w = 2 ∧ center' w = u.val) =
              C.filter (fun w => role w = 2 ∧ center w = u.val) := by
            ext w; simp only [Finset.mem_filter]
            by_cases hwv : w = v
            · subst hwv
              have hne : z.val ≠ u.val := fun h => huz (Fin.ext h).symm
              simp [role', center', hv0, hne]
            · simp [role', center', Function.update_of_ne hwv]
          simp only [deg', Function.update_of_ne huz]
          rw [hfeq]; exact hdu
    · intro u hu2
      by_cases huv : u = v
      · subst huv
        exact ⟨z, hzC, by simp [role', Function.update_of_ne hzv, hrz], by simp [center'], hzv, Or.inl rfl⟩
      · simp only [role', center', Function.update_of_ne huv] at hu2 ⊢
        obtain ⟨c, hcC, hrc, hcu, hcne, hedge⟩ := hinv.leaf_valid u hu2
        have hcv : c ≠ v := fun h => by rw [h] at hrc; omega
        exact ⟨c, hcC, by simp [role', Function.update_of_ne hcv, hrc], hcu, hcne, hedge⟩
  refine ⟨hinv', ?_⟩
  have hcov : covCount C role' = covCount C role + 1 := by
    unfold covCount
    exact filter_card_insert_point C _ _ v hvC (by simp [hv0]) (by simp [role'])
      (fun x _ hxv => by simp [role', Function.update_of_ne hxv])
  have hbad : badCount C f role' center' ≤ badCount C f role center := by
    unfold badCount
    apply filter_card_le_of_imp
    intro x _ ⟨hxr, hxc⟩
    by_cases hxv : x = v
    · subst hxv; simp [center', z] at hxc
    · simp only [role', center', Function.update_of_ne hxv] at hxr hxc
      exact ⟨hxr, hxc⟩
  have hcle : covCount C role' ≤ n := covCount_le C role'
  unfold packingRank
  omega

-- Case 3: role z = 1, deg z = 5, w is a bad leaf of z -> swap w out and v in
private theorem improve_case3 {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {role center deg : Fin n → ℕ}
    (hf : IsStarMap G C f) (hinv : PackingInv G C f role center deg)
    {v w : Fin n} (hvC : v ∈ C) (hv0 : role v = 0)
    (hrz : role (f v) = 1)
    (hwC : w ∈ C) (hwr : role w = 2) (hwc : center w = (f v).val) (hwbad : (f w).val ≠ (f v).val) :
    let z := f v
    let role' := Function.update (Function.update role w 0) v 2
    let center' := Function.update center v z.val
    PackingInv G C f role' center' deg ∧
      packingRank C f role' center' < packingRank C f role center := by
  dsimp only
  set z := f v
  have hzC : z ∈ C := (hf.1 v hvC).1
  have hzv : z ≠ v := (hf.1 v hvC).2.2
  have hwv : w ≠ v := fun h => by rw [h] at hwr; omega
  have hvw : v ≠ w := hwv.symm
  have hwz : w ≠ z := fun h => by rw [h] at hwr; omega
  have hzw : z ≠ w := hwz.symm
  set role' := Function.update (Function.update role w 0) v 2
  set center' := Function.update center v z.val
  have hinv' : PackingInv G C f role' center' deg := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ hvC)
      have huw : u ≠ w := fun h => hu (h ▸ hwC)
      simp [role', Function.update_of_ne huv, Function.update_of_ne huw, hinv.outside u hu]
    · intro u
      by_cases huv : u = v
      · subst huv; simp [role']
      · by_cases huw : u = w
        · subst huw; simp [role', Function.update_of_ne hwv]
        · simp [role', Function.update_of_ne huv, Function.update_of_ne huw]; exact hinv.role_le u
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huw : u = w
        · subst huw; simp [role', Function.update_of_ne hwv] at hu1
        · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huw] at hu1 ⊢
          exact hinv.center_self u hu1
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huw : u = w
        · subst huw; simp [role', Function.update_of_ne hwv] at hu1
        · simp only [role', Function.update_of_ne huv, Function.update_of_ne huw] at hu1
          have hdu := hinv.center_deg u hu1
          by_cases huz : u = z
          · subst huz
            have hcard : (C.filter (fun x => role' x = 2 ∧ center' x = z.val)).card =
                (C.filter (fun x => role x = 2 ∧ center x = z.val)).card :=
              filter_card_swap_points C _ _ w v hwC hvC hwv
                ⟨hwr, hwc⟩ (by simp [role', Function.update_of_ne hwv])
                (by simp [hv0]) (by simp [role', center'])
                (fun x _ hxw hxv => by simp [role', center', Function.update_of_ne hxv, Function.update_of_ne hxw])
            rw [hcard]; exact hdu
          · have hfeq : C.filter (fun x => role' x = 2 ∧ center' x = u.val) =
                C.filter (fun x => role x = 2 ∧ center x = u.val) := by
              ext x; simp only [Finset.mem_filter]
              by_cases hxv : x = v
              · subst hxv
                have hne : z.val ≠ u.val := fun h => huz (Fin.ext h).symm
                simp [role', center', hv0, hne]
              · by_cases hxw : x = w
                · subst hxw
                  have hne : z.val ≠ u.val := fun h => huz (Fin.ext h).symm
                  simp [role', Function.update_of_ne hwv, hwc, hne]
                · simp [role', center', Function.update_of_ne hxv, Function.update_of_ne hxw]
            rw [hfeq]; exact hdu
    · intro u hu2
      by_cases huv : u = v
      · subst huv
        exact ⟨z, hzC, by simp [role', Function.update_of_ne hzv, Function.update_of_ne hzw, hrz],
          by simp [center'], hzv, Or.inl rfl⟩
      · by_cases huw : u = w
        · subst huw; simp [role', Function.update_of_ne hwv] at hu2
        · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huw] at hu2 ⊢
          obtain ⟨c, hcC, hrc, hcu, hcne, hedge⟩ := hinv.leaf_valid u hu2
          have hcv : c ≠ v := fun h => by rw [h] at hrc; omega
          have hcw : c ≠ w := fun h => by rw [h] at hrc; omega
          exact ⟨c, hcC, by simp [role', Function.update_of_ne hcv, Function.update_of_ne hcw, hrc],
            hcu, hcne, hedge⟩
  refine ⟨hinv', ?_⟩
  have hcov : covCount C role' = covCount C role := by
    unfold covCount
    exact filter_card_swap_points C _ _ w v hwC hvC hwv
      (by omega) (by simp [role', Function.update_of_ne hwv])
      (by simp [hv0]) (by simp [role'])
      (fun x _ hxw hxv => by simp [role', Function.update_of_ne hxv, Function.update_of_ne hxw])
  have hbad : badCount C f role' center' + 1 = badCount C f role center := by
    unfold badCount
    exact filter_card_erase_point C _ _ w hwC ⟨hwr, by rw [hwc]; exact hwbad⟩
      (by simp [role', Function.update_of_ne hwv])
      (fun x _ hxw => by
        by_cases hxv : x = v
        · subst hxv; simp [role', center', hv0, z]
        · simp [role', center', Function.update_of_ne hxv, Function.update_of_ne hxw])
  unfold packingRank
  omega

-- Case 4a: role z = 2, c = center z, deg c = 1 -> reroot {c, z} at z and add v
private theorem improve_case4a {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {role center deg : Fin n → ℕ}
    (hf : IsStarMap G C f) (hinv : PackingInv G C f role center deg)
    {v c : Fin n} (hvC : v ∈ C) (hv0 : role v = 0)
    (hrz : role (f v) = 2) (hc : center (f v) = c.val) (hdegc : deg c = 1) :
    let z := f v
    let role' := Function.update (Function.update (Function.update role c 2) z 1) v 2
    let center' := Function.update (Function.update (Function.update center c z.val) z z.val) v z.val
    let deg' := Function.update deg z 2
    PackingInv G C f role' center' deg' ∧
      packingRank C f role' center' < packingRank C f role center := by
  dsimp only
  set z := f v
  have hzC : z ∈ C := (hf.1 v hvC).1
  have hzv : z ≠ v := (hf.1 v hvC).2.2
  obtain ⟨c', hc'C, hrc', hcz', hc'ne, hedgez⟩ := hinv.leaf_valid z hrz
  have hceq : c' = c := Fin.ext (by omega)
  subst c'
  have hcv : c ≠ v := fun h => by rw [h] at hrc'; omega
  have hcz : c ≠ z := hc'ne
  have hzc : z ≠ c := hcz.symm
  -- No vertex other than z is a leaf of c
  have huniq : ∀ w ∈ C, role w = 2 → center w = c.val → w = z := by
    intro w hwC hwr hwc
    set L := C.filter (fun x => role x = 2 ∧ center x = c.val)
    have hL1 : L.card = 1 := by
      have := (hinv.center_deg c hrc').1; dsimp only [L]; omega
    have hzL : z ∈ L := Finset.mem_filter.mpr ⟨hzC, hrz, hc⟩
    have hwL : w ∈ L := Finset.mem_filter.mpr ⟨hwC, hwr, hwc⟩
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hL1
    rw [ha, Finset.mem_singleton] at hzL hwL
    rw [hwL, hzL]
  set role' := Function.update (Function.update (Function.update role c 2) z 1) v 2
  set center' := Function.update (Function.update (Function.update center c z.val) z z.val) v z.val
  set deg' := Function.update deg z 2
  have hinv' : PackingInv G C f role' center' deg' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ hvC)
      have huz : u ≠ z := fun h => hu (h ▸ hzC)
      have huc : u ≠ c := fun h => hu (h ▸ hc'C)
      simp [role', Function.update_of_ne huv, Function.update_of_ne huz, Function.update_of_ne huc,
        hinv.outside u hu]
    · intro u
      by_cases huv : u = v
      · subst huv; simp [role']
      · by_cases huz : u = z
        · subst huz; simp [role', Function.update_of_ne hzv]
        · by_cases huc : u = c
          · subst huc; simp [role', Function.update_of_ne hcv, Function.update_of_ne hcz]
          · simp [role', Function.update_of_ne huv, Function.update_of_ne huz, Function.update_of_ne huc]
            exact hinv.role_le u
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huz : u = z
        · subst huz; simp [center', Function.update_of_ne hzv]
        · by_cases huc : u = c
          · subst huc; simp [role', Function.update_of_ne hcv, Function.update_of_ne hcz] at hu1
          · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huz,
              Function.update_of_ne huc] at hu1 ⊢
            exact hinv.center_self u hu1
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huz : u = z
        · subst huz
          have hfilter : C.filter (fun w => role' w = 2 ∧ center' w = z.val) = {v, c} := by
            ext w
            simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hwr, hwc⟩
              by_cases hwv : w = v
              · exact Or.inl hwv
              · by_cases hwz : w = z
                · subst hwz; simp [role', Function.update_of_ne hzv] at hwr
                · by_cases hwc' : w = c
                  · exact Or.inr hwc'
                  · simp only [role', center', Function.update_of_ne hwv, Function.update_of_ne hwz,
                      Function.update_of_ne hwc'] at hwr hwc
                    obtain ⟨c0, _, hrc0, hc0w, _, _⟩ := hinv.leaf_valid w hwr
                    have hc0z : c0 = z := Fin.ext (by omega)
                    subst hc0z; omega
            · rintro (rfl | rfl)
              · exact ⟨hvC, by simp [role'], by simp [center']⟩
              · exact ⟨hc'C, by simp [role', Function.update_of_ne hcv, Function.update_of_ne hcz],
                  by simp [center', Function.update_of_ne hcv, Function.update_of_ne hcz]⟩
          have hvc : v ≠ c := hcv.symm
          simp [deg', hfilter, Finset.card_pair hvc]
        · by_cases huc : u = c
          · subst huc; simp [role', Function.update_of_ne hcv, Function.update_of_ne hcz] at hu1
          · simp only [role', deg', Function.update_of_ne huv, Function.update_of_ne huz,
              Function.update_of_ne huc] at hu1 ⊢
            have hfeq : C.filter (fun w => role' w = 2 ∧ center' w = u.val) =
                C.filter (fun w => role w = 2 ∧ center w = u.val) := by
              ext w; simp only [Finset.mem_filter]
              by_cases hwv : w = v
              · subst hwv
                have hne : z.val ≠ u.val := fun h => huz (Fin.ext h).symm
                simp [role', center', hv0, hne]
              · by_cases hwz : w = z
                · subst hwz
                  have hne : c.val ≠ u.val := fun h => huc (Fin.ext h).symm
                  simp [role', Function.update_of_ne hzv, hc, hne]
                · by_cases hwc' : w = c
                  · subst hwc'
                    have hne : z.val ≠ u.val := fun h => huz (Fin.ext h).symm
                    simp [role', center', Function.update_of_ne hcv, Function.update_of_ne hcz, hrc', hne]
                  · simp [role', center', Function.update_of_ne hwv, Function.update_of_ne hwz,
                      Function.update_of_ne hwc']
            rw [hfeq]; exact hinv.center_deg u hu1
    · intro u hu2
      by_cases huv : u = v
      · subst huv
        exact ⟨z, hzC, by simp [role', Function.update_of_ne hzv], by simp [center'], hzv, Or.inl rfl⟩
      · by_cases huz : u = z
        · subst huz; simp [role', Function.update_of_ne hzv] at hu2
        · by_cases huc : u = c
          · subst huc
            exact ⟨z, hzC, by simp [role', Function.update_of_ne hzv],
              by simp [center', Function.update_of_ne hcv, Function.update_of_ne hcz],
              hzc, hedgez.symm⟩
          · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huz,
              Function.update_of_ne huc] at hu2 ⊢
            obtain ⟨c0, hc0C, hrc0, hc0u, hc0ne, hedge0⟩ := hinv.leaf_valid u hu2
            have hc0v : c0 ≠ v := fun h => by rw [h] at hrc0; omega
            have hc0z : c0 ≠ z := fun h => by rw [h] at hrc0; omega
            have hc0c : c0 ≠ c := by
              intro h; subst h
              have huC : u ∈ C := by
                by_contra hnot; have := hinv.outside u hnot; omega
              exact huz (huniq u huC hu2 hc0u)
            exact ⟨c0, hc0C,
              by simp [role', Function.update_of_ne hc0v, Function.update_of_ne hc0z,
                Function.update_of_ne hc0c, hrc0],
              hc0u, hc0ne, hedge0⟩
  refine ⟨hinv', ?_⟩
  have hcov : covCount C role' = covCount C role + 1 := by
    unfold covCount
    exact filter_card_insert_point C _ _ v hvC (by simp [hv0]) (by simp [role'])
      (fun x _ hxv => by
        by_cases hxz : x = z
        · subst hxz; simp [role', Function.update_of_ne hzv, hrz]
        · by_cases hxc : x = c
          · subst hxc; simp [role', Function.update_of_ne hcv, Function.update_of_ne hcz, hrc']
          · simp [role', Function.update_of_ne hxv, Function.update_of_ne hxz, Function.update_of_ne hxc])
  have hbad : badCount C f role' center' ≤ badCount C f role center + 1 := by
    unfold badCount
    apply filter_card_le_add_one C _ _ c
    intro x _ hxc ⟨hxr, hxc'⟩
    by_cases hxv : x = v
    · subst hxv; simp [center', z] at hxc'
    · by_cases hxz : x = z
      · subst hxz; simp [role', Function.update_of_ne hzv] at hxr
      · simp only [role', center', Function.update_of_ne hxv, Function.update_of_ne hxz,
          Function.update_of_ne hxc] at hxr hxc'
        exact ⟨hxr, hxc'⟩
  have hcle : covCount C role' ≤ n := covCount_le C role'
  unfold packingRank
  omega

-- Case 4b: role z = 2, c = center z, deg c ≥ 2 -> split z off from c and pair {z, v}
private theorem improve_case4b {n : ℕ} {G : SimpleGraph (Fin n)} {C : Finset (Fin n)}
    {f : Fin n → Fin n} {role center deg : Fin n → ℕ}
    (hf : IsStarMap G C f) (hinv : PackingInv G C f role center deg)
    {v c : Fin n} (hvC : v ∈ C) (hv0 : role v = 0)
    (hrz : role (f v) = 2) (hc : center (f v) = c.val) (hdegc : 2 ≤ deg c) :
    let z := f v
    let role' := Function.update (Function.update role z 1) v 2
    let center' := Function.update (Function.update center z z.val) v z.val
    let deg' := Function.update (Function.update deg c (deg c - 1)) z 1
    PackingInv G C f role' center' deg' ∧
      packingRank C f role' center' < packingRank C f role center := by
  dsimp only
  set z := f v
  have hzC : z ∈ C := (hf.1 v hvC).1
  have hzv : z ≠ v := (hf.1 v hvC).2.2
  obtain ⟨c', hc'C, hrc', hcz', hc'ne, _⟩ := hinv.leaf_valid z hrz
  have hceq : c' = c := Fin.ext (by omega)
  subst c'
  have hcv : c ≠ v := fun h => by rw [h] at hrc'; omega
  have hcz : c ≠ z := hc'ne
  set role' := Function.update (Function.update role z 1) v 2
  set center' := Function.update (Function.update center z z.val) v z.val
  set deg' := Function.update (Function.update deg c (deg c - 1)) z 1
  have hinv' : PackingInv G C f role' center' deg' := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro u hu
      have huv : u ≠ v := fun h => hu (h ▸ hvC)
      have huz : u ≠ z := fun h => hu (h ▸ hzC)
      simp [role', Function.update_of_ne huv, Function.update_of_ne huz, hinv.outside u hu]
    · intro u
      by_cases huv : u = v
      · subst huv; simp [role']
      · by_cases huz : u = z
        · subst huz; simp [role', Function.update_of_ne hzv]
        · simp [role', Function.update_of_ne huv, Function.update_of_ne huz]; exact hinv.role_le u
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huz : u = z
        · subst huz; simp [center', Function.update_of_ne hzv]
        · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huz] at hu1 ⊢
          exact hinv.center_self u hu1
    · intro u hu1
      by_cases huv : u = v
      · subst huv; simp [role'] at hu1
      · by_cases huz : u = z
        · subst huz
          have hfilter : C.filter (fun w => role' w = 2 ∧ center' w = z.val) = {v} := by
            ext w; simp only [Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨_, hwr, hwc⟩
              by_cases hwv : w = v
              · exact hwv
              · by_cases hwz : w = z
                · subst hwz; simp [role', Function.update_of_ne hzv] at hwr
                · simp only [role', center', Function.update_of_ne hwv, Function.update_of_ne hwz] at hwr hwc
                  obtain ⟨c0, _, hrc0, hc0w, _, _⟩ := hinv.leaf_valid w hwr
                  have hc0z : c0 = z := Fin.ext (by omega)
                  subst hc0z; omega
            · rintro rfl
              exact ⟨hvC, by simp [role'], by simp [center']⟩
          simp [deg', hfilter]
        · simp only [role', Function.update_of_ne huv, Function.update_of_ne huz] at hu1
          have hdu := hinv.center_deg u hu1
          by_cases huc : u = c
          · subst u
            have hcard : (C.filter (fun w => role' w = 2 ∧ center' w = c.val)).card + 1 =
                (C.filter (fun w => role w = 2 ∧ center w = c.val)).card :=
              filter_card_erase_point C _ _ z hzC ⟨hrz, hc⟩
                (by simp [role', Function.update_of_ne hzv])
                (fun w _ hwz => by
                  by_cases hwv : w = v
                  · subst hwv
                    have hne : z.val ≠ c.val := fun h => hcz (Fin.ext h).symm
                    simp [role', center', hv0, hne]
                  · simp [role', center', Function.update_of_ne hwv, Function.update_of_ne hwz])
            simp only [deg', Function.update_of_ne hcz, Function.update_self]
            omega
          · have hfeq : C.filter (fun w => role' w = 2 ∧ center' w = u.val) =
                C.filter (fun w => role w = 2 ∧ center w = u.val) := by
              ext w; simp only [Finset.mem_filter]
              by_cases hwv : w = v
              · subst hwv
                have hne : z.val ≠ u.val := fun h => huz (Fin.ext h).symm
                simp [role', center', hv0, hne]
              · by_cases hwz : w = z
                · subst hwz
                  have hne : c.val ≠ u.val := fun h => huc (Fin.ext h).symm
                  simp [role', Function.update_of_ne hzv, hc, hne]
                · simp [role', center', Function.update_of_ne hwv, Function.update_of_ne hwz]
            simp only [deg', Function.update_of_ne huz, Function.update_of_ne huc]
            rw [hfeq]; exact hdu
    · intro u hu2
      by_cases huv : u = v
      · subst huv
        exact ⟨z, hzC, by simp [role', Function.update_of_ne hzv], by simp [center'], hzv, Or.inl rfl⟩
      · by_cases huz : u = z
        · subst huz; simp [role', Function.update_of_ne hzv] at hu2
        · simp only [role', center', Function.update_of_ne huv, Function.update_of_ne huz] at hu2 ⊢
          obtain ⟨c0, hc0C, hrc0, hc0u, hc0ne, hedge0⟩ := hinv.leaf_valid u hu2
          have hc0v : c0 ≠ v := fun h => by rw [h] at hrc0; omega
          have hc0z : c0 ≠ z := fun h => by rw [h] at hrc0; omega
          exact ⟨c0, hc0C, by simp [role', Function.update_of_ne hc0v, Function.update_of_ne hc0z, hrc0],
            hc0u, hc0ne, hedge0⟩
  refine ⟨hinv', ?_⟩
  have hcov : covCount C role' = covCount C role + 1 := by
    unfold covCount
    exact filter_card_insert_point C _ _ v hvC (by simp [hv0]) (by simp [role'])
      (fun x _ hxv => by
        by_cases hxz : x = z
        · subst hxz; simp [role', Function.update_of_ne hzv, hrz]
        · simp [role', Function.update_of_ne hxv, Function.update_of_ne hxz])
  have hbad : badCount C f role' center' ≤ badCount C f role center := by
    unfold badCount
    apply filter_card_le_of_imp
    intro x _ ⟨hxr, hxc⟩
    by_cases hxv : x = v
    · subst hxv; simp [center', z] at hxc
    · by_cases hxz : x = z
      · subst hxz; simp [role', Function.update_of_ne hzv] at hxr
      · simp only [role', center', Function.update_of_ne hxv, Function.update_of_ne hxz] at hxr hxc
        exact ⟨hxr, hxc⟩
  have hcle : covCount C role' ≤ n := covCount_le C role'
  unfold packingRank
  omega

/-! ## Layer D: Concrete RAM Program & Correctness Proof for `lemma_7` -/

-- Fixed scratch registers (all < 26)
local notation "rN"          => (0 : ℕ)
local notation "rZ"          => (1 : ℕ)
local notation "rOne"        => (2 : ℕ)
local notation "rOff"        => (3 : ℕ)
local notation "rBaseC"      => (4 : ℕ)
local notation "rBaseF"      => (5 : ℕ)
local notation "rBaseRole"   => (6 : ℕ)
local notation "rBaseCenter" => (7 : ℕ)
local notation "rBaseDeg"    => (8 : ℕ)
local notation "rLoop"       => (9 : ℕ)
local notation "rI"          => (10 : ℕ)
local notation "rRem"        => (11 : ℕ)
local notation "rFound"      => (12 : ℕ)
local notation "rV"          => (13 : ℕ)
local notation "rZVert"      => (14 : ℕ)
local notation "rPtr"        => (15 : ℕ)
local notation "rVal"        => (16 : ℕ)
local notation "rTmp"        => (17 : ℕ)
local notation "rTmp2"       => (18 : ℕ)
local notation "rRoleZ"      => (19 : ℕ)
local notation "rDegZ"       => (20 : ℕ)
local notation "rC"          => (21 : ℕ)
local notation "rDegC"       => (22 : ℕ)
local notation "rW"          => (23 : ℕ)
local notation "rFive"       => (24 : ℕ)
local notation "rTwo"        => (25 : ℕ)

-- Helper combinator for sequencing a list of statements
private def seqList : List Stmt → Stmt
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (seqList ss)

-- Small-n copy (1 ≤ n ≤ 6): copies mem[3..49] to mem[103..149] using scratch regs 50..54, then sets rOff := 100
private def smallCopyStmt : Stmt :=
  seqList [
    .op (.const 50 3),
    .op (.const 51 103),
    .op (.const 52 47),
    .op (.const 53 1),
    .whileNZ 52 (seqList [
      .op (.load 54 50),
      .op (.store 51 54),
      .op (.add 50 50 53),
      .op (.add 51 51 53),
      .op (.sub 52 52 53)
    ]),
    .op (.const rOff 100)
  ]

-- Bootstrap: if n ≤ 6 run smallCopyStmt, else set rOff := 0
private def bootstrapStmt : Stmt :=
  seqList [
    .op (.const 2 6),
    .op (.sub 2 0 2),
    .ifz 2 smallCopyStmt (.op (.const rOff 0))
  ]

-- Compute array bases: baseC = rOff + 2 + n*n, baseF = baseC + n, baseRole, baseCenter, baseDeg
private def initBasesStmt : Stmt :=
  seqList [
    .op (.const rOne 1),
    .op (.const rTwo 2),
    .op (.const rFive 5),
    .op (.add rBaseC rOff rTwo),
    .op (.add rRem rN rZ),
    .whileNZ rRem (seqList [
      .op (.add rBaseC rBaseC rN),
      .op (.sub rRem rRem rOne)
    ]),
    .op (.add rBaseF rBaseC rN),
    .op (.add rBaseRole rBaseF rN),
    .op (.add rBaseCenter rBaseRole rN),
    .op (.add rBaseDeg rBaseCenter rN)
  ]

private def findUncoveredCheckStmt : Stmt :=
  .ifz rFound (seqList [
    .op (.add rPtr rBaseC rI),
    .op (.load rVal rPtr),
    .ifz rVal .nop (seqList [
      .op (.add rPtr rBaseRole rI),
      .op (.load rVal rPtr),
      .ifz rVal (seqList [
        .op (.const rFound 1),
        .op (.add rV rI rZ)
      ]) .nop
    ])
  ]) .nop

-- Scan for an uncovered vertex v ∈ C with role[v] = 0
private def findUncoveredStmt : Stmt :=
  seqList [
    .op (.const rFound 0),
    .op (.const rI 0),
    .op (.add rRem rN rZ),
    .whileNZ rRem (seqList [
      findUncoveredCheckStmt,
      .op (.add rI rI rOne),
      .op (.sub rRem rRem rOne)
    ])
  ]

private def findBadLeafCheckStmt : Stmt :=
  .ifz rFound (seqList [
    .op (.add rPtr rBaseRole rI),
    .op (.load rVal rPtr),
    .op (.sub rTmp rVal rOne),
    .ifz rTmp .nop (seqList [
      .op (.add rPtr rBaseCenter rI),
      .op (.load rVal rPtr),
      .op (.sub rTmp rVal rZVert),
      .op (.sub rTmp2 rZVert rVal),
      .op (.add rTmp rTmp rTmp2),
      .ifz rTmp (seqList [
        .op (.add rPtr rBaseF rI),
        .op (.load rVal rPtr),
        .op (.sub rTmp rVal rZVert),
        .op (.sub rTmp2 rZVert rVal),
        .op (.add rTmp rTmp rTmp2),
        .ifz rTmp .nop (seqList [
          .op (.const rFound 1),
          .op (.add rW rI rZ)
        ])
      ]) .nop
    ])
  ]) .nop

-- Scan for a bad leaf w with role[w] = 2, center[w] = z, f[w] ≠ z
private def findBadLeafStmt : Stmt :=
  seqList [
    .op (.const rFound 0),
    .op (.const rI 0),
    .op (.add rRem rN rZ),
    .whileNZ rRem (seqList [
      findBadLeafCheckStmt,
      .op (.add rI rI rOne),
      .op (.sub rRem rRem rOne)
    ])
  ]

-- Case 1 update
private def case1Stmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseRole rZVert),   .op (.store rPtr rOne),
    .op (.add rPtr rBaseCenter rZVert), .op (.store rPtr rZVert),
    .op (.add rPtr rBaseDeg rZVert),    .op (.store rPtr rOne),
    .op (.add rPtr rBaseRole rV),       .op (.store rPtr rTwo),
    .op (.add rPtr rBaseCenter rV),     .op (.store rPtr rZVert)
  ]

-- Case 2 update (deg[z] < 5)
private def case2Stmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseRole rV),       .op (.store rPtr rTwo),
    .op (.add rPtr rBaseCenter rV),     .op (.store rPtr rZVert),
    .op (.add rDegZ rDegZ rOne),
    .op (.add rPtr rBaseDeg rZVert),    .op (.store rPtr rDegZ)
  ]

-- Case 3 update (deg[z] = 5): find bad leaf w, swap w out and v in
private def case3Stmt : Stmt :=
  seqList [
    findBadLeafStmt,
    .op (.add rPtr rBaseRole rW),       .op (.store rPtr rZ),
    .op (.add rPtr rBaseRole rV),       .op (.store rPtr rTwo),
    .op (.add rPtr rBaseCenter rV),     .op (.store rPtr rZVert)
  ]

-- Case 4a update (deg[c] = 1)
private def case4aStmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseRole rC),       .op (.store rPtr rTwo),
    .op (.add rPtr rBaseCenter rC),     .op (.store rPtr rZVert),
    .op (.add rPtr rBaseRole rZVert),   .op (.store rPtr rOne),
    .op (.add rPtr rBaseCenter rZVert), .op (.store rPtr rZVert),
    .op (.add rPtr rBaseDeg rZVert),    .op (.store rPtr rTwo),
    .op (.add rPtr rBaseRole rV),       .op (.store rPtr rTwo),
    .op (.add rPtr rBaseCenter rV),     .op (.store rPtr rZVert)
  ]

-- Case 4b update (deg[c] ≥ 2, rTmp holds deg[c] - 1)
private def case4bStmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseDeg rC),        .op (.store rPtr rTmp),
    .op (.add rPtr rBaseRole rZVert),   .op (.store rPtr rOne),
    .op (.add rPtr rBaseCenter rZVert), .op (.store rPtr rZVert),
    .op (.add rPtr rBaseDeg rZVert),    .op (.store rPtr rOne),
    .op (.add rPtr rBaseRole rV),       .op (.store rPtr rTwo),
    .op (.add rPtr rBaseCenter rV),     .op (.store rPtr rZVert)
  ]

-- Dispatch on role[z]
private def improveStmt : Stmt :=
  seqList [
    .op (.add rPtr rBaseF rV),
    .op (.load rZVert rPtr),
    .op (.add rPtr rBaseRole rZVert),
    .op (.load rRoleZ rPtr),
    .ifz rRoleZ case1Stmt (seqList [
      .op (.sub rTmp rRoleZ rOne),
      .ifz rTmp (seqList [
        .op (.add rPtr rBaseDeg rZVert),
        .op (.load rDegZ rPtr),
        .op (.sub rTmp rFive rDegZ),
        .ifz rTmp case3Stmt case2Stmt
      ]) (seqList [
        .op (.add rPtr rBaseCenter rZVert),
        .op (.load rC rPtr),
        .op (.add rPtr rBaseDeg rC),
        .op (.load rDegC rPtr),
        .op (.sub rTmp rDegC rOne),
        .ifz rTmp case4aStmt case4bStmt
      ])
    ])
  ]

-- Main loop
private def mainLoopStmt : Stmt :=
  seqList [
    .op (.const rLoop 1),
    .whileNZ rLoop (seqList [
      findUncoveredStmt,
      .ifz rFound (.op (.const rLoop 0)) improveStmt
    ])
  ]

-- Unrolled copy down: for k = m down to 2, mem[k] := mem[mem[1]]; mem[1] := mem[1] - mem[0]
private def copyDownStmt : ℕ → Stmt
  | 0 => .nop
  | 1 => .nop
  | k + 2 =>
    seqList [
      .op (.load (k + 2) 1),
      .op (.sub 1 1 0),
      copyDownStmt (k + 1)
    ]

-- Copy output: mem[0..n-1] := mem[baseCenter..baseCenter+n-1]
private def copyOutputStmt : Stmt :=
  seqList [
    .op (.const rI 26),
    .op (.sub rRem rN rI),
    .whileNZ rRem (seqList [
      .op (.add rPtr rBaseCenter rI),
      .op (.load rVal rPtr),
      .op (.store rI rVal),
      .op (.add rI rI rOne),
      .op (.sub rRem rRem rOne)
    ]),
    .op (.const rTmp 25),
    .op (.add 1 rBaseCenter rTmp),
    .op (.const 0 1),
    copyDownStmt 25,
    .op (.sub 0 1 0),
    .op (.load 0 0),
    .op (.load 1 1)
  ]

-- Complete body for n ≥ 1
private def bodyStmt : Stmt :=
  seqList [
    bootstrapStmt,
    initBasesStmt,
    mainLoopStmt,
    copyOutputStmt
  ]

private def lemma7Prog : List Instr :=
  [.jz rN (1 + (bodyStmt.compile rZ 1).length)] ++ bodyStmt.compile rZ 1 ++ [.halt]

/-! ### Input Memory Lemmas -/

private noncomputable def lemma7Input {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) : List ℕ :=
  encodeGraph G ++ indicator C ++ tabulate (fun v => (f v : ℕ))

private theorem encodeGraph_len {n : ℕ} (G : SimpleGraph (Fin n)) :
    (encodeGraph G).length = 2 + n * n := by
  classical
  simp [encodeGraph, List.length_flatMap, List.map_const', List.sum_replicate]
  omega

private theorem indicator_len {n : ℕ} (C : Finset (Fin n)) :
    (indicator C).length = n := by
  simp [indicator]

private theorem tabulate_len {n : ℕ} (g : Fin n → ℕ) :
    (tabulate g).length = n := by
  simp [tabulate]

private theorem lemma7Input_len {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) :
    (lemma7Input G C f).length = 2 + n * n + 2 * n := by
  simp only [lemma7Input, List.length_append, encodeGraph_len, indicator_len, tabulate_len]
  omega

private theorem lemma7Input_get0 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) :
    inputMem (lemma7Input G C f) 0 = n := by
  classical
  simp [inputMem, lemma7Input, encodeGraph]

private theorem lemma7Input_get1 {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) :
    inputMem (lemma7Input G C f) 1 = 0 := by
  classical
  simp [inputMem, lemma7Input, encodeGraph]

private theorem lemma7Input_getC {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (v : Fin n) :
    inputMem (lemma7Input G C f) (2 + n * n + v.val) = if v ∈ C then 1 else 0 := by
  have hlt : 2 + n * n + v.val < (lemma7Input G C f).length := by
    rw [lemma7Input_len]; omega
  rw [inputMem, List.getD_eq_getElem _ _ hlt]
  simp only [lemma7Input]
  have hlt1 : 2 + n * n + v.val < (encodeGraph G ++ indicator C).length := by
    rw [List.length_append, encodeGraph_len, indicator_len]; omega
  rw [List.getElem_append_left hlt1]
  have hge : (encodeGraph G).length ≤ 2 + n * n + v.val := by
    rw [encodeGraph_len]; omega
  rw [List.getElem_append_right hge]
  simp [encodeGraph_len, indicator]

private theorem lemma7Input_getF {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (v : Fin n) :
    inputMem (lemma7Input G C f) (2 + n * n + n + v.val) = (f v).val := by
  have hlt : 2 + n * n + n + v.val < (lemma7Input G C f).length := by
    rw [lemma7Input_len]; omega
  rw [inputMem, List.getD_eq_getElem _ _ hlt]
  simp only [lemma7Input]
  have hge : (encodeGraph G ++ indicator C).length ≤ 2 + n * n + n + v.val := by
    rw [List.length_append, encodeGraph_len, indicator_len]; omega
  rw [List.getElem_append_right hge]
  simp only [tabulate, List.getElem_map, List.getElem_finRange]
  exact congrArg (fun x => (f x).val)
    (Fin.ext (by simp only [Fin.val_cast, List.length_append, encodeGraph_len, indicator_len]; omega))

private theorem lemma7Input_get_ge {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) {a : ℕ} (ha : 2 + n * n + 2 * n ≤ a) :
    inputMem (lemma7Input G C f) a = 0 := by
  rw [inputMem, List.getD_eq_default]
  rw [lemma7Input_len]; omega

private theorem lemma7Input_le_n {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (a : ℕ) :
    inputMem (lemma7Input G C f) a ≤ n := by
  by_cases ha : a < (lemma7Input G C f).length
  · rw [inputMem, List.getD_eq_getElem _ _ ha]
    have hmem : (lemma7Input G C f)[a] ∈ lemma7Input G C f := List.getElem_mem ha
    generalize (lemma7Input G C f)[a] = x at hmem ⊢
    simp only [lemma7Input, List.mem_append] at hmem
    rcases hmem with (hG | hC) | hF
    · classical
      simp only [encodeGraph, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
        List.mem_flatMap, List.mem_map, List.mem_finRange, true_and] at hG
      rcases hG with (h | h) | ⟨i, j, h⟩
      · subst h; exact le_refl _
      · subst h; exact Nat.zero_le n
      · subst h; split_ifs <;> have := i.isLt <;> omega
    · simp only [indicator, List.mem_map, List.mem_finRange, true_and] at hC
      obtain ⟨i, hi⟩ := hC
      subst hi; split_ifs <;> have := i.isLt <;> omega
    · simp only [tabulate, List.mem_map, List.mem_finRange, true_and] at hF
      obtain ⟨i, hi⟩ := hF
      subst hi; exact Nat.le_of_lt (f i).isLt
  · rw [inputMem, List.getD_eq_default _ _ (Nat.le_of_not_lt ha)]
    exact Nat.zero_le n

/-! ### Machine Invariant and Modular Execution Proofs -/

private def memRole (baseC n : ℕ) (mem : ℕ → ℕ) : Fin n → ℕ :=
  fun u => mem (baseC + 2 * n + u.val)

private def memCenter (baseC n : ℕ) (mem : ℕ → ℕ) : Fin n → ℕ :=
  fun u => mem (baseC + 3 * n + u.val)

private def memDeg (baseC n : ℕ) (mem : ℕ → ℕ) : Fin n → ℕ :=
  fun u => mem (baseC + 4 * n + u.val)

private structure MachineInv (n baseC : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (mem : ℕ → ℕ) : Prop where
  hn : 1 ≤ n
  hbase_lo : 51 ≤ baseC
  hbase_ge : 2 + n * n ≤ baseC
  reg_N : mem rN = n
  reg_Z : mem rZ = 0
  reg_One : mem rOne = 1
  reg_Two : mem rTwo = 2
  reg_Five : mem rFive = 5
  reg_BaseC : mem rBaseC = baseC
  reg_BaseF : mem rBaseF = baseC + n
  reg_BaseRole : mem rBaseRole = baseC + 2 * n
  reg_BaseCenter : mem rBaseCenter = baseC + 3 * n
  reg_BaseDeg : mem rBaseDeg = baseC + 4 * n
  arr_C : ∀ v : Fin n, mem (baseC + v.val) = if v ∈ C then 1 else 0
  arr_F : ∀ v : Fin n, mem (baseC + n + v.val) = (f v).val
  packing : PackingInv G C f (memRole baseC n mem) (memCenter baseC n mem) (memDeg baseC n mem)

private theorem machineInv_update_scratch {n baseC : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} {f : Fin n → Fin n} {mem : ℕ → ℕ}
    (h : MachineInv n baseC G C f mem) {r val : ℕ}
    (hr : r ∈ [rLoop, rI, rRem, rFound, rV, rZVert, rPtr, rVal, rTmp, rTmp2, rRoleZ, rDegZ, rC, rDegC, rW]) :
    MachineInv n baseC G C f (Function.update mem r val) := by
  have hr_range : 9 ≤ r ∧ r ≤ 23 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have hlo := h.hbase_lo
  have hkeep : ∀ a, a < 9 ∨ 24 ≤ a → Function.update mem r val a = mem a := fun a ha =>
    Function.update_of_ne (by omega : a ≠ r) val mem
  have hrole : memRole baseC n (Function.update mem r val) = memRole baseC n mem := by
    funext u; exact hkeep _ (Or.inr (by omega))
  have hcent : memCenter baseC n (Function.update mem r val) = memCenter baseC n mem := by
    funext u; exact hkeep _ (Or.inr (by omega))
  have hdeg : memDeg baseC n (Function.update mem r val) = memDeg baseC n mem := by
    funext u; exact hkeep _ (Or.inr (by omega))
  refine ⟨h.hn, h.hbase_lo, h.hbase_ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_N
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_Z
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_One
  · rw [hkeep _ (Or.inr (by omega))]; exact h.reg_Two
  · rw [hkeep _ (Or.inr (by omega))]; exact h.reg_Five
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_BaseC
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_BaseF
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_BaseRole
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_BaseCenter
  · rw [hkeep _ (Or.inl (by omega))]; exact h.reg_BaseDeg
  · intro v; rw [hkeep _ (Or.inr (by omega))]; exact h.arr_C v
  · intro v; rw [hkeep _ (Or.inr (by omega))]; exact h.arr_F v
  · rw [hrole, hcent, hdeg]; exact h.packing

-- Helper: seqList code extraction
private theorem exec_seqList_cons {P : List Instr} {rz base : ℕ} {s : Stmt} {ss : List Stmt}
    {m₁ m₂ m₃ : ℕ → ℕ} {t₁ t₂ : ℕ}
    (hne : ss ≠ [])
    (h₁ : Exec P rz base s m₁ m₂ t₁)
    (h₂ : Exec P rz (base + s.len) (seqList ss) m₂ m₃ t₂) :
    Exec P rz base (seqList (s :: ss)) m₁ m₃ (t₁ + t₂) := by
  cases ss with
  | nil => exact absurd rfl hne
  | cons s' ss' => exact exec_seq h₁ h₂

/-! #### 1. Bootstrap & Base Initialization -/

private theorem exec_smallCopy {P : List Instr} {base : ℕ}
    (hc : HasCodeAt P base (smallCopyStmt.compile rZ base))
    {m : ℕ → ℕ} (hz : m rZ = 0) :
    ∃ m' t, Exec P rZ base smallCopyStmt m m' t ∧ t ≤ 400 ∧
      m' rN = m rN ∧ m' rZ = 0 ∧ m' rOff = 100 ∧
      (∀ k, 3 ≤ k → k < 50 → m' (100 + k) = m k) ∧
      (∀ a, 150 ≤ a → m' a = m a) := by
  -- Extract HasCodeAt for each instruction in smallCopyStmt
  unfold smallCopyStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
  have hc2 := hasCodeAt_seq_left hcr1; have hcr2 := hasCodeAt_seq_right hcr1
  have hc3 := hasCodeAt_seq_left hcr2; have hcr3 := hasCodeAt_seq_right hcr2
  have hc4 := hasCodeAt_seq_left hcr3; have hcr4 := hasCodeAt_seq_right hcr3
  have hc5 := hasCodeAt_seq_left hcr4; have hc6 := hasCodeAt_seq_right hcr4
  -- Execute first 4 consts
  have e1 := exec_const hc1 m
  set m1 := Function.update m 50 3
  have e2 := exec_const hc2 m1
  set m2 := Function.update m1 51 103
  have e3 := exec_const hc3 m2
  set m3 := Function.update m2 52 47
  have e4 := exec_const hc4 m3
  set m4 := Function.update m3 53 1
  -- Loop invariant for copying mem[3..49] to mem[103..149]
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    st rN = m rN ∧ st rZ = 0 ∧ st 53 = 1 ∧
    st 52 ≤ 47 ∧ st 50 = 50 - st 52 ∧ st 51 = 150 - st 52 ∧
    (∀ k, 3 ≤ k → k < 50 → st k = m k) ∧
    (∀ k, 3 ≤ k → k < 50 - st 52 → st (100 + k) = m k) ∧
    (∀ a, 150 ≤ a → st a = m a)
  have hInv4 : Inv m4 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [m4, m3, m2, m1]
    · simp [m4, m3, m2, m1, hz]
    · simp [m4]
    · simp [m4, m3]
    · simp [m4, m3, m2, m1]
    · simp [m4, m3, m2, m1]
    · intro k hk1 hk2
      simp only [m4, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    · intro k hk1 hk2; simp [m4, m3] at hk2; omega
    · intro a ha
      simp only [m4, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  obtain ⟨m5, tw, ew, htw, hInv5, hm5_52⟩ :=
    exec_whileNZ hc5 Inv (fun st => st 52) 5 (by
      intro st hst hnz
      obtain ⟨hN, hZ, h53, h52le, h50, h51, hsrc, hdst, hhi⟩ := hst
      have hbc := hasCodeAt_while_body hc5
      have hb1 := hasCodeAt_seq_left hbc; have hbr1 := hasCodeAt_seq_right hbc
      have hb2 := hasCodeAt_seq_left hbr1; have hbr2 := hasCodeAt_seq_right hbr1
      have hb3 := hasCodeAt_seq_left hbr2; have hbr3 := hasCodeAt_seq_right hbr2
      have hb4 := hasCodeAt_seq_left hbr3; have hb5 := hasCodeAt_seq_right hbr3
      have s1 := exec_load hb1 st
      set a1 := Function.update st 54 (st (st 50))
      have s2 := exec_store hb2 a1
      set a2 := Function.update a1 (a1 51) (a1 54)
      have s3 := exec_add hb3 a2
      set a3 := Function.update a2 50 (a2 50 + a2 53)
      have s4 := exec_add hb4 a3
      set a4 := Function.update a3 51 (a3 51 + a3 53)
      have s5 := exec_sub hb5 a4
      set a5 := Function.update a4 52 (a4 52 - a4 53)
      have hval50 : 3 ≤ st 50 ∧ st 50 < 50 := by omega
      have hval51 : 103 ≤ st 51 ∧ st 51 < 150 := by omega
      have ha1_51 : a1 51 = st 51 := by simp [a1]
      have ha1_54 : a1 54 = m (st 50) := by
        simp [a1, hsrc (st 50) hval50.1 hval50.2]
      have hkeep_low : ∀ x, x < 50 → a5 x = st x := by
        intro x hx
        simp only [a5, a4, a3, a2, a1, ha1_51]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)]
      have ha2_53 : a2 53 = 1 := by
        simp only [a2, a1, ha1_51]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h53]
      have ha2_50 : a2 50 = st 50 := by
        simp only [a2, a1, ha1_51]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have ha2_51 : a2 51 = st 51 := by
        simp only [a2, a1, ha1_51]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      have ha2_52 : a2 52 = st 52 := by
        simp only [a2, a1, ha1_51]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
      refine ⟨a5, 1 + (1 + (1 + (1 + 1))),
        exec_seq s1 (exec_seq s2 (exec_seq s3 (exec_seq s4 s5))), by omega,
        ?_, ?_, ?_⟩
      · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · rw [hkeep_low rN (by omega), hN]
        · rw [hkeep_low rZ (by omega), hZ]
        · simp [a5, a4, a3, ha2_53]
        · simp [a5, a4, a3, ha2_52, ha2_53]; omega
        · simp [a5, a4, a3, ha2_50, ha2_52, ha2_53]; omega
        · simp [a5, a4, a3, ha2_51, ha2_52, ha2_53]; omega
        · intro k hk1 hk2; rw [hkeep_low k hk2]; exact hsrc k hk1 hk2
        · intro k hk1 hk2
          have ha5_52 : a5 52 = st 52 - 1 := by simp [a5, a4, a3, ha2_52, ha2_53]
          rw [ha5_52] at hk2
          have hpos : 100 + k ≠ 52 ∧ 100 + k ≠ 51 ∧ 100 + k ≠ 50 ∧ 100 + k ≠ 54 := by omega
          simp only [a5, a4, a3, a2, a1, ha1_51, ha1_54,
            Function.update_of_ne hpos.1, Function.update_of_ne hpos.2.1,
            Function.update_of_ne hpos.2.2.1]
          by_cases hkeq : k = st 50
          · have haddr : 100 + k = st 51 := by omega
            rw [haddr, Function.update_self, hkeq]
          · have haddr : 100 + k ≠ st 51 := by omega
            rw [Function.update_of_ne haddr, Function.update_of_ne hpos.2.2.2]
            exact hdst k hk1 (by omega)
        · intro a ha
          simp only [a5, a4, a3, a2, a1, ha1_51]
          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
              Function.update_of_ne (by omega)]
          exact hhi a ha
      · rw [hkeep_low rZ (by omega), hZ]
      · simp [a5, a4, a3, ha2_52, ha2_53]; omega) 47 m4 hInv4 (by simp [m4, m3])
  have e6 := exec_const hc6 m5
  set m6 := Function.update m5 rOff 100
  obtain ⟨hN, hZ, _, _, _, _, _, hdst, hhi⟩ := hInv5
  refine ⟨m6, 1 + (1 + (1 + (1 + (tw + 1)))),
    exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq ew e6)))),
    by omega, ?_, ?_, ?_, ?_, ?_⟩
  · simp [m6, hN]
  · simp [m6, hZ]
  · simp [m6]
  · intro k hk1 hk2
    simp only [m6, Function.update_of_ne (by omega : 100 + k ≠ rOff)]
    exact hdst k hk1 (by omega)
  · intro a ha
    simp only [m6, Function.update_of_ne (by omega : a ≠ rOff)]
    exact hhi a ha

private theorem exec_bootstrap {P : List Instr} {base n : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hn : 1 ≤ n)
    (hc : HasCodeAt P base (bootstrapStmt.compile rZ base)) :
    let m0 := inputMem (lemma7Input G C f)
    ∃ m' t off, Exec P rZ base bootstrapStmt m0 m' t ∧ t ≤ 410 ∧
      m' rN = n ∧ m' rZ = 0 ∧ m' rOff = off ∧
      51 ≤ off + 2 + n * n ∧
      (∀ v : Fin n, m' (off + 2 + n * n + v.val) = if v ∈ C then 1 else 0) ∧
      (∀ v : Fin n, m' (off + 2 + n * n + n + v.val) = (f v).val) ∧
      (∀ a, off + 2 + n * n + 2 * n ≤ a → m' a = 0) := by
  intro m0
  unfold bootstrapStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
  have hc2 := hasCodeAt_seq_left hcr1; have hc3 := hasCodeAt_seq_right hcr1
  have e1 := exec_const hc1 m0
  set m1 := Function.update m0 2 6
  have e2 := exec_sub hc2 m1
  set m2 := Function.update m1 2 (m1 0 - m1 2)
  have hm0_0 : m0 0 = n := lemma7Input_get0 G C f
  have hm0_1 : m0 1 = 0 := lemma7Input_get1 G C f
  have hm2_2 : m2 2 = n - 6 := by simp [m2, m1, hm0_0]
  have hm2_0 : m2 0 = n := by simp [m2, m1, hm0_0]
  have hm2_1 : m2 1 = 0 := by simp [m2, m1, hm0_1]
  have hm2_ge3 : ∀ a, 3 ≤ a → m2 a = m0 a := fun a ha => by
    simp only [m2, m1, Function.update_of_ne (by omega : a ≠ 2)]
  by_cases hle6 : n ≤ 6
  · have h2z : m2 2 = 0 := by omega
    obtain ⟨m3, ts, es, hts, hN, hZ, hOff, hcopy, hhi⟩ :=
      exec_smallCopy (hasCodeAt_ifz_then hc3) hm2_1
    have e3 := exec_ifz_zero hc3 h2z es
    have hnn_lo : 1 ≤ n * n := by nlinarith
    have hnn_hi : n * n ≤ 36 := by nlinarith
    refine ⟨m3, 1 + (1 + (1 + ts)), 100, exec_seq e1 (exec_seq e2 e3), by omega,
      by rw [hN, hm2_0], hZ, hOff, by omega, ?_, ?_, ?_⟩
    · intro v
      have hv := v.isLt
      have hidx : 3 ≤ 2 + n * n + v.val ∧ 2 + n * n + v.val < 50 := by omega
      have haddr : 100 + 2 + n * n + v.val = 100 + (2 + n * n + v.val) := by omega
      rw [haddr, hcopy _ hidx.1 hidx.2, hm2_ge3 _ hidx.1]
      exact lemma7Input_getC G C f v
    · intro v
      have hv := v.isLt
      have hidx : 3 ≤ 2 + n * n + n + v.val ∧ 2 + n * n + n + v.val < 50 := by omega
      have haddr : 100 + 2 + n * n + n + v.val = 100 + (2 + n * n + n + v.val) := by omega
      rw [haddr, hcopy _ hidx.1 hidx.2, hm2_ge3 _ hidx.1]
      exact lemma7Input_getF G C f v
    · intro a ha
      by_cases ha150 : 150 ≤ a
      · rw [hhi a ha150, hm2_ge3 a (by omega)]
        exact lemma7Input_get_ge G C f (by omega)
      · have hk1 : 3 ≤ a - 100 := by omega
        have hk2 : a - 100 < 50 := by omega
        have heq : a = 100 + (a - 100) := by omega
        rw [heq, hcopy _ hk1 hk2, hm2_ge3 _ hk1]
        exact lemma7Input_get_ge G C f (by omega)
  · have h2nz : m2 2 ≠ 0 := by omega
    have ee := exec_const (hasCodeAt_ifz_else hc3) m2
    set m3 := Function.update m2 rOff 0
    have hm3_Z : m3 rZ = 0 := by simp [m3, hm2_1]
    have e3 := exec_ifz_nz hc3 h2nz ee hm3_Z
    have hnn : 51 ≤ 0 + 2 + n * n := by nlinarith
    refine ⟨m3, 1 + (1 + (1 + 1 + 1)), 0, exec_seq e1 (exec_seq e2 e3), by omega,
      by simp [m3, hm2_0], hm3_Z, by simp [m3], hnn, ?_, ?_, ?_⟩
    · intro v
      have hge : 51 ≤ 0 + 2 + n * n + v.val := by omega
      simp only [m3, Function.update_of_ne (by omega : 0 + 2 + n * n + v.val ≠ rOff)]
      rw [hm2_ge3 _ (by omega)]
      simpa using lemma7Input_getC G C f v
    · intro v
      have hge : 51 ≤ 0 + 2 + n * n + n + v.val := by omega
      simp only [m3, Function.update_of_ne (by omega : 0 + 2 + n * n + n + v.val ≠ rOff)]
      rw [hm2_ge3 _ (by omega)]
      simpa using lemma7Input_getF G C f v
    · intro a ha
      have hge : 51 ≤ a := by omega
      simp only [m3, Function.update_of_ne (by omega : a ≠ rOff)]
      rw [hm2_ge3 _ (by omega)]
      exact lemma7Input_get_ge G C f (by omega)

private theorem exec_initBases {P : List Instr} {base n off : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hn : 1 ≤ n)
    (hc : HasCodeAt P base (initBasesStmt.compile rZ base))
    {m : ℕ → ℕ}
    (hN : m rN = n) (hZ : m rZ = 0) (hOff : m rOff = off)
    (hlo : 51 ≤ off + 2 + n * n)
    (hC : ∀ v : Fin n, m (off + 2 + n * n + v.val) = if v ∈ C then 1 else 0)
    (hF : ∀ v : Fin n, m (off + 2 + n * n + n + v.val) = (f v).val)
    (hZero : ∀ a, off + 2 + n * n + 2 * n ≤ a → m a = 0) :
    let baseC := off + 2 + n * n
    ∃ m' t, Exec P rZ base initBasesStmt m m' t ∧ t ≤ 4 * n + 20 ∧
      MachineInv n baseC G C f m' ∧
      packingRank C f (memRole baseC n m') (memCenter baseC n m') = 2 * n := by
  intro baseC
  unfold initBasesStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
  have hc2 := hasCodeAt_seq_left hcr1; have hcr2 := hasCodeAt_seq_right hcr1
  have hc3 := hasCodeAt_seq_left hcr2; have hcr3 := hasCodeAt_seq_right hcr2
  have hc4 := hasCodeAt_seq_left hcr3; have hcr4 := hasCodeAt_seq_right hcr3
  have hc5 := hasCodeAt_seq_left hcr4; have hcr5 := hasCodeAt_seq_right hcr4
  have hc6 := hasCodeAt_seq_left hcr5; have hcr6 := hasCodeAt_seq_right hcr5
  have hc7 := hasCodeAt_seq_left hcr6; have hcr7 := hasCodeAt_seq_right hcr6
  have hc8 := hasCodeAt_seq_left hcr7; have hcr8 := hasCodeAt_seq_right hcr7
  have hc9 := hasCodeAt_seq_left hcr8; have hc10 := hasCodeAt_seq_right hcr8
  have e1 := exec_const hc1 m; set m1 := Function.update m rOne 1
  have e2 := exec_const hc2 m1; set m2 := Function.update m1 rTwo 2
  have e3 := exec_const hc3 m2; set m3 := Function.update m2 rFive 5
  have e4 := exec_add hc4 m3; set m4 := Function.update m3 rBaseC (m3 rOff + m3 rTwo)
  have e5 := exec_add hc5 m4; set m5 := Function.update m4 rRem (m4 rN + m4 rZ)
  -- While loop invariant for computing off + 2 + n * n
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    st rN = n ∧ st rZ = 0 ∧ st rOne = 1 ∧ st rTwo = 2 ∧ st rFive = 5 ∧
    st rRem ≤ n ∧ st rBaseC + st rRem * n = baseC ∧
    (∀ a, 51 ≤ a → st a = m a)
  have hInv5 : Inv m5 := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [m5, m4, m3, m2, m1, hN]
    · simp [m5, m4, m3, m2, m1, hZ]
    · simp [m5, m4, m3, m2, m1]
    · simp [m5, m4, m3, m2]
    · simp [m5, m4, m3]
    · simp [m5, m4, m3, m2, m1, hN, hZ]
    · simp [m5, m4, m3, m2, m1, hN, hZ, hOff, baseC]
    · intro a ha
      simp only [m5, m4, m3, m2, m1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
  obtain ⟨m6, tw, ew, htw, ⟨sN, sZ, sOne, sTwo, sFive, _, sBC, shi⟩, hm6_rem⟩ :=
    exec_whileNZ hc6 Inv (fun st => st rRem) 2 (by
      intro st ⟨sN, sZ, sOne, sTwo, sFive, sRem, sBC, shi⟩ hnz
      have hbc := hasCodeAt_while_body hc6
      have hb1 := hasCodeAt_seq_left hbc; have hb2 := hasCodeAt_seq_right hbc
      have s1 := exec_add hb1 st; set a1 := Function.update st rBaseC (st rBaseC + st rN)
      have s2 := exec_sub hb2 a1; set a2 := Function.update a1 rRem (a1 rRem - a1 rOne)
      refine ⟨a2, 1 + 1, exec_seq s1 s2, le_rfl, ?_, by simp [a2, a1, sZ], by simp [a2, a1, sOne]; omega⟩
      refine ⟨by simp [a2, a1, sN], by simp [a2, a1, sZ], by simp [a2, a1, sOne],
        by simp [a2, a1, sTwo], by simp [a2, a1, sFive], by simp [a2, a1, sOne]; omega, ?_, ?_⟩
      · simp only [a2, a1, Function.update_self, Function.update_of_ne (by decide : rBaseC ≠ rRem),
          Function.update_of_ne (by decide : rRem ≠ rBaseC),
          Function.update_of_ne (by decide : rOne ≠ rBaseC), sN, sOne]
        have hsub : (st rRem - 1) * n + n = st rRem * n := by
          cases h : st rRem with
          | zero => omega
          | succ k => simp [Nat.succ_mul]
        omega
      · intro a ha
        simp only [a2, a1, Function.update_of_ne (by omega : a ≠ rRem),
          Function.update_of_ne (by omega : a ≠ rBaseC)]
        exact shi a ha) n m5 hInv5 (by simp [m5, m4, m3, m2, m1, hN, hZ])
  have hm6_BC : m6 rBaseC = baseC := by rw [hm6_rem] at sBC; simpa using sBC
  have e7 := exec_add hc7 m6; set m7 := Function.update m6 rBaseF (m6 rBaseC + m6 rN)
  have e8 := exec_add hc8 m7; set m8 := Function.update m7 rBaseRole (m7 rBaseF + m7 rN)
  have e9 := exec_add hc9 m8; set m9 := Function.update m8 rBaseCenter (m8 rBaseRole + m8 rN)
  have e10 := exec_add hc10 m9; set m10 := Function.update m9 rBaseDeg (m9 rBaseCenter + m9 rN)
  have hm10_hi : ∀ a, 51 ≤ a → m10 a = m a := fun a ha => by
    simp only [m10, m9, m8, m7,
      Function.update_of_ne (by omega : a ≠ rBaseDeg),
      Function.update_of_ne (by omega : a ≠ rBaseCenter),
      Function.update_of_ne (by omega : a ≠ rBaseRole),
      Function.update_of_ne (by omega : a ≠ rBaseF)]
    exact shi a ha
  have hrole0 : memRole baseC n m10 = fun _ => 0 := by
    funext u; simp only [memRole]; rw [hm10_hi _ (by omega)]; exact hZero _ (by omega)
  have hcent0 : memCenter baseC n m10 = fun _ => 0 := by
    funext u; simp only [memCenter]; rw [hm10_hi _ (by omega)]; exact hZero _ (by omega)
  have hdeg0 : memDeg baseC n m10 = fun _ => 0 := by
    funext u; simp only [memDeg]; rw [hm10_hi _ (by omega)]; exact hZero _ (by omega)
  refine ⟨m10, 1 + (1 + (1 + (1 + (1 + (tw + (1 + (1 + (1 + 1)))))))),
    exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_seq e5
      (exec_seq ew (exec_seq e7 (exec_seq e8 (exec_seq e9 e10)))))))),
    by omega, ?_, ?_⟩
  · refine ⟨hn, hlo, by omega,
      by simp [m10, m9, m8, m7, sN],
      by simp [m10, m9, m8, m7, sZ],
      by simp [m10, m9, m8, m7, sOne],
      by simp [m10, m9, m8, m7, sTwo],
      by simp [m10, m9, m8, m7, sFive],
      by simp [m10, m9, m8, m7, hm6_BC],
      by simp [m10, m9, m8, m7, hm6_BC, sN],
      by simp [m10, m9, m8, m7, hm6_BC, sN]; omega,
      by simp [m10, m9, m8, m7, hm6_BC, sN]; omega,
      by simp [m10, m9, m8, m7, hm6_BC, sN]; omega,
      fun v => by rw [hm10_hi _ (by omega)]; exact hC v,
      fun v => by rw [hm10_hi _ (by omega)]; exact hF v,
      ?_⟩
    rw [hrole0, hcent0, hdeg0]
    exact packingInv_init G C f
  · rw [hrole0, hcent0]
    exact packingRank_init C f

/-! #### 2. Scanning Loops (`findUncoveredStmt` and `findBadLeafStmt`) -/

private theorem exec_findUncoveredCheck {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hb1 : HasCodeAt P base (findUncoveredCheckStmt.compile rZ base))
    {m st : ℕ → ℕ} (sinv : MachineInv n baseC G C f st) (sLoop : st rLoop = 1)
    (shi : ∀ a, 51 ≤ a → st a = m a) (hi_lt : st rI < n)
    (sRes : (st rFound = 0 ∧ ∀ u : Fin n, u.val < st rI → u ∈ C → memRole baseC n m u ≠ 0) ∨
      (st rFound = 1 ∧ ∃ v : Fin n, st rV = v.val ∧ v ∈ C ∧ memRole baseC n m v = 0)) :
    ∃ sm ts, Exec P rZ base findUncoveredCheckStmt st sm ts ∧ ts ≤ 14 ∧
      MachineInv n baseC G C f sm ∧ sm rLoop = 1 ∧ sm rI = st rI ∧ sm rRem = st rRem ∧
      (∀ a, 51 ≤ a → sm a = m a) ∧
      ((sm rFound = 0 ∧ ∀ u : Fin n, u.val < st rI + 1 → u ∈ C → memRole baseC n m u ≠ 0) ∨
       (sm rFound = 1 ∧ ∃ v : Fin n, sm rV = v.val ∧ v ∈ C ∧ memRole baseC n m v = 0)) := by
  have hlo := sinv.hbase_lo
  let cur : Fin n := ⟨st rI, hi_lt⟩
  unfold findUncoveredCheckStmt seqList at hb1 ⊢
  rcases sRes with ⟨hf0, hprev⟩ | ⟨hf1, v, hv_eq, hvC, hv0⟩
  · have htb := hasCodeAt_ifz_then hb1
    have ht1 := hasCodeAt_seq_left htb; have htr1 := hasCodeAt_seq_right htb
    have ht2 := hasCodeAt_seq_left htr1; have ht3 := hasCodeAt_seq_right htr1
    have s1 := exec_add ht1 st; set a1 := Function.update st rPtr (st rBaseC + st rI)
    have s2 := exec_load ht2 a1; set a2 := Function.update a1 rVal (a1 (a1 rPtr))
    have ha1_ptr : a1 rPtr = baseC + cur.val := by simp [a1, sinv.reg_BaseC, cur]
    have ha2_val : a2 rVal = if cur ∈ C then 1 else 0 := by
      dsimp only [a2]; rw [Function.update_self, ha1_ptr]
      dsimp only [a1]; rw [Function.update_of_ne (by omega : baseC + cur.val ≠ rPtr)]
      exact sinv.arr_C cur
    have ha2_inv : MachineInv n baseC G C f a2 :=
      machineInv_update_scratch (machineInv_update_scratch sinv (by simp)) (by simp)
    have ha2_hi : ∀ a, 51 ≤ a → a2 a = m a := fun a ha => by
      simp only [a2, a1, Function.update_of_ne (by omega : a ≠ rVal),
        Function.update_of_ne (by omega : a ≠ rPtr)]
      exact shi a ha
    by_cases hcurC : cur ∈ C
    · have ha2_nz : a2 rVal ≠ 0 := by simp [ha2_val, hcurC]
      have heb := hasCodeAt_ifz_else ht3
      have he1 := hasCodeAt_seq_left heb; have her1 := hasCodeAt_seq_right heb
      have he2 := hasCodeAt_seq_left her1; have he3 := hasCodeAt_seq_right her1
      have s3 := exec_add he1 a2; set a3 := Function.update a2 rPtr (a2 rBaseRole + a2 rI)
      have s4 := exec_load he2 a3; set a4 := Function.update a3 rVal (a3 (a3 rPtr))
      have ha3_ptr : a3 rPtr = baseC + 2 * n + cur.val := by
        simp [a3, a2, a1, sinv.reg_BaseRole, cur]
      have ha4_val : a4 rVal = memRole baseC n m cur := by
        dsimp only [a4]; rw [Function.update_self, ha3_ptr]
        dsimp only [a3]; rw [Function.update_of_ne (by omega : baseC + 2 * n + cur.val ≠ rPtr)]
        exact ha2_hi _ (by omega)
      have ha4_inv : MachineInv n baseC G C f a4 :=
        machineInv_update_scratch (machineInv_update_scratch ha2_inv (by simp)) (by simp)
      have ha4_hi : ∀ a, 51 ≤ a → a4 a = m a := fun a ha => by
        simp only [a4, a3, Function.update_of_ne (by omega : a ≠ rVal),
          Function.update_of_ne (by omega : a ≠ rPtr)]
        exact ha2_hi a ha
      by_cases hrole0 : memRole baseC n m cur = 0
      · have ha4_z : a4 rVal = 0 := by rw [ha4_val, hrole0]
        have hfb := hasCodeAt_ifz_then he3
        have hf1c := hasCodeAt_seq_left hfb; have hf2c := hasCodeAt_seq_right hfb
        have s5 := exec_const hf1c a4; set a5 := Function.update a4 rFound 1
        have s6 := exec_add hf2c a5; set a6 := Function.update a5 rV (a5 rI + a5 rZ)
        have e_in := exec_ifz_zero he3 ha4_z (exec_seq s5 s6)
        have e_mid := exec_ifz_nz ht3 ha2_nz (exec_seq s3 (exec_seq s4 e_in))
          (by simp [a6, a5, ha4_inv.reg_Z])
        have e_out := exec_ifz_zero hb1 hf0 (exec_seq s1 (exec_seq s2 e_mid))
        have ha6_inv : MachineInv n baseC G C f a6 :=
          machineInv_update_scratch (machineInv_update_scratch ha4_inv (by simp)) (by simp)
        refine ⟨a6, _, e_out, by omega, ha6_inv,
          by simp [a6, a5, a4, a3, a2, a1, sLoop],
          by simp [a6, a5, a4, a3, a2, a1],
          by simp [a6, a5, a4, a3, a2, a1],
          fun a ha => by
            simp only [a6, a5, Function.update_of_ne (by omega : a ≠ rV),
              Function.update_of_ne (by omega : a ≠ rFound)]
            exact ha4_hi a ha,
          Or.inr ⟨by simp [a6, a5], cur,
            by simp [a6, a5, a4, a3, a2, a1, sinv.reg_Z, cur], hcurC, hrole0⟩⟩
      · have ha4_nz : a4 rVal ≠ 0 := by rw [ha4_val]; exact hrole0
        have e_in := exec_ifz_nz he3 ha4_nz (exec_nop a4) ha4_inv.reg_Z
        have e_mid := exec_ifz_nz ht3 ha2_nz (exec_seq s3 (exec_seq s4 e_in)) ha4_inv.reg_Z
        have e_out := exec_ifz_zero hb1 hf0 (exec_seq s1 (exec_seq s2 e_mid))
        refine ⟨a4, _, e_out, by omega, ha4_inv,
          by simp [a4, a3, a2, a1, sLoop],
          by simp [a4, a3, a2, a1],
          by simp [a4, a3, a2, a1],
          ha4_hi,
          Or.inl ⟨by simp [a4, a3, a2, a1, hf0], fun u hu huC => by
            by_cases hue : u.val < st rI
            · exact hprev u hue huC
            · have hu_eq : u = cur := Fin.ext (by dsimp [cur]; omega)
              rw [hu_eq]; exact hrole0⟩⟩
    · have ha2_z : a2 rVal = 0 := by simp [ha2_val, hcurC]
      have e_mid := exec_ifz_zero ht3 ha2_z (exec_nop a2)
      have e_out := exec_ifz_zero hb1 hf0 (exec_seq s1 (exec_seq s2 e_mid))
      refine ⟨a2, _, e_out, by omega, ha2_inv,
        by simp [a2, a1, sLoop],
        by simp [a2, a1],
        by simp [a2, a1],
        ha2_hi,
        Or.inl ⟨by simp [a2, a1, hf0], fun u hu huC => by
          by_cases hue : u.val < st rI
          · exact hprev u hue huC
          · have hu_eq : u = cur := Fin.ext (by dsimp [cur]; omega)
            rw [hu_eq] at huC; exact absurd huC hcurC⟩⟩
  · have e_out := exec_ifz_nz hb1 (by omega) (exec_nop st) sinv.reg_Z
    exact ⟨st, _, e_out, by omega, sinv, sLoop, rfl, rfl, shi,
      Or.inr ⟨hf1, v, hv_eq, hvC, hv0⟩⟩

private theorem exec_findUncovered {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hc : HasCodeAt P base (findUncoveredStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1) :
    ∃ m' t, Exec P rZ base findUncoveredStmt m m' t ∧ t ≤ 20 * n + 10 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      (∀ a, 51 ≤ a → m' a = m a) ∧
      ((m' rFound = 0 ∧ ∀ u ∈ C, memRole baseC n m u ≠ 0) ∨
       (m' rFound = 1 ∧ ∃ v : Fin n, m' rV = v.val ∧ v ∈ C ∧ memRole baseC n m v = 0)) := by
  unfold findUncoveredStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
  have hc2 := hasCodeAt_seq_left hcr1; have hcr2 := hasCodeAt_seq_right hcr1
  have hc3 := hasCodeAt_seq_left hcr2; have hc4 := hasCodeAt_seq_right hcr2
  have e1 := exec_const hc1 m; set m1 := Function.update m rFound 0
  have e2 := exec_const hc2 m1; set m2 := Function.update m1 rI 0
  have e3 := exec_add hc3 m2; set m3 := Function.update m2 rRem (m2 rN + m2 rZ)
  have hinv3 : MachineInv n baseC G C f m3 :=
    machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch hinv
      (by simp)) (by simp)) (by simp)
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    MachineInv n baseC G C f st ∧ st rLoop = 1 ∧
    (∀ a, 51 ≤ a → st a = m a) ∧
    st rI + st rRem = n ∧
    ((st rFound = 0 ∧ ∀ u : Fin n, u.val < st rI → u ∈ C → memRole baseC n m u ≠ 0) ∨
     (st rFound = 1 ∧ ∃ v : Fin n, st rV = v.val ∧ v ∈ C ∧ memRole baseC n m v = 0))
  have hInv3 : Inv m3 := by
    refine ⟨hinv3, by simp [m3, m2, m1, hLoop], ?_, ?_, Or.inl ⟨by simp [m3, m2, m1], fun u hu => by simp [m3, m2] at hu⟩⟩
    · intro a ha
      simp only [m3, m2, m1, Function.update_of_ne (by omega : a ≠ rRem),
        Function.update_of_ne (by omega : a ≠ rI), Function.update_of_ne (by omega : a ≠ rFound)]
    · simp [m3, m2, m1, hinv.reg_N, hinv.reg_Z]
  obtain ⟨m4, tw, ew, htw, ⟨m4_inv, m4_loop, m4_hi, m4_IR, m4_res⟩, m4_rem⟩ :=
    exec_whileNZ hc4 Inv (fun st => st rRem) 18 (by
      intro st ⟨sinv, sLoop, shi, sIR, sRes⟩ hnz
      have hbc := hasCodeAt_while_body hc4
      have hb1 := hasCodeAt_seq_left hbc; have hbr1 := hasCodeAt_seq_right hbc
      have hb2 := hasCodeAt_seq_left hbr1; have hb3 := hasCodeAt_seq_right hbr1
      obtain ⟨sm, ts, esm, hts, sm_inv, sm_loop, sm_I, sm_Rem, sm_hi, sm_res⟩ :=
        exec_findUncoveredCheck hb1 sinv sLoop shi (by omega) sRes
      have s_inc := exec_add hb2 sm; set sm1 := Function.update sm rI (sm rI + sm rOne)
      have s_dec := exec_sub hb3 sm1; set sm2 := Function.update sm1 rRem (sm1 rRem - sm1 rOne)
      have sm2_inv : MachineInv n baseC G C f sm2 :=
        machineInv_update_scratch (machineInv_update_scratch sm_inv (by simp)) (by simp)
      refine ⟨sm2, ts + (1 + 1), exec_seq esm (exec_seq s_inc s_dec), by omega,
        ⟨sm2_inv, by simp [sm2, sm1, sm_loop],
          fun a ha => by
            simp only [sm2, sm1, Function.update_of_ne (by omega : a ≠ rRem),
              Function.update_of_ne (by omega : a ≠ rI)]
            exact sm_hi a ha,
          by simp [sm2, sm1, sm_inv.reg_One, sm_I, sm_Rem]; omega,
          ?_⟩,
        sm2_inv.reg_Z,
        by simp [sm2, sm1, sm_inv.reg_One, sm_Rem]; omega⟩
      rcases sm_res with ⟨hf0, hprev⟩ | ⟨hf1, v, hv_eq, hvC, hv0⟩
      · refine Or.inl ⟨by simp [sm2, sm1, hf0], fun u hu huC => hprev u ?_ huC⟩
        simp [sm2, sm1, sm_inv.reg_One, sm_I] at hu; omega
      · exact Or.inr ⟨by simp [sm2, sm1, hf1], v, by simp [sm2, sm1, hv_eq], hvC, hv0⟩)
      n m3 hInv3 (by simp [m3, m2, m1, hinv.reg_N, hinv.reg_Z])
  refine ⟨m4, 1 + (1 + (1 + tw)), exec_seq e1 (exec_seq e2 (exec_seq e3 ew)),
    by omega, m4_inv, m4_loop, m4_hi, ?_⟩
  rcases m4_res with ⟨hf0, hall⟩ | hr
  · refine Or.inl ⟨hf0, fun u huC => hall u ?_ huC⟩
    have := u.isLt; omega
  · exact Or.inr hr

private theorem exec_findBadLeafCheck {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hb1 : HasCodeAt P base (findBadLeafCheckStmt.compile rZ base))
    {m st : ℕ → ℕ} {v z : Fin n}
    (hinv : MachineInv n baseC G C f m) (sinv : MachineInv n baseC G C f st)
    (sLoop : st rLoop = 1) (sV : st rV = v.val) (sZVert : st rZVert = z.val)
    (shi : ∀ a, 51 ≤ a → st a = m a) (hi_lt : st rI < n)
    (sRes : (st rFound = 0 ∧ ∀ u : Fin n, u.val < st rI →
        ¬ (memRole baseC n m u = 2 ∧ memCenter baseC n m u = z.val ∧ (f u).val ≠ z.val)) ∨
      (st rFound = 1 ∧ ∃ w : Fin n, st rW = w.val ∧
        memRole baseC n m w = 2 ∧ memCenter baseC n m w = z.val ∧ (f w).val ≠ z.val)) :
    ∃ sm ts, Exec P rZ base findBadLeafCheckStmt st sm ts ∧ ts ≤ 24 ∧
      MachineInv n baseC G C f sm ∧ sm rLoop = 1 ∧
      sm rV = v.val ∧ sm rZVert = z.val ∧ sm rI = st rI ∧ sm rRem = st rRem ∧
      (∀ a, 51 ≤ a → sm a = m a) ∧
      ((sm rFound = 0 ∧ ∀ u : Fin n, u.val < st rI + 1 →
          ¬ (memRole baseC n m u = 2 ∧ memCenter baseC n m u = z.val ∧ (f u).val ≠ z.val)) ∨
       (sm rFound = 1 ∧ ∃ w : Fin n, sm rW = w.val ∧
          memRole baseC n m w = 2 ∧ memCenter baseC n m w = z.val ∧ (f w).val ≠ z.val)) := by
  have hlo := hinv.hbase_lo
  let cur : Fin n := ⟨st rI, hi_lt⟩
  unfold findBadLeafCheckStmt seqList at hb1 ⊢
  rcases sRes with ⟨hf0, hprev⟩ | ⟨hf1, w, hw_eq, hwBad⟩
  · have htb := hasCodeAt_ifz_then hb1
    have ht1 := hasCodeAt_seq_left htb; have htr1 := hasCodeAt_seq_right htb
    have ht2 := hasCodeAt_seq_left htr1; have htr2 := hasCodeAt_seq_right htr1
    have ht3 := hasCodeAt_seq_left htr2; have ht4 := hasCodeAt_seq_right htr2
    have s1 := exec_add ht1 st; set a1 := Function.update st rPtr (st rBaseRole + st rI)
    have s2 := exec_load ht2 a1; set a2 := Function.update a1 rVal (a1 (a1 rPtr))
    have s3 := exec_sub ht3 a2; set a3 := Function.update a2 rTmp (a2 rVal - a2 rOne)
    have ha1_ptr : a1 rPtr = baseC + 2 * n + cur.val := by simp [a1, sinv.reg_BaseRole, cur]
    have ha2_val : a2 rVal = memRole baseC n m cur := by
      dsimp only [a2]; rw [Function.update_self, ha1_ptr]
      dsimp only [a1]; rw [Function.update_of_ne (by omega : baseC + 2 * n + cur.val ≠ rPtr)]
      exact shi _ (by omega)
    have ha2_one : a2 rOne = 1 := by simp [a2, a1, sinv.reg_One]
    have ha3_tmp : a3 rTmp = memRole baseC n m cur - 1 := by
      simp only [a3, Function.update_self, ha2_val, ha2_one]
    have ha3_inv : MachineInv n baseC G C f a3 :=
      machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch sinv
        (by simp)) (by simp)) (by simp)
    have ha3_hi : ∀ a, 51 ≤ a → a3 a = m a := fun a ha => by
      simp only [a3, a2, a1, Function.update_of_ne (by omega : a ≠ rTmp),
        Function.update_of_ne (by omega : a ≠ rVal), Function.update_of_ne (by omega : a ≠ rPtr)]
      exact shi a ha
    have hcur_le : memRole baseC n m cur ≤ 2 := hinv.packing.role_le cur
    by_cases hr2 : memRole baseC n m cur = 2
    · have ha3_nz : a3 rTmp ≠ 0 := by rw [ha3_tmp, hr2]; omega
      have heb := hasCodeAt_ifz_else ht4
      have he1 := hasCodeAt_seq_left heb; have her1 := hasCodeAt_seq_right heb
      have he2 := hasCodeAt_seq_left her1; have her2 := hasCodeAt_seq_right her1
      have he3 := hasCodeAt_seq_left her2; have her3 := hasCodeAt_seq_right her2
      have he4 := hasCodeAt_seq_left her3; have her4 := hasCodeAt_seq_right her3
      have he5 := hasCodeAt_seq_left her4; have he6 := hasCodeAt_seq_right her4
      have s4 := exec_add he1 a3; set a4 := Function.update a3 rPtr (a3 rBaseCenter + a3 rI)
      have s5 := exec_load he2 a4; set a5 := Function.update a4 rVal (a4 (a4 rPtr))
      have s6 := exec_sub he3 a5; set a6 := Function.update a5 rTmp (a5 rVal - a5 rZVert)
      have s7 := exec_sub he4 a6; set a7 := Function.update a6 rTmp2 (a6 rZVert - a6 rVal)
      have s8 := exec_add he5 a7; set a8 := Function.update a7 rTmp (a7 rTmp + a7 rTmp2)
      have ha4_ptr : a4 rPtr = baseC + 3 * n + cur.val := by
        simp [a4, a3, a2, a1, sinv.reg_BaseCenter, cur]
      have ha5_val : a5 rVal = memCenter baseC n m cur := by
        dsimp only [a5]; rw [Function.update_self, ha4_ptr]
        dsimp only [a4]; rw [Function.update_of_ne (by omega : baseC + 3 * n + cur.val ≠ rPtr)]
        exact ha3_hi _ (by omega)
      have ha5_z : a5 rZVert = z.val := by simp [a5, a4, a3, a2, a1, sZVert]
      have ha8_tmp : a8 rTmp = (memCenter baseC n m cur - z.val) + (z.val - memCenter baseC n m cur) := by
        simp [a8, a7, a6, ha5_val, ha5_z]
      have ha8_inv : MachineInv n baseC G C f a8 :=
        machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch
          (machineInv_update_scratch (machineInv_update_scratch ha3_inv (by simp))
            (by simp)) (by simp)) (by simp)) (by simp)
      have ha8_hi : ∀ a, 51 ≤ a → a8 a = m a := fun a ha => by
        simp only [a8, a7, a6, a5, a4,
          Function.update_of_ne (by omega : a ≠ rTmp),
          Function.update_of_ne (by omega : a ≠ rTmp2),
          Function.update_of_ne (by omega : a ≠ rVal),
          Function.update_of_ne (by omega : a ≠ rPtr)]
        exact ha3_hi a ha
      by_cases hceq : memCenter baseC n m cur = z.val
      · have ha8_z : a8 rTmp = 0 := by rw [ha8_tmp, hceq]; omega
        have hfb := hasCodeAt_ifz_then he6
        have hf1c := hasCodeAt_seq_left hfb; have hfr1 := hasCodeAt_seq_right hfb
        have hf2c := hasCodeAt_seq_left hfr1; have hfr2 := hasCodeAt_seq_right hfr1
        have hf3c := hasCodeAt_seq_left hfr2; have hfr3 := hasCodeAt_seq_right hfr2
        have hf4c := hasCodeAt_seq_left hfr3; have hfr4 := hasCodeAt_seq_right hfr3
        have hf5c := hasCodeAt_seq_left hfr4; have hf6c := hasCodeAt_seq_right hfr4
        have s9 := exec_add hf1c a8; set a9 := Function.update a8 rPtr (a8 rBaseF + a8 rI)
        have s10 := exec_load hf2c a9; set a10 := Function.update a9 rVal (a9 (a9 rPtr))
        have s11 := exec_sub hf3c a10; set a11 := Function.update a10 rTmp (a10 rVal - a10 rZVert)
        have s12 := exec_sub hf4c a11; set a12 := Function.update a11 rTmp2 (a11 rZVert - a11 rVal)
        have s13 := exec_add hf5c a12; set a13 := Function.update a12 rTmp (a12 rTmp + a12 rTmp2)
        have ha9_ptr : a9 rPtr = baseC + n + cur.val := by
          simp [a9, a8, a7, a6, a5, a4, a3, a2, a1, sinv.reg_BaseF, cur]
        have ha10_val : a10 rVal = (f cur).val := by
          dsimp only [a10]; rw [Function.update_self, ha9_ptr]
          dsimp only [a9]; rw [Function.update_of_ne (by omega : baseC + n + cur.val ≠ rPtr)]
          exact ha8_inv.arr_F cur
        have ha10_z : a10 rZVert = z.val := by
          simp [a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, sZVert]
        have ha13_tmp : a13 rTmp = ((f cur).val - z.val) + (z.val - (f cur).val) := by
          simp [a13, a12, a11, ha10_val, ha10_z]
        have ha13_inv : MachineInv n baseC G C f a13 :=
          machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch
            (machineInv_update_scratch (machineInv_update_scratch ha8_inv (by simp))
              (by simp)) (by simp)) (by simp)) (by simp)
        have ha13_hi : ∀ a, 51 ≤ a → a13 a = m a := fun a ha => by
          simp only [a13, a12, a11, a10, a9,
            Function.update_of_ne (by omega : a ≠ rTmp),
            Function.update_of_ne (by omega : a ≠ rTmp2),
            Function.update_of_ne (by omega : a ≠ rVal),
            Function.update_of_ne (by omega : a ≠ rPtr)]
          exact ha8_hi a ha
        by_cases hfeq : (f cur).val = z.val
        · have ha13_z : a13 rTmp = 0 := by rw [ha13_tmp, hfeq]; omega
          have e_in1 := exec_ifz_zero hf6c ha13_z (exec_nop a13)
          have e_in2 := exec_ifz_zero he6 ha8_z
            (exec_seq s9 (exec_seq s10 (exec_seq s11 (exec_seq s12 (exec_seq s13 e_in1)))))
          have e_mid := exec_ifz_nz ht4 ha3_nz
            (exec_seq s4 (exec_seq s5 (exec_seq s6 (exec_seq s7 (exec_seq s8 e_in2)))))
            ha13_inv.reg_Z
          have e_out := exec_ifz_zero hb1 hf0 (exec_seq s1 (exec_seq s2 (exec_seq s3 e_mid)))
          refine ⟨a13, _, e_out, by omega, ha13_inv,
            by simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, sLoop],
            by simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, sV],
            by simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, sZVert],
            by simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1],
            by simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1],
            ha13_hi,
            Or.inl ⟨by simp [a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, hf0],
              fun u hu hbad => by
                by_cases hue : u.val < st rI
                · exact hprev u hue hbad
                · have hu_eq : u = cur := Fin.ext (by dsimp [cur]; omega)
                  rw [hu_eq] at hbad; exact hbad.2.2 hfeq⟩⟩
        · have ha13_nz : a13 rTmp ≠ 0 := by rw [ha13_tmp]; omega
          have hgb := hasCodeAt_ifz_else hf6c
          have hg1 := hasCodeAt_seq_left hgb; have hg2 := hasCodeAt_seq_right hgb
          have s14 := exec_const hg1 a13; set a14 := Function.update a13 rFound 1
          have s15 := exec_add hg2 a14; set a15 := Function.update a14 rW (a14 rI + a14 rZ)
          have ha15_inv : MachineInv n baseC G C f a15 :=
            machineInv_update_scratch (machineInv_update_scratch ha13_inv (by simp)) (by simp)
          have e_in1 := exec_ifz_nz hf6c ha13_nz (exec_seq s14 s15) ha15_inv.reg_Z
          have e_in2 := exec_ifz_zero he6 ha8_z
            (exec_seq s9 (exec_seq s10 (exec_seq s11 (exec_seq s12 (exec_seq s13 e_in1)))))
          have e_mid := exec_ifz_nz ht4 ha3_nz
            (exec_seq s4 (exec_seq s5 (exec_seq s6 (exec_seq s7 (exec_seq s8 e_in2)))))
            ha15_inv.reg_Z
          have e_out := exec_ifz_zero hb1 hf0 (exec_seq s1 (exec_seq s2 (exec_seq s3 e_mid)))
          refine ⟨a15, _, e_out, by omega, ha15_inv,
            by simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, sLoop],
            by simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, sV],
            by simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1, sZVert],
            by simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1],
            by simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1],
            fun a ha => by
              simp only [a15, a14, Function.update_of_ne (by omega : a ≠ rW),
                Function.update_of_ne (by omega : a ≠ rFound)]
              exact ha13_hi a ha,
            Or.inr ⟨by simp [a15, a14], cur,
              by simp [a15, a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1,
                sinv.reg_Z, cur],
              ⟨hr2, hceq, hfeq⟩⟩⟩
      · have ha8_nz : a8 rTmp ≠ 0 := by rw [ha8_tmp]; omega
        have e_in2 := exec_ifz_nz he6 ha8_nz (exec_nop a8) ha8_inv.reg_Z
        have e_mid := exec_ifz_nz ht4 ha3_nz
          (exec_seq s4 (exec_seq s5 (exec_seq s6 (exec_seq s7 (exec_seq s8 e_in2)))))
          ha8_inv.reg_Z
        have e_out := exec_ifz_zero hb1 hf0 (exec_seq s1 (exec_seq s2 (exec_seq s3 e_mid)))
        refine ⟨a8, _, e_out, by omega, ha8_inv,
          by simp [a8, a7, a6, a5, a4, a3, a2, a1, sLoop],
          by simp [a8, a7, a6, a5, a4, a3, a2, a1, sV],
          by simp [a8, a7, a6, a5, a4, a3, a2, a1, sZVert],
          by simp [a8, a7, a6, a5, a4, a3, a2, a1],
          by simp [a8, a7, a6, a5, a4, a3, a2, a1],
          ha8_hi,
          Or.inl ⟨by simp [a8, a7, a6, a5, a4, a3, a2, a1, hf0], fun u hu hbad => by
            by_cases hue : u.val < st rI
            · exact hprev u hue hbad
            · have hu_eq : u = cur := Fin.ext (by dsimp [cur]; omega)
              rw [hu_eq] at hbad; exact hceq hbad.2.1⟩⟩
    · have ha3_z : a3 rTmp = 0 := by rw [ha3_tmp]; omega
      have e_mid := exec_ifz_zero ht4 ha3_z (exec_nop a3)
      have e_out := exec_ifz_zero hb1 hf0 (exec_seq s1 (exec_seq s2 (exec_seq s3 e_mid)))
      refine ⟨a3, _, e_out, by omega, ha3_inv,
        by simp [a3, a2, a1, sLoop],
        by simp [a3, a2, a1, sV],
        by simp [a3, a2, a1, sZVert],
        by simp [a3, a2, a1],
        by simp [a3, a2, a1],
        ha3_hi,
        Or.inl ⟨by simp [a3, a2, a1, hf0], fun u hu hbad => by
          by_cases hue : u.val < st rI
          · exact hprev u hue hbad
          · have hu_eq : u = cur := Fin.ext (by dsimp [cur]; omega)
            rw [hu_eq] at hbad; exact hr2 hbad.1⟩⟩
  · have e_out := exec_ifz_nz hb1 (by omega) (exec_nop st) sinv.reg_Z
    exact ⟨st, _, e_out, by omega, sinv, sLoop, sV, sZVert, rfl, rfl, shi,
      Or.inr ⟨hf1, w, hw_eq, hwBad⟩⟩

private theorem exec_findBadLeaf {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (hc : HasCodeAt P base (findBadLeafStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1)
    {v : Fin n} (hvC : v ∈ C) (hv_eq : m rV = v.val) (hv0 : memRole baseC n m v = 0)
    (hz_eq : m rZVert = (f v).val) (hrz : memRole baseC n m (f v) = 1)
    (hdegz : memDeg baseC n m (f v) = 5) :
    ∃ m' t w, Exec P rZ base findBadLeafStmt m m' t ∧ t ≤ 30 * n + 10 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      m' rV = v.val ∧ m' rZVert = (f v).val ∧ m' rW = w.val ∧
      (∀ a, 51 ≤ a → m' a = m a) ∧
      w ∈ C ∧ memRole baseC n m w = 2 ∧ memCenter baseC n m w = (f v).val ∧
      (f w).val ≠ (f v).val := by
  set z := f v
  unfold findBadLeafStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
  have hc2 := hasCodeAt_seq_left hcr1; have hcr2 := hasCodeAt_seq_right hcr1
  have hc3 := hasCodeAt_seq_left hcr2; have hc4 := hasCodeAt_seq_right hcr2
  have e1 := exec_const hc1 m; set m1 := Function.update m rFound 0
  have e2 := exec_const hc2 m1; set m2 := Function.update m1 rI 0
  have e3 := exec_add hc3 m2; set m3 := Function.update m2 rRem (m2 rN + m2 rZ)
  have hinv3 : MachineInv n baseC G C f m3 :=
    machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch hinv
      (by simp)) (by simp)) (by simp)
  let IsBad : Fin n → Prop := fun u =>
    memRole baseC n m u = 2 ∧ memCenter baseC n m u = z.val ∧ (f u).val ≠ z.val
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    MachineInv n baseC G C f st ∧ st rLoop = 1 ∧
    st rV = v.val ∧ st rZVert = z.val ∧
    (∀ a, 51 ≤ a → st a = m a) ∧
    st rI + st rRem = n ∧
    ((st rFound = 0 ∧ ∀ u : Fin n, u.val < st rI → ¬ IsBad u) ∨
     (st rFound = 1 ∧ ∃ w : Fin n, st rW = w.val ∧ IsBad w))
  have hInv3 : Inv m3 := by
    refine ⟨hinv3, by simp [m3, m2, m1, hLoop], by simp [m3, m2, m1, hv_eq],
      by simp [m3, m2, m1, hz_eq], ?_, ?_,
      Or.inl ⟨by simp [m3, m2, m1], fun u hu => by simp [m3, m2] at hu⟩⟩
    · intro a ha
      simp only [m3, m2, m1, Function.update_of_ne (by omega : a ≠ rRem),
        Function.update_of_ne (by omega : a ≠ rI), Function.update_of_ne (by omega : a ≠ rFound)]
    · simp [m3, m2, m1, hinv.reg_N, hinv.reg_Z]
  obtain ⟨m4, tw, ew, htw, ⟨m4_inv, m4_loop, m4_V, m4_ZVert, m4_hi, m4_IR, m4_res⟩, m4_rem⟩ :=
    exec_whileNZ hc4 Inv (fun st => st rRem) 28 (by
      intro st ⟨sinv, sLoop, sV, sZVert, shi, sIR, sRes⟩ hnz
      have hbc := hasCodeAt_while_body hc4
      have hb1 := hasCodeAt_seq_left hbc; have hbr1 := hasCodeAt_seq_right hbc
      have hb2 := hasCodeAt_seq_left hbr1; have hb3 := hasCodeAt_seq_right hbr1
      obtain ⟨sm, ts, esm, hts, sm_inv, sm_loop, sm_V, sm_ZVert, sm_I, sm_Rem, sm_hi, sm_res⟩ :=
        exec_findBadLeafCheck hb1 hinv sinv sLoop sV sZVert shi (by omega) sRes
      have s_inc := exec_add hb2 sm; set sm1 := Function.update sm rI (sm rI + sm rOne)
      have s_dec := exec_sub hb3 sm1; set sm2 := Function.update sm1 rRem (sm1 rRem - sm1 rOne)
      have sm2_inv : MachineInv n baseC G C f sm2 :=
        machineInv_update_scratch (machineInv_update_scratch sm_inv (by simp)) (by simp)
      refine ⟨sm2, ts + (1 + 1), exec_seq esm (exec_seq s_inc s_dec), by omega,
        ⟨sm2_inv, by simp [sm2, sm1, sm_loop], by simp [sm2, sm1, sm_V], by simp [sm2, sm1, sm_ZVert],
          fun a ha => by
            simp only [sm2, sm1, Function.update_of_ne (by omega : a ≠ rRem),
              Function.update_of_ne (by omega : a ≠ rI)]
            exact sm_hi a ha,
          by simp [sm2, sm1, sm_inv.reg_One, sm_I, sm_Rem]; omega,
          ?_⟩,
        sm2_inv.reg_Z,
        by simp [sm2, sm1, sm_inv.reg_One, sm_Rem]; omega⟩
      rcases sm_res with ⟨hf0, hprev⟩ | ⟨hf1, w, hw_eq, hwBad⟩
      · refine Or.inl ⟨by simp [sm2, sm1, hf0], fun u hu => hprev u ?_⟩
        simp [sm2, sm1, sm_inv.reg_One, sm_I] at hu; omega
      · exact Or.inr ⟨by simp [sm2, sm1, hf1], w, by simp [sm2, sm1, hw_eq], hwBad⟩)
      n m3 hInv3 (by simp [m3, m2, m1, hinv.reg_N, hinv.reg_Z])
  rcases m4_res with ⟨_, hnone⟩ | ⟨_, w, hw_eq, hwRole, hwCent, hwBad⟩
  · obtain ⟨w, _, hwr, hwc, hwf⟩ := exists_bad_leaf hf hinv.packing hvC hv0 rfl hrz hdegz
    exact absurd ⟨hwr, hwc, hwf⟩ (hnone w (by have := w.isLt; omega))
  · have hwC : w ∈ C := by
      by_contra hnot; have := hinv.packing.outside w hnot; omega
    exact ⟨m4, 1 + (1 + (1 + tw)), w, exec_seq e1 (exec_seq e2 (exec_seq e3 ew)),
      by omega, m4_inv, m4_loop, m4_V, m4_ZVert, hw_eq, m4_hi, hwC, hwRole, hwCent, hwBad⟩

/-! #### 3. Improvement Step (`improveStmt`) and Main Loop (`mainLoopStmt`) -/

-- Helper to rewrite memRole/memCenter/memDeg after a single store to one of the 3 arrays
private theorem memRole_update_role {baseC n : ℕ} {mem : ℕ → ℕ} (u : Fin n) (val : ℕ) :
    memRole baseC n (Function.update mem (baseC + 2 * n + u.val) val) =
      Function.update (memRole baseC n mem) u val := by
  funext x
  by_cases hxu : x = u
  · subst hxu; simp [memRole]
  · have hne : baseC + 2 * n + x.val ≠ baseC + 2 * n + u.val := fun h => hxu (Fin.ext (by omega))
    simp [memRole, Function.update_of_ne hne, Function.update_of_ne hxu]

private theorem memCenter_update_center {baseC n : ℕ} {mem : ℕ → ℕ} (u : Fin n) (val : ℕ) :
    memCenter baseC n (Function.update mem (baseC + 3 * n + u.val) val) =
      Function.update (memCenter baseC n mem) u val := by
  funext x
  by_cases hxu : x = u
  · subst hxu; simp [memCenter]
  · have hne : baseC + 3 * n + x.val ≠ baseC + 3 * n + u.val := fun h => hxu (Fin.ext (by omega))
    simp [memCenter, Function.update_of_ne hne, Function.update_of_ne hxu]

private theorem memDeg_update_deg {baseC n : ℕ} {mem : ℕ → ℕ} (u : Fin n) (val : ℕ) :
    memDeg baseC n (Function.update mem (baseC + 4 * n + u.val) val) =
      Function.update (memDeg baseC n mem) u val := by
  funext x
  by_cases hxu : x = u
  · subst hxu; simp [memDeg]
  · have hne : baseC + 4 * n + x.val ≠ baseC + 4 * n + u.val := fun h => hxu (Fin.ext (by omega))
    simp [memDeg, Function.update_of_ne hne, Function.update_of_ne hxu]

private theorem memRole_update_other {baseC n : ℕ} {mem : ℕ → ℕ} {a val : ℕ}
    (ha : a < baseC + 2 * n ∨ baseC + 3 * n ≤ a) :
    memRole baseC n (Function.update mem a val) = memRole baseC n mem := by
  funext x
  have hx := x.isLt
  simp [memRole, Function.update_of_ne (by omega : baseC + 2 * n + x.val ≠ a)]

private theorem memCenter_update_other {baseC n : ℕ} {mem : ℕ → ℕ} {a val : ℕ}
    (ha : a < baseC + 3 * n ∨ baseC + 4 * n ≤ a) :
    memCenter baseC n (Function.update mem a val) = memCenter baseC n mem := by
  funext x
  have hx := x.isLt
  simp [memCenter, Function.update_of_ne (by omega : baseC + 3 * n + x.val ≠ a)]

private theorem memDeg_update_other {baseC n : ℕ} {mem : ℕ → ℕ} {a val : ℕ}
    (ha : a < baseC + 4 * n ∨ baseC + 5 * n ≤ a) :
    memDeg baseC n (Function.update mem a val) = memDeg baseC n mem := by
  funext x
  have hx := x.isLt
  simp [memDeg, Function.update_of_ne (by omega : baseC + 4 * n + x.val ≠ a)]

-- Helper: rebuild MachineInv after modifying only registers in {rPtr, rDegZ} and cells ≥ baseC + 2*n
private theorem machineInv_of_array_updates {n baseC : ℕ} {G : SimpleGraph (Fin n)}
    {C : Finset (Fin n)} {f : Fin n → Fin n} {m m' : ℕ → ℕ}
    (h : MachineInv n baseC G C f m)
    (hreg : ∀ a, a < 9 ∨ a = rTwo ∨ a = rFive → m' a = m a)
    (hCF : ∀ a, baseC ≤ a → a < baseC + 2 * n → m' a = m a)
    (hpack : PackingInv G C f (memRole baseC n m') (memCenter baseC n m') (memDeg baseC n m')) :
    MachineInv n baseC G C f m' := by
  refine ⟨h.hn, h.hbase_lo, h.hbase_ge, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hpack⟩
  · rw [hreg rN (Or.inl (by omega))]; exact h.reg_N
  · rw [hreg rZ (Or.inl (by omega))]; exact h.reg_Z
  · rw [hreg rOne (Or.inl (by omega))]; exact h.reg_One
  · rw [hreg rTwo (Or.inr (Or.inl rfl))]; exact h.reg_Two
  · rw [hreg rFive (Or.inr (Or.inr rfl))]; exact h.reg_Five
  · rw [hreg rBaseC (Or.inl (by omega))]; exact h.reg_BaseC
  · rw [hreg rBaseF (Or.inl (by omega))]; exact h.reg_BaseF
  · rw [hreg rBaseRole (Or.inl (by omega))]; exact h.reg_BaseRole
  · rw [hreg rBaseCenter (Or.inl (by omega))]; exact h.reg_BaseCenter
  · rw [hreg rBaseDeg (Or.inl (by omega))]; exact h.reg_BaseDeg
  · intro v; rw [hCF _ (by omega) (by have := v.isLt; omega)]; exact h.arr_C v
  · intro v; rw [hCF _ (by omega) (by have := v.isLt; omega)]; exact h.arr_F v

-- Helper for executing a 2-instruction array store: add rPtr rBase rIdx; store rPtr rSrc
private theorem exec_store_cell {P : List Instr} {base rBase rIdx rSrc : ℕ}
    (hc : HasCodeAt P base ((Stmt.seq (.op (.add rPtr rBase rIdx)) (.op (.store rPtr rSrc))).compile rZ base))
    (m : ℕ → ℕ) (h1 : rBase ≠ rPtr) (h2 : rIdx ≠ rPtr) (h3 : rSrc ≠ rPtr) :
    Exec P rZ base (.seq (.op (.add rPtr rBase rIdx)) (.op (.store rPtr rSrc))) m
      (Function.update (Function.update m rPtr (m rBase + m rIdx)) (m rBase + m rIdx) (m rSrc)) 2 := by
  have hc1 := hasCodeAt_seq_left hc; have hc2 := hasCodeAt_seq_right hc
  have e1 := exec_add hc1 m
  have e2 := exec_store hc2 (Function.update m rPtr (m rBase + m rIdx))
  simpa [Function.update_self, Function.update_of_ne h3] using exec_seq e1 e2

private theorem exec_case1 {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (htb : HasCodeAt P base (case1Stmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1)
    {v : Fin n} (hvC : v ∈ C) (hv_eq : m rV = v.val) (hz_eq : m rZVert = (f v).val)
    (hv0 : memRole baseC n m v = 0) (hrz0 : memRole baseC n m (f v) = 0) :
    ∃ m' t, Exec P rZ base case1Stmt m m' t ∧ t ≤ 15 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      packingRank C f (memRole baseC n m') (memCenter baseC n m') <
        packingRank C f (memRole baseC n m) (memCenter baseC n m) := by
  set z := f v
  have hlo := hinv.hbase_lo
  have hzv_lt : z.val < n := z.isLt
  have hvv_lt : v.val < n := v.isLt
  unfold case1Stmt seqList at htb ⊢
  have h1 := hasCodeAt_seq_left htb; have hr1 := hasCodeAt_seq_right htb
  have h2 := hasCodeAt_seq_left hr1; have hr2 := hasCodeAt_seq_right hr1
  have h3 := hasCodeAt_seq_left hr2; have hr3 := hasCodeAt_seq_right hr2
  have h4 := hasCodeAt_seq_left hr3; have hr4 := hasCodeAt_seq_right hr3
  have h5 := hasCodeAt_seq_left hr4; have hr5 := hasCodeAt_seq_right hr4
  have h6 := hasCodeAt_seq_left hr5; have hr6 := hasCodeAt_seq_right hr5
  have h7 := hasCodeAt_seq_left hr6; have hr7 := hasCodeAt_seq_right hr6
  have h8 := hasCodeAt_seq_left hr7; have hr8 := hasCodeAt_seq_right hr7
  have h9 := hasCodeAt_seq_left hr8; have h10 := hasCodeAt_seq_right hr8
  have s1 := exec_add h1 m; set a1 := Function.update m rPtr (m rBaseRole + m rZVert)
  have s2 := exec_store h2 a1; set a2 := Function.update a1 (a1 rPtr) (a1 rOne)
  have s3 := exec_add h3 a2; set a3 := Function.update a2 rPtr (a2 rBaseCenter + a2 rZVert)
  have s4 := exec_store h4 a3; set a4 := Function.update a3 (a3 rPtr) (a3 rZVert)
  have s5 := exec_add h5 a4; set a5 := Function.update a4 rPtr (a4 rBaseDeg + a4 rZVert)
  have s6 := exec_store h6 a5; set a6 := Function.update a5 (a5 rPtr) (a5 rOne)
  have s7 := exec_add h7 a6; set a7 := Function.update a6 rPtr (a6 rBaseRole + a6 rV)
  have s8 := exec_store h8 a7; set a8 := Function.update a7 (a7 rPtr) (a7 rTwo)
  have s9 := exec_add h9 a8; set a9 := Function.update a8 rPtr (a8 rBaseCenter + a8 rV)
  have s10 := exec_store h10 a9; set a10 := Function.update a9 (a9 rPtr) (a9 rZVert)
  have p1 : a1 rPtr = baseC + 2 * n + z.val := by simp [a1, hinv.reg_BaseRole, hz_eq]
  have v1 : a1 rOne = 1 := by simp [a1, hinv.reg_One]
  have k2 : ∀ r, r < 26 → r ≠ rPtr → a2 r = m r := fun r hr1 hr2 => by
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + z.val)]
    dsimp only [a1]; rw [Function.update_of_ne hr2]
  have p3 : a3 rPtr = baseC + 3 * n + z.val := by
    simp only [a3, Function.update_self, k2 rBaseCenter (by omega) (by decide),
      k2 rZVert (by omega) (by decide), hinv.reg_BaseCenter, hz_eq]
  have v3 : a3 rZVert = z.val := by
    simp only [a3, Function.update_of_ne (by decide : rZVert ≠ rPtr),
      k2 rZVert (by omega) (by decide), hz_eq]
  have k4 : ∀ r, r < 26 → r ≠ rPtr → a4 r = m r := fun r hr1 hr2 => by
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega : r ≠ baseC + 3 * n + z.val)]
    dsimp only [a3]; rw [Function.update_of_ne hr2, k2 r hr1 hr2]
  have p5 : a5 rPtr = baseC + 4 * n + z.val := by
    simp only [a5, Function.update_self, k4 rBaseDeg (by omega) (by decide),
      k4 rZVert (by omega) (by decide), hinv.reg_BaseDeg, hz_eq]
  have v5 : a5 rOne = 1 := by
    simp only [a5, Function.update_of_ne (by decide : rOne ≠ rPtr),
      k4 rOne (by omega) (by decide), hinv.reg_One]
  have k6 : ∀ r, r < 26 → r ≠ rPtr → a6 r = m r := fun r hr1 hr2 => by
    dsimp only [a6]; rw [p5, Function.update_of_ne (by omega : r ≠ baseC + 4 * n + z.val)]
    dsimp only [a5]; rw [Function.update_of_ne hr2, k4 r hr1 hr2]
  have p7 : a7 rPtr = baseC + 2 * n + v.val := by
    simp only [a7, Function.update_self, k6 rBaseRole (by omega) (by decide),
      k6 rV (by omega) (by decide), hinv.reg_BaseRole, hv_eq]
  have v7 : a7 rTwo = 2 := by
    simp only [a7, Function.update_of_ne (by decide : rTwo ≠ rPtr),
      k6 rTwo (by omega) (by decide), hinv.reg_Two]
  have k8 : ∀ r, r < 26 → r ≠ rPtr → a8 r = m r := fun r hr1 hr2 => by
    dsimp only [a8]; rw [p7, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + v.val)]
    dsimp only [a7]; rw [Function.update_of_ne hr2, k6 r hr1 hr2]
  have p9 : a9 rPtr = baseC + 3 * n + v.val := by
    simp only [a9, Function.update_self, k8 rBaseCenter (by omega) (by decide),
      k8 rV (by omega) (by decide), hinv.reg_BaseCenter, hv_eq]
  have v9 : a9 rZVert = z.val := by
    simp only [a9, Function.update_of_ne (by decide : rZVert ≠ rPtr),
      k8 rZVert (by omega) (by decide), hz_eq]
  have hrole : memRole baseC n a10 =
      Function.update (Function.update (memRole baseC n m) z 1) v 2 := by
    dsimp only [a10]; rw [p9, v9, memRole_update_other (Or.inr (by omega))]
    dsimp only [a9]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a8]; rw [p7, v7, memRole_update_role v 2]
    dsimp only [a7]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a6]; rw [p5, v5, memRole_update_other (Or.inr (by omega))]
    dsimp only [a5]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memRole_update_other (Or.inr (by omega))]
    dsimp only [a3]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memRole_update_role z 1]
    dsimp only [a1]; rw [memRole_update_other (Or.inl (by omega))]
  have hcent : memCenter baseC n a10 =
      Function.update (Function.update (memCenter baseC n m) z z.val) v z.val := by
    dsimp only [a10]; rw [p9, v9, memCenter_update_center v z.val]
    dsimp only [a9]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a8]; rw [p7, v7, memCenter_update_other (Or.inl (by omega))]
    dsimp only [a7]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a6]; rw [p5, v5, memCenter_update_other (Or.inr (by omega))]
    dsimp only [a5]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memCenter_update_center z z.val]
    dsimp only [a3]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memCenter_update_other (Or.inl (by omega))]
    dsimp only [a1]; rw [memCenter_update_other (Or.inl (by omega))]
  have hdeg : memDeg baseC n a10 = Function.update (memDeg baseC n m) z 1 := by
    dsimp only [a10]; rw [p9, v9, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a9]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a8]; rw [p7, v7, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a7]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a6]; rw [p5, v5, memDeg_update_deg z 1]
    dsimp only [a5]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a3]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a1]; rw [memDeg_update_other (Or.inl (by omega))]
  have ⟨hpack', hrank'⟩ := improve_case1 hf hinv.packing hvC hv0 hrz0
  have hkeep : ∀ a, a ≠ rPtr → a < baseC + 2 * n → a10 a = m a := fun a ha1 ha2 => by
    dsimp only [a10]; rw [p9, Function.update_of_ne (by omega)]
    dsimp only [a9]; rw [Function.update_of_ne ha1]
    dsimp only [a8]; rw [p7, Function.update_of_ne (by omega)]
    dsimp only [a7]; rw [Function.update_of_ne ha1]
    dsimp only [a6]; rw [p5, Function.update_of_ne (by omega)]
    dsimp only [a5]; rw [Function.update_of_ne ha1]
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega)]
    dsimp only [a3]; rw [Function.update_of_ne ha1]
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega)]
    dsimp only [a1]; rw [Function.update_of_ne ha1]
  have ha10_inv : MachineInv n baseC G C f a10 :=
    machineInv_of_array_updates hinv
      (fun a ha => hkeep a (by rcases ha with h | rfl | rfl <;> omega) (by rcases ha with h | rfl | rfl <;> omega))
      (fun a _ ha2 => hkeep a (by omega) ha2)
      (by rw [hrole, hcent, hdeg]; exact hpack')
  refine ⟨a10, _, exec_seq s1 (exec_seq s2 (exec_seq s3 (exec_seq s4 (exec_seq s5
    (exec_seq s6 (exec_seq s7 (exec_seq s8 (exec_seq s9 s10)))))))), by omega,
    ha10_inv, by rw [hkeep rLoop (by decide) (by omega), hLoop], ?_⟩
  rw [hrole, hcent]; exact hrank'

private theorem exec_case2 {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (h2b : HasCodeAt P base (case2Stmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1)
    {v : Fin n} (hvC : v ∈ C) (hv_eq : m rV = v.val) (hz_eq : m rZVert = (f v).val)
    (hdegZ_eq : m rDegZ = memDeg baseC n m (f v))
    (hv0 : memRole baseC n m v = 0) (hrz1 : memRole baseC n m (f v) = 1)
    (hdeg_lt5 : memDeg baseC n m (f v) < 5) :
    ∃ m' t, Exec P rZ base case2Stmt m m' t ∧ t ≤ 10 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      packingRank C f (memRole baseC n m') (memCenter baseC n m') <
        packingRank C f (memRole baseC n m) (memCenter baseC n m) := by
  set z := f v
  have hlo := hinv.hbase_lo
  have hzv_lt : z.val < n := z.isLt
  have hvv_lt : v.val < n := v.isLt
  unfold case2Stmt seqList at h2b ⊢
  have c1 := hasCodeAt_seq_left h2b; have cr1 := hasCodeAt_seq_right h2b
  have c2 := hasCodeAt_seq_left cr1; have cr2 := hasCodeAt_seq_right cr1
  have c3 := hasCodeAt_seq_left cr2; have cr3 := hasCodeAt_seq_right cr2
  have c4 := hasCodeAt_seq_left cr3; have cr4 := hasCodeAt_seq_right cr3
  have c5 := hasCodeAt_seq_left cr4; have cr5 := hasCodeAt_seq_right cr4
  have c6 := hasCodeAt_seq_left cr5; have c7 := hasCodeAt_seq_right cr5
  have a1e := exec_add c1 m; set a1 := Function.update m rPtr (m rBaseRole + m rV)
  have a2e := exec_store c2 a1; set a2 := Function.update a1 (a1 rPtr) (a1 rTwo)
  have a3e := exec_add c3 a2; set a3 := Function.update a2 rPtr (a2 rBaseCenter + a2 rV)
  have a4e := exec_store c4 a3; set a4 := Function.update a3 (a3 rPtr) (a3 rZVert)
  have a5e := exec_add c5 a4; set a5 := Function.update a4 rDegZ (a4 rDegZ + a4 rOne)
  have a6e := exec_add c6 a5; set a6 := Function.update a5 rPtr (a5 rBaseDeg + a5 rZVert)
  have a7e := exec_store c7 a6; set a7 := Function.update a6 (a6 rPtr) (a6 rDegZ)
  have p1 : a1 rPtr = baseC + 2 * n + v.val := by simp [a1, hinv.reg_BaseRole, hv_eq]
  have v1 : a1 rTwo = 2 := by simp [a1, hinv.reg_Two]
  have k2 : ∀ r, r < 26 → r ≠ rPtr → a2 r = m r := fun r hr1 hr2 => by
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + v.val)]
    dsimp only [a1]; rw [Function.update_of_ne hr2]
  have p3 : a3 rPtr = baseC + 3 * n + v.val := by
    simp only [a3, Function.update_self, k2 rBaseCenter (by omega) (by decide),
      k2 rV (by omega) (by decide), hinv.reg_BaseCenter, hv_eq]
  have v3 : a3 rZVert = z.val := by
    simp only [a3, Function.update_of_ne (by decide : rZVert ≠ rPtr),
      k2 rZVert (by omega) (by decide), hz_eq]
  have k4 : ∀ r, r < 26 → r ≠ rPtr → a4 r = m r := fun r hr1 hr2 => by
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega : r ≠ baseC + 3 * n + v.val)]
    dsimp only [a3]; rw [Function.update_of_ne hr2, k2 r hr1 hr2]
  have v5 : a5 rDegZ = memDeg baseC n m z + 1 := by
    simp only [a5, Function.update_self, k4 rDegZ (by omega) (by decide),
      k4 rOne (by omega) (by decide), hdegZ_eq, hinv.reg_One]
  have p6 : a6 rPtr = baseC + 4 * n + z.val := by
    simp only [a6, Function.update_self, a5,
      Function.update_of_ne (by decide : rBaseDeg ≠ rDegZ),
      Function.update_of_ne (by decide : rZVert ≠ rDegZ),
      k4 rBaseDeg (by omega) (by decide), k4 rZVert (by omega) (by decide),
      hinv.reg_BaseDeg, hz_eq]
  have v6 : a6 rDegZ = memDeg baseC n m z + 1 := by simp [a6, v5]
  have hrole : memRole baseC n a7 = Function.update (memRole baseC n m) v 2 := by
    dsimp only [a7]; rw [p6, v6, memRole_update_other (Or.inr (by omega))]
    dsimp only [a6]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a5]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memRole_update_other (Or.inr (by omega))]
    dsimp only [a3]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memRole_update_role v 2]
    dsimp only [a1]; rw [memRole_update_other (Or.inl (by omega))]
  have hcent : memCenter baseC n a7 = Function.update (memCenter baseC n m) v z.val := by
    dsimp only [a7]; rw [p6, v6, memCenter_update_other (Or.inr (by omega))]
    dsimp only [a6]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a5]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memCenter_update_center v z.val]
    dsimp only [a3]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memCenter_update_other (Or.inl (by omega))]
    dsimp only [a1]; rw [memCenter_update_other (Or.inl (by omega))]
  have hdeg : memDeg baseC n a7 = Function.update (memDeg baseC n m) z (memDeg baseC n m z + 1) := by
    dsimp only [a7]; rw [p6, v6, memDeg_update_deg z _]
    dsimp only [a6]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a5]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a3]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a1]; rw [memDeg_update_other (Or.inl (by omega))]
  have ⟨hpack', hrank'⟩ := improve_case2 hf hinv.packing hvC hv0 hrz1 hdeg_lt5
  have hkeep : ∀ a, a ≠ rPtr → a ≠ rDegZ → a < baseC + 2 * n → a7 a = m a := fun a ha1 ha2 ha3 => by
    dsimp only [a7]; rw [p6, Function.update_of_ne (by omega)]
    dsimp only [a6]; rw [Function.update_of_ne ha1]
    dsimp only [a5]; rw [Function.update_of_ne ha2]
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega)]
    dsimp only [a3]; rw [Function.update_of_ne ha1]
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega)]
    dsimp only [a1]; rw [Function.update_of_ne ha1]
  have ha7_inv : MachineInv n baseC G C f a7 :=
    machineInv_of_array_updates hinv
      (fun a ha => hkeep a (by rcases ha with h | rfl | rfl <;> omega)
        (by rcases ha with h | rfl | rfl <;> omega) (by rcases ha with h | rfl | rfl <;> omega))
      (fun a _ ha2 => hkeep a (by omega) (by omega) ha2)
      (by rw [hrole, hcent, hdeg]; exact hpack')
  refine ⟨a7, _, exec_seq a1e (exec_seq a2e (exec_seq a3e (exec_seq a4e (exec_seq a5e (exec_seq a6e a7e))))),
    by omega, ha7_inv, by rw [hkeep rLoop (by decide) (by decide) (by omega), hLoop], ?_⟩
  rw [hrole, hcent]; exact hrank'

private theorem exec_case3 {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (h3b : HasCodeAt P base (case3Stmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1)
    {v : Fin n} (hvC : v ∈ C) (hv_eq : m rV = v.val) (hz_eq : m rZVert = (f v).val)
    (hv0 : memRole baseC n m v = 0) (hrz1 : memRole baseC n m (f v) = 1)
    (hdeg5 : memDeg baseC n m (f v) = 5) :
    ∃ m' t, Exec P rZ base case3Stmt m m' t ∧ t ≤ 30 * n + 20 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      packingRank C f (memRole baseC n m') (memCenter baseC n m') <
        packingRank C f (memRole baseC n m) (memCenter baseC n m) := by
  set z := f v
  have hlo := hinv.hbase_lo
  have hvv_lt : v.val < n := v.isLt
  unfold case3Stmt seqList at h3b ⊢
  have c1 := hasCodeAt_seq_left h3b; have cr1 := hasCodeAt_seq_right h3b
  have c2 := hasCodeAt_seq_left cr1; have cr2 := hasCodeAt_seq_right cr1
  have c3 := hasCodeAt_seq_left cr2; have cr3 := hasCodeAt_seq_right cr2
  have c4 := hasCodeAt_seq_left cr3; have cr4 := hasCodeAt_seq_right cr3
  have c5 := hasCodeAt_seq_left cr4; have cr5 := hasCodeAt_seq_right cr4
  have c6 := hasCodeAt_seq_left cr5; have c7 := hasCodeAt_seq_right cr5
  obtain ⟨m9, tw, w, ew, htw, hm9_inv, hm9_loop, hm9_v, hm9_z, hm9_w, hm9_hi,
    hwC, hwr, hwc, hwf⟩ :=
    exec_findBadLeaf hf c1 hinv hLoop hvC hv_eq hv0 hz_eq hrz1 hdeg5
  have hm9_role_eq : memRole baseC n m9 = memRole baseC n m := by funext u; exact hm9_hi _ (by omega)
  have hm9_cent_eq : memCenter baseC n m9 = memCenter baseC n m := by funext u; exact hm9_hi _ (by omega)
  have hm9_deg_eq : memDeg baseC n m9 = memDeg baseC n m := by funext u; exact hm9_hi _ (by omega)
  have hwv_lt : w.val < n := w.isLt
  have a1e := exec_add c2 m9; set a1 := Function.update m9 rPtr (m9 rBaseRole + m9 rW)
  have a2e := exec_store c3 a1; set a2 := Function.update a1 (a1 rPtr) (a1 rZ)
  have a3e := exec_add c4 a2; set a3 := Function.update a2 rPtr (a2 rBaseRole + a2 rV)
  have a4e := exec_store c5 a3; set a4 := Function.update a3 (a3 rPtr) (a3 rTwo)
  have a5e := exec_add c6 a4; set a5 := Function.update a4 rPtr (a4 rBaseCenter + a4 rV)
  have a6e := exec_store c7 a5; set a6 := Function.update a5 (a5 rPtr) (a5 rZVert)
  have p1 : a1 rPtr = baseC + 2 * n + w.val := by simp [a1, hm9_inv.reg_BaseRole, hm9_w]
  have v1 : a1 rZ = 0 := by simp [a1, hm9_inv.reg_Z]
  have k2 : ∀ r, r < 26 → r ≠ rPtr → a2 r = m9 r := fun r hr1 hr2 => by
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + w.val)]
    dsimp only [a1]; rw [Function.update_of_ne hr2]
  have p3 : a3 rPtr = baseC + 2 * n + v.val := by
    simp only [a3, Function.update_self, k2 rBaseRole (by omega) (by decide),
      k2 rV (by omega) (by decide), hm9_inv.reg_BaseRole, hm9_v]
  have v3 : a3 rTwo = 2 := by
    simp only [a3, Function.update_of_ne (by decide : rTwo ≠ rPtr),
      k2 rTwo (by omega) (by decide), hm9_inv.reg_Two]
  have k4 : ∀ r, r < 26 → r ≠ rPtr → a4 r = m9 r := fun r hr1 hr2 => by
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + v.val)]
    dsimp only [a3]; rw [Function.update_of_ne hr2, k2 r hr1 hr2]
  have p5 : a5 rPtr = baseC + 3 * n + v.val := by
    simp only [a5, Function.update_self, k4 rBaseCenter (by omega) (by decide),
      k4 rV (by omega) (by decide), hm9_inv.reg_BaseCenter, hm9_v]
  have v5 : a5 rZVert = z.val := by
    simp only [a5, Function.update_of_ne (by decide : rZVert ≠ rPtr),
      k4 rZVert (by omega) (by decide), hm9_z, z]
  have hrole : memRole baseC n a6 =
      Function.update (Function.update (memRole baseC n m) w 0) v 2 := by
    dsimp only [a6]; rw [p5, v5, memRole_update_other (Or.inr (by omega))]
    dsimp only [a5]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memRole_update_role v 2]
    dsimp only [a3]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memRole_update_role w 0]
    dsimp only [a1]; rw [memRole_update_other (Or.inl (by omega)), hm9_role_eq]
  have hcent : memCenter baseC n a6 = Function.update (memCenter baseC n m) v z.val := by
    dsimp only [a6]; rw [p5, v5, memCenter_update_center v z.val]
    dsimp only [a5]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memCenter_update_other (Or.inl (by omega))]
    dsimp only [a3]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memCenter_update_other (Or.inl (by omega))]
    dsimp only [a1]; rw [memCenter_update_other (Or.inl (by omega)), hm9_cent_eq]
  have hdeg : memDeg baseC n a6 = memDeg baseC n m := by
    dsimp only [a6]; rw [p5, v5, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a5]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a3]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a1]; rw [memDeg_update_other (Or.inl (by omega)), hm9_deg_eq]
  have ⟨hpack', hrank'⟩ := improve_case3 hf hinv.packing hvC hv0 hrz1 hwC hwr hwc hwf
  have hkeep : ∀ a, a ≠ rPtr → a < baseC + 2 * n → a6 a = m9 a := fun a ha1 ha2 => by
    dsimp only [a6]; rw [p5, Function.update_of_ne (by omega)]
    dsimp only [a5]; rw [Function.update_of_ne ha1]
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega)]
    dsimp only [a3]; rw [Function.update_of_ne ha1]
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega)]
    dsimp only [a1]; rw [Function.update_of_ne ha1]
  have ha6_inv : MachineInv n baseC G C f a6 :=
    machineInv_of_array_updates hm9_inv
      (fun a ha => hkeep a (by rcases ha with h | rfl | rfl <;> omega) (by rcases ha with h | rfl | rfl <;> omega))
      (fun a _ ha2 => hkeep a (by omega) ha2)
      (by rw [hrole, hcent, hdeg]; exact hpack')
  refine ⟨a6, _, exec_seq ew (exec_seq a1e (exec_seq a2e (exec_seq a3e (exec_seq a4e (exec_seq a5e a6e))))),
    by omega, ha6_inv, by rw [hkeep rLoop (by decide) (by omega), hm9_loop], ?_⟩
  rw [hrole, hcent]; exact hrank'

private theorem exec_add_val {P : List Instr} {rz base rDst rA rB val : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.add rDst rA rB)).compile rz base))
    (m : ℕ → ℕ) (hv : m rA + m rB = val) :
    Exec P rz base (.op (.add rDst rA rB)) m (Function.update m rDst val) 1 := by
  rw [← hv]; exact exec_add hc m

private theorem exec_store_val {P : List Instr} {rz base rA rB addr val : ℕ}
    (hc : HasCodeAt P base ((Stmt.op (.store rA rB)).compile rz base))
    (m : ℕ → ℕ) (ha : m rA = addr) (hv : m rB = val) :
    Exec P rz base (.op (.store rA rB)) m (Function.update m addr val) 1 := by
  rw [← ha, ← hv]; exact exec_store hc m

private theorem exec_case4a {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (h4ab : HasCodeAt P base (case4aStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1)
    {v c : Fin n} (hvC : v ∈ C) (hv_eq : m rV = v.val) (hz_eq : m rZVert = (f v).val)
    (hc_eq : m rC = c.val)
    (hv0 : memRole baseC n m v = 0) (hrz2 : memRole baseC n m (f v) = 2)
    (hcz : memCenter baseC n m (f v) = c.val) (hdegc1 : memDeg baseC n m c = 1) :
    ∃ m' t, Exec P rZ base case4aStmt m m' t ∧ t ≤ 20 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      packingRank C f (memRole baseC n m') (memCenter baseC n m') <
        packingRank C f (memRole baseC n m) (memCenter baseC n m) := by
  set z := f v
  have hlo := hinv.hbase_lo
  have hzv_lt : z.val < n := z.isLt
  have hvv_lt : v.val < n := v.isLt
  have hcv_lt : c.val < n := c.isLt
  unfold case4aStmt seqList at h4ab ⊢
  have c1 := hasCodeAt_seq_left h4ab; have cr1 := hasCodeAt_seq_right h4ab
  have c2 := hasCodeAt_seq_left cr1; have cr2 := hasCodeAt_seq_right cr1
  have c3 := hasCodeAt_seq_left cr2; have cr3 := hasCodeAt_seq_right cr2
  have c4 := hasCodeAt_seq_left cr3; have cr4 := hasCodeAt_seq_right cr3
  have c5 := hasCodeAt_seq_left cr4; have cr5 := hasCodeAt_seq_right cr4
  have c6 := hasCodeAt_seq_left cr5; have cr6 := hasCodeAt_seq_right cr5
  have c7 := hasCodeAt_seq_left cr6; have cr7 := hasCodeAt_seq_right cr6
  have c8 := hasCodeAt_seq_left cr7; have cr8 := hasCodeAt_seq_right cr7
  have c9 := hasCodeAt_seq_left cr8; have cr9 := hasCodeAt_seq_right cr8
  have c10 := hasCodeAt_seq_left cr9; have cr10 := hasCodeAt_seq_right cr9
  have c11 := hasCodeAt_seq_left cr10; have cr11 := hasCodeAt_seq_right cr10
  have c12 := hasCodeAt_seq_left cr11; have cr12 := hasCodeAt_seq_right cr11
  have c13 := hasCodeAt_seq_left cr12; have c14 := hasCodeAt_seq_right cr12
  let a1 := Function.update m rPtr (baseC + 2 * n + c.val)
  have a1e : Exec P rZ _ _ m a1 1 := exec_add_val c1 m (by rw [hinv.reg_BaseRole, hc_eq])
  let a2 := Function.update a1 (baseC + 2 * n + c.val) 2
  have a2e : Exec P rZ _ _ a1 a2 1 := exec_store_val c2 a1 (by simp [a1]) (by simp [a1, hinv.reg_Two])
  have k2 : ∀ r, r < 26 → r ≠ rPtr → a2 r = m r := fun r hr1 hr2 => by
    simp [a2, a1, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + c.val), Function.update_of_ne hr2]
  let a3 := Function.update a2 rPtr (baseC + 3 * n + c.val)
  have a3e : Exec P rZ _ _ a2 a3 1 := exec_add_val c3 a2
    (by rw [k2 rBaseCenter (by omega) (by decide), k2 rC (by omega) (by decide), hinv.reg_BaseCenter, hc_eq])
  let a4 := Function.update a3 (baseC + 3 * n + c.val) z.val
  have a4e : Exec P rZ _ _ a3 a4 1 := exec_store_val c4 a3 (by simp [a3])
    (by simp [a3, k2 rZVert (by omega) (by decide), hz_eq])
  have k4 : ∀ r, r < 26 → r ≠ rPtr → a4 r = m r := fun r hr1 hr2 => by
    simp [a4, a3, Function.update_of_ne (by omega : r ≠ baseC + 3 * n + c.val), Function.update_of_ne hr2, k2 r hr1 hr2]
  let a5 := Function.update a4 rPtr (baseC + 2 * n + z.val)
  have a5e : Exec P rZ _ _ a4 a5 1 := exec_add_val c5 a4
    (by rw [k4 rBaseRole (by omega) (by decide), k4 rZVert (by omega) (by decide), hinv.reg_BaseRole, hz_eq])
  let a6 := Function.update a5 (baseC + 2 * n + z.val) 1
  have a6e : Exec P rZ _ _ a5 a6 1 := exec_store_val c6 a5 (by simp [a5])
    (by simp [a5, k4 rOne (by omega) (by decide), hinv.reg_One])
  have k6 : ∀ r, r < 26 → r ≠ rPtr → a6 r = m r := fun r hr1 hr2 => by
    simp [a6, a5, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + z.val), Function.update_of_ne hr2, k4 r hr1 hr2]
  let a7 := Function.update a6 rPtr (baseC + 3 * n + z.val)
  have a7e : Exec P rZ _ _ a6 a7 1 := exec_add_val c7 a6
    (by rw [k6 rBaseCenter (by omega) (by decide), k6 rZVert (by omega) (by decide), hinv.reg_BaseCenter, hz_eq])
  let a8 := Function.update a7 (baseC + 3 * n + z.val) z.val
  have a8e : Exec P rZ _ _ a7 a8 1 := exec_store_val c8 a7 (by simp [a7])
    (by simp [a7, k6 rZVert (by omega) (by decide), hz_eq])
  have k8 : ∀ r, r < 26 → r ≠ rPtr → a8 r = m r := fun r hr1 hr2 => by
    simp [a8, a7, Function.update_of_ne (by omega : r ≠ baseC + 3 * n + z.val), Function.update_of_ne hr2, k6 r hr1 hr2]
  let a9 := Function.update a8 rPtr (baseC + 4 * n + z.val)
  have a9e : Exec P rZ _ _ a8 a9 1 := exec_add_val c9 a8
    (by rw [k8 rBaseDeg (by omega) (by decide), k8 rZVert (by omega) (by decide), hinv.reg_BaseDeg, hz_eq])
  let a10 := Function.update a9 (baseC + 4 * n + z.val) 2
  have a10e : Exec P rZ _ _ a9 a10 1 := exec_store_val c10 a9 (by simp [a9])
    (by simp [a9, k8 rTwo (by omega) (by decide), hinv.reg_Two])
  have k10 : ∀ r, r < 26 → r ≠ rPtr → a10 r = m r := fun r hr1 hr2 => by
    simp [a10, a9, Function.update_of_ne (by omega : r ≠ baseC + 4 * n + z.val), Function.update_of_ne hr2, k8 r hr1 hr2]
  let a11 := Function.update a10 rPtr (baseC + 2 * n + v.val)
  have a11e : Exec P rZ _ _ a10 a11 1 := exec_add_val c11 a10
    (by rw [k10 rBaseRole (by omega) (by decide), k10 rV (by omega) (by decide), hinv.reg_BaseRole, hv_eq])
  let a12 := Function.update a11 (baseC + 2 * n + v.val) 2
  have a12e : Exec P rZ _ _ a11 a12 1 := exec_store_val c12 a11 (by simp [a11])
    (by simp [a11, k10 rTwo (by omega) (by decide), hinv.reg_Two])
  have k12 : ∀ r, r < 26 → r ≠ rPtr → a12 r = m r := fun r hr1 hr2 => by
    simp [a12, a11, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + v.val), Function.update_of_ne hr2, k10 r hr1 hr2]
  let a13 := Function.update a12 rPtr (baseC + 3 * n + v.val)
  have a13e : Exec P rZ _ _ a12 a13 1 := exec_add_val c13 a12
    (by rw [k12 rBaseCenter (by omega) (by decide), k12 rV (by omega) (by decide), hinv.reg_BaseCenter, hv_eq])
  let a14 := Function.update a13 (baseC + 3 * n + v.val) z.val
  have a14e : Exec P rZ _ _ a13 a14 1 := exec_store_val c14 a13 (by simp [a13])
    (by simp [a13, k12 rZVert (by omega) (by decide), hz_eq])
  have hrole : memRole baseC n a14 =
      Function.update (Function.update (Function.update (memRole baseC n m) c 2) z 1) v 2 := by
    dsimp only [a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
    rw [memRole_update_other (Or.inr (by omega)), memRole_update_other (Or.inl (by omega)),
        memRole_update_role v 2, memRole_update_other (Or.inl (by omega)),
        memRole_update_other (Or.inr (by omega)), memRole_update_other (Or.inl (by omega)),
        memRole_update_other (Or.inr (by omega)), memRole_update_other (Or.inl (by omega)),
        memRole_update_role z 1, memRole_update_other (Or.inl (by omega)),
        memRole_update_other (Or.inr (by omega)), memRole_update_other (Or.inl (by omega)),
        memRole_update_role c 2, memRole_update_other (Or.inl (by omega))]
  have hcent : memCenter baseC n a14 =
      Function.update (Function.update (Function.update (memCenter baseC n m) c z.val) z z.val) v z.val := by
    dsimp only [a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
    rw [memCenter_update_center v z.val, memCenter_update_other (Or.inl (by omega)),
        memCenter_update_other (Or.inl (by omega)), memCenter_update_other (Or.inl (by omega)),
        memCenter_update_other (Or.inr (by omega)), memCenter_update_other (Or.inl (by omega)),
        memCenter_update_center z z.val, memCenter_update_other (Or.inl (by omega)),
        memCenter_update_other (Or.inl (by omega)), memCenter_update_other (Or.inl (by omega)),
        memCenter_update_center c z.val, memCenter_update_other (Or.inl (by omega)),
        memCenter_update_other (Or.inl (by omega)), memCenter_update_other (Or.inl (by omega))]
  have hdeg : memDeg baseC n a14 = Function.update (memDeg baseC n m) z 2 := by
    dsimp only [a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
    rw [memDeg_update_other (Or.inl (by omega)), memDeg_update_other (Or.inl (by omega)),
        memDeg_update_other (Or.inl (by omega)), memDeg_update_other (Or.inl (by omega)),
        memDeg_update_deg z 2, memDeg_update_other (Or.inl (by omega)),
        memDeg_update_other (Or.inl (by omega)), memDeg_update_other (Or.inl (by omega)),
        memDeg_update_other (Or.inl (by omega)), memDeg_update_other (Or.inl (by omega)),
        memDeg_update_other (Or.inl (by omega)), memDeg_update_other (Or.inl (by omega)),
        memDeg_update_other (Or.inl (by omega)), memDeg_update_other (Or.inl (by omega))]
  have ⟨hpack', hrank'⟩ := improve_case4a hf hinv.packing hvC hv0 hrz2 hcz hdegc1
  have hkeep : ∀ a, a ≠ rPtr → a < baseC + 2 * n → a14 a = m a := fun a ha1 ha2 => by
    dsimp only [a14, a13, a12, a11, a10, a9, a8, a7, a6, a5, a4, a3, a2, a1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne ha1,
        Function.update_of_ne (by omega), Function.update_of_ne ha1,
        Function.update_of_ne (by omega), Function.update_of_ne ha1,
        Function.update_of_ne (by omega), Function.update_of_ne ha1,
        Function.update_of_ne (by omega), Function.update_of_ne ha1,
        Function.update_of_ne (by omega), Function.update_of_ne ha1,
        Function.update_of_ne (by omega), Function.update_of_ne ha1]
  have ha14_inv : MachineInv n baseC G C f a14 :=
    machineInv_of_array_updates hinv
      (fun a ha => hkeep a (by rcases ha with h | rfl | rfl <;> omega) (by rcases ha with h | rfl | rfl <;> omega))
      (fun a _ ha2 => hkeep a (by omega) ha2)
      (by rw [hrole, hcent, hdeg]; exact hpack')
  refine ⟨a14, _, exec_seq a1e (exec_seq a2e (exec_seq a3e (exec_seq a4e (exec_seq a5e (exec_seq a6e
    (exec_seq a7e (exec_seq a8e (exec_seq a9e (exec_seq a10e (exec_seq a11e
      (exec_seq a12e (exec_seq a13e a14e)))))))))))), by omega,
    ha14_inv, by rw [hkeep rLoop (by decide) (by omega), hLoop], ?_⟩
  rw [hrole, hcent]; exact hrank'

private theorem exec_case4b {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (h4bb : HasCodeAt P base (case4bStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1)
    {v c : Fin n} (hvC : v ∈ C) (hv_eq : m rV = v.val) (hz_eq : m rZVert = (f v).val)
    (hc_eq : m rC = c.val) (htmp_eq : m rTmp = memDeg baseC n m c - 1)
    (hv0 : memRole baseC n m v = 0) (hrz2 : memRole baseC n m (f v) = 2)
    (hcz : memCenter baseC n m (f v) = c.val) (hdegc_ge2 : 2 ≤ memDeg baseC n m c) :
    ∃ m' t, Exec P rZ base case4bStmt m m' t ∧ t ≤ 16 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      packingRank C f (memRole baseC n m') (memCenter baseC n m') <
        packingRank C f (memRole baseC n m) (memCenter baseC n m) := by
  set z := f v
  have hlo := hinv.hbase_lo
  have hzv_lt : z.val < n := z.isLt
  have hvv_lt : v.val < n := v.isLt
  have hcv_lt : c.val < n := c.isLt
  unfold case4bStmt seqList at h4bb ⊢
  have c1 := hasCodeAt_seq_left h4bb; have cr1 := hasCodeAt_seq_right h4bb
  have c2 := hasCodeAt_seq_left cr1; have cr2 := hasCodeAt_seq_right cr1
  have c3 := hasCodeAt_seq_left cr2; have cr3 := hasCodeAt_seq_right cr2
  have c4 := hasCodeAt_seq_left cr3; have cr4 := hasCodeAt_seq_right cr3
  have c5 := hasCodeAt_seq_left cr4; have cr5 := hasCodeAt_seq_right cr4
  have c6 := hasCodeAt_seq_left cr5; have cr6 := hasCodeAt_seq_right cr5
  have c7 := hasCodeAt_seq_left cr6; have cr7 := hasCodeAt_seq_right cr6
  have c8 := hasCodeAt_seq_left cr7; have cr8 := hasCodeAt_seq_right cr7
  have c9 := hasCodeAt_seq_left cr8; have cr9 := hasCodeAt_seq_right cr8
  have c10 := hasCodeAt_seq_left cr9; have cr10 := hasCodeAt_seq_right cr9
  have c11 := hasCodeAt_seq_left cr10; have c12 := hasCodeAt_seq_right cr10
  have a1e := exec_add c1 m; set a1 := Function.update m rPtr (m rBaseDeg + m rC)
  have a2e := exec_store c2 a1; set a2 := Function.update a1 (a1 rPtr) (a1 rTmp)
  have a3e := exec_add c3 a2; set a3 := Function.update a2 rPtr (a2 rBaseRole + a2 rZVert)
  have a4e := exec_store c4 a3; set a4 := Function.update a3 (a3 rPtr) (a3 rOne)
  have a5e := exec_add c5 a4; set a5 := Function.update a4 rPtr (a4 rBaseCenter + a4 rZVert)
  have a6e := exec_store c6 a5; set a6 := Function.update a5 (a5 rPtr) (a5 rZVert)
  have a7e := exec_add c7 a6; set a7 := Function.update a6 rPtr (a6 rBaseDeg + a6 rZVert)
  have a8e := exec_store c8 a7; set a8 := Function.update a7 (a7 rPtr) (a7 rOne)
  have a9e := exec_add c9 a8; set a9 := Function.update a8 rPtr (a8 rBaseRole + a8 rV)
  have a10e := exec_store c10 a9; set a10 := Function.update a9 (a9 rPtr) (a9 rTwo)
  have a11e := exec_add c11 a10; set a11 := Function.update a10 rPtr (a10 rBaseCenter + a10 rV)
  have a12e := exec_store c12 a11; set a12 := Function.update a11 (a11 rPtr) (a11 rZVert)
  have p1 : a1 rPtr = baseC + 4 * n + c.val := by simp [a1, hinv.reg_BaseDeg, hc_eq]
  have v1 : a1 rTmp = memDeg baseC n m c - 1 := by simp [a1, htmp_eq]
  have k2 : ∀ r, r < 26 → r ≠ rPtr → a2 r = m r := fun r hr1 hr2 => by
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega : r ≠ baseC + 4 * n + c.val)]
    dsimp only [a1]; rw [Function.update_of_ne hr2]
  have p3 : a3 rPtr = baseC + 2 * n + z.val := by
    simp only [a3, Function.update_self, k2 rBaseRole (by omega) (by decide),
      k2 rZVert (by omega) (by decide), hinv.reg_BaseRole, hz_eq]
  have v3 : a3 rOne = 1 := by
    simp only [a3, Function.update_of_ne (by decide : rOne ≠ rPtr),
      k2 rOne (by omega) (by decide), hinv.reg_One]
  have k4 : ∀ r, r < 26 → r ≠ rPtr → a4 r = m r := fun r hr1 hr2 => by
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + z.val)]
    dsimp only [a3]; rw [Function.update_of_ne hr2, k2 r hr1 hr2]
  have p5 : a5 rPtr = baseC + 3 * n + z.val := by
    simp only [a5, Function.update_self, k4 rBaseCenter (by omega) (by decide),
      k4 rZVert (by omega) (by decide), hinv.reg_BaseCenter, hz_eq]
  have v5 : a5 rZVert = z.val := by
    simp only [a5, Function.update_of_ne (by decide : rZVert ≠ rPtr),
      k4 rZVert (by omega) (by decide), hz_eq]
  have k6 : ∀ r, r < 26 → r ≠ rPtr → a6 r = m r := fun r hr1 hr2 => by
    dsimp only [a6]; rw [p5, Function.update_of_ne (by omega : r ≠ baseC + 3 * n + z.val)]
    dsimp only [a5]; rw [Function.update_of_ne hr2, k4 r hr1 hr2]
  have p7 : a7 rPtr = baseC + 4 * n + z.val := by
    simp only [a7, Function.update_self, k6 rBaseDeg (by omega) (by decide),
      k6 rZVert (by omega) (by decide), hinv.reg_BaseDeg, hz_eq]
  have v7 : a7 rOne = 1 := by
    simp only [a7, Function.update_of_ne (by decide : rOne ≠ rPtr),
      k6 rOne (by omega) (by decide), hinv.reg_One]
  have k8 : ∀ r, r < 26 → r ≠ rPtr → a8 r = m r := fun r hr1 hr2 => by
    dsimp only [a8]; rw [p7, Function.update_of_ne (by omega : r ≠ baseC + 4 * n + z.val)]
    dsimp only [a7]; rw [Function.update_of_ne hr2, k6 r hr1 hr2]
  have p9 : a9 rPtr = baseC + 2 * n + v.val := by
    simp only [a9, Function.update_self, k8 rBaseRole (by omega) (by decide),
      k8 rV (by omega) (by decide), hinv.reg_BaseRole, hv_eq]
  have v9 : a9 rTwo = 2 := by
    simp only [a9, Function.update_of_ne (by decide : rTwo ≠ rPtr),
      k8 rTwo (by omega) (by decide), hinv.reg_Two]
  have k10 : ∀ r, r < 26 → r ≠ rPtr → a10 r = m r := fun r hr1 hr2 => by
    dsimp only [a10]; rw [p9, Function.update_of_ne (by omega : r ≠ baseC + 2 * n + v.val)]
    dsimp only [a9]; rw [Function.update_of_ne hr2, k8 r hr1 hr2]
  have p11 : a11 rPtr = baseC + 3 * n + v.val := by
    simp only [a11, Function.update_self, k10 rBaseCenter (by omega) (by decide),
      k10 rV (by omega) (by decide), hinv.reg_BaseCenter, hv_eq]
  have v11 : a11 rZVert = z.val := by
    simp only [a11, Function.update_of_ne (by decide : rZVert ≠ rPtr),
      k10 rZVert (by omega) (by decide), hz_eq]
  have hrole : memRole baseC n a12 =
      Function.update (Function.update (memRole baseC n m) z 1) v 2 := by
    dsimp only [a12]; rw [p11, v11, memRole_update_other (Or.inr (by omega))]
    dsimp only [a11]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a10]; rw [p9, v9, memRole_update_role v 2]
    dsimp only [a9]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a8]; rw [p7, v7, memRole_update_other (Or.inr (by omega))]
    dsimp only [a7]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a6]; rw [p5, v5, memRole_update_other (Or.inr (by omega))]
    dsimp only [a5]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memRole_update_role z 1]
    dsimp only [a3]; rw [memRole_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memRole_update_other (Or.inr (by omega))]
    dsimp only [a1]; rw [memRole_update_other (Or.inl (by omega))]
  have hcent : memCenter baseC n a12 =
      Function.update (Function.update (memCenter baseC n m) z z.val) v z.val := by
    dsimp only [a12]; rw [p11, v11, memCenter_update_center v z.val]
    dsimp only [a11]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a10]; rw [p9, v9, memCenter_update_other (Or.inl (by omega))]
    dsimp only [a9]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a8]; rw [p7, v7, memCenter_update_other (Or.inr (by omega))]
    dsimp only [a7]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a6]; rw [p5, v5, memCenter_update_center z z.val]
    dsimp only [a5]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memCenter_update_other (Or.inl (by omega))]
    dsimp only [a3]; rw [memCenter_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memCenter_update_other (Or.inr (by omega))]
    dsimp only [a1]; rw [memCenter_update_other (Or.inl (by omega))]
  have hdeg : memDeg baseC n a12 =
      Function.update (Function.update (memDeg baseC n m) c (memDeg baseC n m c - 1)) z 1 := by
    dsimp only [a12]; rw [p11, v11, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a11]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a10]; rw [p9, v9, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a9]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a8]; rw [p7, v7, memDeg_update_deg z 1]
    dsimp only [a7]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a6]; rw [p5, v5, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a5]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a4]; rw [p3, v3, memDeg_update_other (Or.inl (by omega))]
    dsimp only [a3]; rw [memDeg_update_other (Or.inl (by omega))]
    dsimp only [a2]; rw [p1, v1, memDeg_update_deg c _]
    dsimp only [a1]; rw [memDeg_update_other (Or.inl (by omega))]
  have ⟨hpack', hrank'⟩ := improve_case4b hf hinv.packing hvC hv0 hrz2 hcz hdegc_ge2
  have hkeep : ∀ a, a ≠ rPtr → a < baseC + 2 * n → a12 a = m a := fun a ha1 ha2 => by
    dsimp only [a12]; rw [p11, Function.update_of_ne (by omega)]
    dsimp only [a11]; rw [Function.update_of_ne ha1]
    dsimp only [a10]; rw [p9, Function.update_of_ne (by omega)]
    dsimp only [a9]; rw [Function.update_of_ne ha1]
    dsimp only [a8]; rw [p7, Function.update_of_ne (by omega)]
    dsimp only [a7]; rw [Function.update_of_ne ha1]
    dsimp only [a6]; rw [p5, Function.update_of_ne (by omega)]
    dsimp only [a5]; rw [Function.update_of_ne ha1]
    dsimp only [a4]; rw [p3, Function.update_of_ne (by omega)]
    dsimp only [a3]; rw [Function.update_of_ne ha1]
    dsimp only [a2]; rw [p1, Function.update_of_ne (by omega)]
    dsimp only [a1]; rw [Function.update_of_ne ha1]
  have ha12_inv : MachineInv n baseC G C f a12 :=
    machineInv_of_array_updates hinv
      (fun a ha => hkeep a (by rcases ha with h | rfl | rfl <;> omega) (by rcases ha with h | rfl | rfl <;> omega))
      (fun a _ ha2 => hkeep a (by omega) ha2)
      (by rw [hrole, hcent, hdeg]; exact hpack')
  refine ⟨a12, _, exec_seq a1e (exec_seq a2e (exec_seq a3e (exec_seq a4e (exec_seq a5e (exec_seq a6e
    (exec_seq a7e (exec_seq a8e (exec_seq a9e (exec_seq a10e (exec_seq a11e a12e)))))))))),
    by omega, ha12_inv, by rw [hkeep rLoop (by decide) (by omega), hLoop], ?_⟩
  rw [hrole, hcent]; exact hrank'

private theorem exec_improve {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (hc : HasCodeAt P base (improveStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) (hLoop : m rLoop = 1)
    {v : Fin n} (hvC : v ∈ C) (hv_eq : m rV = v.val) (hv0 : memRole baseC n m v = 0) :
    ∃ m' t, Exec P rZ base improveStmt m m' t ∧ t ≤ 30 * n + 60 ∧
      MachineInv n baseC G C f m' ∧ m' rLoop = 1 ∧
      packingRank C f (memRole baseC n m') (memCenter baseC n m') <
        packingRank C f (memRole baseC n m) (memCenter baseC n m) := by
  set z := f v
  have hlo := hinv.hbase_lo
  unfold improveStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
  have hc2 := hasCodeAt_seq_left hcr1; have hcr2 := hasCodeAt_seq_right hcr1
  have hc3 := hasCodeAt_seq_left hcr2; have hcr3 := hasCodeAt_seq_right hcr2
  have hc4 := hasCodeAt_seq_left hcr3; have hc5 := hasCodeAt_seq_right hcr3
  have e1 := exec_add hc1 m; set m1 := Function.update m rPtr (m rBaseF + m rV)
  have e2 := exec_load hc2 m1; set m2 := Function.update m1 rZVert (m1 (m1 rPtr))
  have e3 := exec_add hc3 m2; set m3 := Function.update m2 rPtr (m2 rBaseRole + m2 rZVert)
  have e4 := exec_load hc4 m3; set m4 := Function.update m3 rRoleZ (m3 (m3 rPtr))
  have hm1_ptr : m1 rPtr = baseC + n + v.val := by simp [m1, hinv.reg_BaseF, hv_eq]
  have hm2_z : m2 rZVert = z.val := by
    dsimp only [m2]; rw [Function.update_self, hm1_ptr]
    dsimp only [m1]; rw [Function.update_of_ne (by omega : baseC + n + v.val ≠ rPtr)]
    exact hinv.arr_F v
  have hm2_br : m2 rBaseRole = baseC + 2 * n := by simp [m2, m1, hinv.reg_BaseRole]
  have hm3_ptr : m3 rPtr = baseC + 2 * n + z.val := by
    simp only [m3, Function.update_self, hm2_br, hm2_z]
  have hm4_inv : MachineInv n baseC G C f m4 :=
    machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch
      (machineInv_update_scratch hinv (by simp)) (by simp)) (by simp)) (by simp)
  have hm4_hi : ∀ a, 51 ≤ a → m4 a = m a := fun a ha => by
    simp only [m4, m3, m2, m1,
      Function.update_of_ne (by omega : a ≠ rRoleZ),
      Function.update_of_ne (by omega : a ≠ rPtr),
      Function.update_of_ne (by omega : a ≠ rZVert)]
  have hm4_roleZ : m4 rRoleZ = memRole baseC n m z := by
    dsimp only [m4]; rw [Function.update_self, hm3_ptr]
    dsimp only [m3, m2, m1]
    rw [Function.update_of_ne (by omega : baseC + 2 * n + z.val ≠ rPtr),
        Function.update_of_ne (by omega : baseC + 2 * n + z.val ≠ rZVert),
        Function.update_of_ne (by omega : baseC + 2 * n + z.val ≠ rPtr)]
    rfl
  have hm4_loop : m4 rLoop = 1 := by simp [m4, m3, m2, m1, hLoop]
  have hm4_v : m4 rV = v.val := by simp [m4, m3, m2, m1, hv_eq]
  have hm4_z : m4 rZVert = z.val := by simp [m4, m3, hm2_z]
  have hm4_role_eq : memRole baseC n m4 = memRole baseC n m := by funext u; exact hm4_hi _ (by omega)
  have hm4_cent_eq : memCenter baseC n m4 = memCenter baseC n m := by funext u; exact hm4_hi _ (by omega)
  by_cases hrz0 : memRole baseC n m z = 0
  · have hm4_rz0 : m4 rRoleZ = 0 := by rw [hm4_roleZ, hrz0]
    obtain ⟨m', tc, ec, htc, hinv', hloop', hrank'⟩ :=
      exec_case1 hf (hasCodeAt_ifz_then hc5) hm4_inv hm4_loop hvC hm4_v hm4_z
        (by rw [hm4_role_eq]; exact hv0) (by rw [hm4_role_eq]; exact hrz0)
    rw [hm4_role_eq, hm4_cent_eq] at hrank'
    exact ⟨m', _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4 (exec_ifz_zero hc5 hm4_rz0 ec)))),
      by omega, hinv', hloop', hrank'⟩
  · have hm4_rznz : m4 rRoleZ ≠ 0 := by rw [hm4_roleZ]; exact hrz0
    have heb := hasCodeAt_ifz_else hc5
    have he1 := hasCodeAt_seq_left heb; have he2 := hasCodeAt_seq_right heb
    have s5 := exec_sub he1 m4; set m5 := Function.update m4 rTmp (m4 rRoleZ - m4 rOne)
    have hm5_inv : MachineInv n baseC G C f m5 := machineInv_update_scratch hm4_inv (by simp)
    have hm5_tmp : m5 rTmp = memRole baseC n m z - 1 := by simp [m5, hm4_roleZ, hm4_inv.reg_One]
    have hm5_loop : m5 rLoop = 1 := by simp [m5, hm4_loop]
    have hm5_v : m5 rV = v.val := by simp [m5, hm4_v]
    have hm5_z : m5 rZVert = z.val := by simp [m5, hm4_z]
    have hm5_hi : ∀ a, 51 ≤ a → m5 a = m a := fun a ha => by
      simp only [m5, Function.update_of_ne (by omega : a ≠ rTmp)]; exact hm4_hi a ha
    by_cases hrz1 : memRole baseC n m z = 1
    · have hm5_t0 : m5 rTmp = 0 := by rw [hm5_tmp, hrz1]
      have hcb := hasCodeAt_ifz_then he2
      have h1 := hasCodeAt_seq_left hcb; have hr1 := hasCodeAt_seq_right hcb
      have h2 := hasCodeAt_seq_left hr1; have hr2 := hasCodeAt_seq_right hr1
      have h3 := hasCodeAt_seq_left hr2; have h4 := hasCodeAt_seq_right hr2
      have s6 := exec_add h1 m5; set m6 := Function.update m5 rPtr (m5 rBaseDeg + m5 rZVert)
      have s7 := exec_load h2 m6; set m7 := Function.update m6 rDegZ (m6 (m6 rPtr))
      have s8 := exec_sub h3 m7; set m8 := Function.update m7 rTmp (m7 rFive - m7 rDegZ)
      have hm6_ptr : m6 rPtr = baseC + 4 * n + z.val := by simp [m6, hm5_inv.reg_BaseDeg, hm5_z]
      have hm7_degZ : m7 rDegZ = memDeg baseC n m z := by
        dsimp only [m7]; rw [Function.update_self, hm6_ptr]
        dsimp only [m6]; rw [Function.update_of_ne (by omega : baseC + 4 * n + z.val ≠ rPtr)]
        exact hm5_hi _ (by omega)
      have hm7_5 : m7 rFive = 5 := by simp [m7, m6, hm5_inv.reg_Five]
      have hm8_tmp : m8 rTmp = 5 - memDeg baseC n m z := by
        simp only [m8, Function.update_self, hm7_5, hm7_degZ]
      have hm8_inv : MachineInv n baseC G C f m8 :=
        machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch hm5_inv
          (by simp)) (by simp)) (by simp)
      have hm8_hi : ∀ a, 51 ≤ a → m8 a = m a := fun a ha => by
        simp only [m8, m7, m6, Function.update_of_ne (by omega : a ≠ rTmp),
          Function.update_of_ne (by omega : a ≠ rDegZ), Function.update_of_ne (by omega : a ≠ rPtr)]
        exact hm5_hi a ha
      have hm8_loop : m8 rLoop = 1 := by simp [m8, m7, m6, hm5_loop]
      have hm8_v : m8 rV = v.val := by simp [m8, m7, m6, hm5_v]
      have hm8_z : m8 rZVert = z.val := by simp [m8, m7, m6, hm5_z]
      have hm8_degZ : m8 rDegZ = memDeg baseC n m z := by simp [m8, hm7_degZ]
      have hm8_role_eq : memRole baseC n m8 = memRole baseC n m := by funext u; exact hm8_hi _ (by omega)
      have hm8_cent_eq : memCenter baseC n m8 = memCenter baseC n m := by funext u; exact hm8_hi _ (by omega)
      have hm8_deg_eq : memDeg baseC n m8 = memDeg baseC n m := by funext u; exact hm8_hi _ (by omega)
      have hdegz_le5 : memDeg baseC n m z ≤ 5 := (hinv.packing.center_deg z hrz1).2.2
      by_cases hdeg5 : memDeg baseC n m z = 5
      · have hm8_t0 : m8 rTmp = 0 := by rw [hm8_tmp, hdeg5]
        obtain ⟨m', tc, ec, htc, hinv', hloop', hrank'⟩ :=
          exec_case3 hf (hasCodeAt_ifz_then h4) hm8_inv hm8_loop hvC hm8_v hm8_z
            (by rw [hm8_role_eq]; exact hv0) (by rw [hm8_role_eq]; exact hrz1)
            (by rw [hm8_deg_eq]; exact hdeg5)
        rw [hm8_role_eq, hm8_cent_eq] at hrank'
        have e_r1 := exec_ifz_zero he2 hm5_t0 (exec_seq s6 (exec_seq s7 (exec_seq s8 (exec_ifz_zero h4 hm8_t0 ec))))
        exact ⟨m', _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4
          (exec_ifz_nz hc5 hm4_rznz (exec_seq s5 e_r1) hinv'.reg_Z)))),
          by omega, hinv', hloop', hrank'⟩
      · have hdeg_lt5 : memDeg baseC n m z < 5 := by omega
        have hm8_tnz : m8 rTmp ≠ 0 := by rw [hm8_tmp]; omega
        obtain ⟨m', tc, ec, htc, hinv', hloop', hrank'⟩ :=
          exec_case2 hf (hasCodeAt_ifz_else h4) hm8_inv hm8_loop hvC hm8_v hm8_z
            (by rw [hm8_deg_eq]; exact hm8_degZ)
            (by rw [hm8_role_eq]; exact hv0) (by rw [hm8_role_eq]; exact hrz1)
            (by rw [hm8_deg_eq]; exact hdeg_lt5)
        rw [hm8_role_eq, hm8_cent_eq] at hrank'
        have e_r1 := exec_ifz_zero he2 hm5_t0
          (exec_seq s6 (exec_seq s7 (exec_seq s8 (exec_ifz_nz h4 hm8_tnz ec hinv'.reg_Z))))
        exact ⟨m', _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4
          (exec_ifz_nz hc5 hm4_rznz (exec_seq s5 e_r1) hinv'.reg_Z)))),
          by omega, hinv', hloop', hrank'⟩
    · have hrz2 : memRole baseC n m z = 2 := by have := hinv.packing.role_le z; omega
      have hm5_tnz : m5 rTmp ≠ 0 := by rw [hm5_tmp, hrz2]; omega
      obtain ⟨c, _, hrc, hcz, _, _⟩ := hinv.packing.leaf_valid z hrz2
      have hdegc_ge1 : 1 ≤ memDeg baseC n m c := (hinv.packing.center_deg c hrc).2.1
      have h4b := hasCodeAt_ifz_else he2
      have h1 := hasCodeAt_seq_left h4b; have hr1 := hasCodeAt_seq_right h4b
      have h2 := hasCodeAt_seq_left hr1; have hr2 := hasCodeAt_seq_right hr1
      have h3 := hasCodeAt_seq_left hr2; have hr3 := hasCodeAt_seq_right hr2
      have h4 := hasCodeAt_seq_left hr3; have hr4 := hasCodeAt_seq_right hr3
      have h5 := hasCodeAt_seq_left hr4; have h6 := hasCodeAt_seq_right hr4
      have s6 := exec_add h1 m5; set m6 := Function.update m5 rPtr (m5 rBaseCenter + m5 rZVert)
      have s7 := exec_load h2 m6; set m7 := Function.update m6 rC (m6 (m6 rPtr))
      have s8 := exec_add h3 m7; set m8 := Function.update m7 rPtr (m7 rBaseDeg + m7 rC)
      have s9 := exec_load h4 m8; set m9 := Function.update m8 rDegC (m8 (m8 rPtr))
      have s10 := exec_sub h5 m9; set m10 := Function.update m9 rTmp (m9 rDegC - m9 rOne)
      have hm6_ptr : m6 rPtr = baseC + 3 * n + z.val := by simp [m6, hm5_inv.reg_BaseCenter, hm5_z]
      have hm7_c : m7 rC = c.val := by
        dsimp only [m7]; rw [Function.update_self, hm6_ptr]
        dsimp only [m6]; rw [Function.update_of_ne (by omega : baseC + 3 * n + z.val ≠ rPtr)]
        exact (hm5_hi _ (by omega)).trans hcz
      have hm7_bd : m7 rBaseDeg = baseC + 4 * n := by simp [m7, m6, hm5_inv.reg_BaseDeg]
      have hm8_ptr : m8 rPtr = baseC + 4 * n + c.val := by
        simp only [m8, Function.update_self, hm7_bd, hm7_c]
      have hm9_degC : m9 rDegC = memDeg baseC n m c := by
        dsimp only [m9]; rw [Function.update_self, hm8_ptr]
        dsimp only [m8, m7, m6]
        rw [Function.update_of_ne (by omega : baseC + 4 * n + c.val ≠ rPtr),
            Function.update_of_ne (by omega : baseC + 4 * n + c.val ≠ rC),
            Function.update_of_ne (by omega : baseC + 4 * n + c.val ≠ rPtr)]
        exact hm5_hi _ (by omega)
      have hm9_one : m9 rOne = 1 := by simp [m9, m8, m7, m6, hm5_inv.reg_One]
      have hm10_tmp : m10 rTmp = memDeg baseC n m c - 1 := by
        simp only [m10, Function.update_self, hm9_degC, hm9_one]
      have hm10_inv : MachineInv n baseC G C f m10 :=
        machineInv_update_scratch (machineInv_update_scratch (machineInv_update_scratch
          (machineInv_update_scratch (machineInv_update_scratch hm5_inv (by simp))
            (by simp)) (by simp)) (by simp)) (by simp)
      have hm10_hi : ∀ a, 51 ≤ a → m10 a = m a := fun a ha => by
        simp only [m10, m9, m8, m7, m6,
          Function.update_of_ne (by omega : a ≠ rTmp), Function.update_of_ne (by omega : a ≠ rDegC),
          Function.update_of_ne (by omega : a ≠ rPtr), Function.update_of_ne (by omega : a ≠ rC)]
        exact hm5_hi a ha
      have hm10_loop : m10 rLoop = 1 := by simp [m10, m9, m8, m7, m6, hm5_loop]
      have hm10_v : m10 rV = v.val := by simp [m10, m9, m8, m7, m6, hm5_v]
      have hm10_z : m10 rZVert = z.val := by simp [m10, m9, m8, m7, m6, hm5_z]
      have hm10_c : m10 rC = c.val := by simp [m10, m9, m8, hm7_c]
      have hm10_role_eq : memRole baseC n m10 = memRole baseC n m := by funext u; exact hm10_hi _ (by omega)
      have hm10_cent_eq : memCenter baseC n m10 = memCenter baseC n m := by funext u; exact hm10_hi _ (by omega)
      have hm10_deg_eq : memDeg baseC n m10 = memDeg baseC n m := by funext u; exact hm10_hi _ (by omega)
      by_cases hdegc1 : memDeg baseC n m c = 1
      · have hm10_t0 : m10 rTmp = 0 := by rw [hm10_tmp, hdegc1]
        obtain ⟨m', tc, ec, htc, hinv', hloop', hrank'⟩ :=
          exec_case4a hf (hasCodeAt_ifz_then h6) hm10_inv hm10_loop hvC hm10_v hm10_z hm10_c
            (by rw [hm10_role_eq]; exact hv0) (by rw [hm10_role_eq]; exact hrz2)
            (by rw [hm10_cent_eq]; exact hcz) (by rw [hm10_deg_eq]; exact hdegc1)
        rw [hm10_role_eq, hm10_cent_eq] at hrank'
        have e_r2 := exec_ifz_nz he2 hm5_tnz
          (exec_seq s6 (exec_seq s7 (exec_seq s8 (exec_seq s9 (exec_seq s10 (exec_ifz_zero h6 hm10_t0 ec))))))
          hinv'.reg_Z
        exact ⟨m', _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4
          (exec_ifz_nz hc5 hm4_rznz (exec_seq s5 e_r2) hinv'.reg_Z)))),
          by omega, hinv', hloop', hrank'⟩
      · have hdegc_ge2 : 2 ≤ memDeg baseC n m c := by omega
        have hm10_tnz : m10 rTmp ≠ 0 := by rw [hm10_tmp]; omega
        obtain ⟨m', tc, ec, htc, hinv', hloop', hrank'⟩ :=
          exec_case4b hf (hasCodeAt_ifz_else h6) hm10_inv hm10_loop hvC hm10_v hm10_z hm10_c
            (by rw [hm10_deg_eq]; exact hm10_tmp)
            (by rw [hm10_role_eq]; exact hv0) (by rw [hm10_role_eq]; exact hrz2)
            (by rw [hm10_cent_eq]; exact hcz) (by rw [hm10_deg_eq]; exact hdegc_ge2)
        rw [hm10_role_eq, hm10_cent_eq] at hrank'
        have e_r2 := exec_ifz_nz he2 hm5_tnz
          (exec_seq s6 (exec_seq s7 (exec_seq s8 (exec_seq s9 (exec_seq s10
            (exec_ifz_nz h6 hm10_tnz ec hinv'.reg_Z))))))
          hinv'.reg_Z
        exact ⟨m', _, exec_seq e1 (exec_seq e2 (exec_seq e3 (exec_seq e4
          (exec_ifz_nz hc5 hm4_rznz (exec_seq s5 e_r2) hinv'.reg_Z)))),
          by omega, hinv', hloop', hrank'⟩

private theorem exec_mainLoop {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hf : IsStarMap G C f)
    (hc : HasCodeAt P base (mainLoopStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m)
    (hrank0 : packingRank C f (memRole baseC n m) (memCenter baseC n m) = 2 * n) :
    ∃ m' t, Exec P rZ base mainLoopStmt m m' t ∧ t ≤ (2 * n + 1) * (50 * n + 80) + 10 ∧
      MachineInv n baseC G C f m' ∧
      IsStarPartition G C (labelBlocks C (memCenter baseC n m')) := by
  unfold mainLoopStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hc2 := hasCodeAt_seq_right hc
  have e1 := exec_const hc1 m; set m1 := Function.update m rLoop 1
  have hm1_inv : MachineInv n baseC G C f m1 := machineInv_update_scratch hinv (by simp)
  have hlo := hinv.hbase_lo
  have hm1_hi : ∀ a, 51 ≤ a → m1 a = m a := fun a ha => by
    simp only [m1, Function.update_of_ne (by omega : a ≠ rLoop)]
  have hm1_rank : packingRank C f (memRole baseC n m1) (memCenter baseC n m1) = 2 * n := by
    have h1 : memRole baseC n m1 = memRole baseC n m := by funext u; exact hm1_hi _ (by omega)
    have h2 : memCenter baseC n m1 = memCenter baseC n m := by funext u; exact hm1_hi _ (by omega)
    rw [h1, h2]; exact hrank0
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    MachineInv n baseC G C f st ∧
    (st rLoop = 0 ∨ st rLoop = 1) ∧
    (st rLoop = 0 → ∀ u ∈ C, memRole baseC n st u ≠ 0)
  let rankFn : (ℕ → ℕ) → ℕ := fun st =>
    if st rLoop = 0 then 0 else packingRank C f (memRole baseC n st) (memCenter baseC n st) + 1
  have hInv1 : Inv m1 := ⟨hm1_inv, Or.inr (by simp [m1]), fun h => by simp [m1] at h⟩
  obtain ⟨m2, tw, ew, htw, ⟨m2_inv, _, m2_done⟩, m2_loop0⟩ :=
    exec_whileNZ hc2 Inv rankFn (50 * n + 75) (by
      intro st ⟨sinv, sLoop_or, _⟩ sLoop_nz
      have sLoop1 : st rLoop = 1 := by omega
      have hbc := hasCodeAt_while_body hc2
      have hb1 := hasCodeAt_seq_left hbc; have hb2 := hasCodeAt_seq_right hbc
      obtain ⟨sm, tf, ef, htf, sm_inv, sm_loop, sm_hi, sm_res⟩ :=
        exec_findUncovered hb1 sinv sLoop1
      have hsm_role : memRole baseC n sm = memRole baseC n st := by funext u; exact sm_hi _ (by omega)
      have hsm_cent : memCenter baseC n sm = memCenter baseC n st := by funext u; exact sm_hi _ (by omega)
      rcases sm_res with ⟨hf0, hfull⟩ | ⟨hf1, v, hv_eq, hvC, hv0⟩
      · have et := exec_const (hasCodeAt_ifz_then hb2) sm
        set sm1 := Function.update sm rLoop 0
        have sm1_inv : MachineInv n baseC G C f sm1 := machineInv_update_scratch sm_inv (by simp)
        have hsm1_role : memRole baseC n sm1 = memRole baseC n st := by
          funext u; simp only [memRole, sm1, Function.update_of_ne (by omega : baseC + 2 * n + u.val ≠ rLoop)]
          exact sm_hi _ (by omega)
        have e_if := exec_ifz_zero hb2 hf0 et
        refine ⟨sm1, tf + (1 + 1), exec_seq ef e_if, by omega,
          ⟨sm1_inv, Or.inl (by simp [sm1]), fun _ u huC => by rw [hsm1_role]; exact hfull u huC⟩,
          sm1_inv.reg_Z, ?_⟩
        simp only [rankFn, sLoop1, sm1, Function.update_self, Nat.one_ne_zero, ↓reduceIte]
        omega
      · obtain ⟨sm2, ti, ei, hti, sm2_inv, sm2_loop, hrank_lt⟩ :=
          exec_improve hf (hasCodeAt_ifz_else hb2) sm_inv sm_loop hvC hv_eq (by rw [hsm_role]; exact hv0)
        have e_if := exec_ifz_nz hb2 (by omega) ei sm2_inv.reg_Z
        refine ⟨sm2, tf + (1 + ti + 1), exec_seq ef e_if, by omega,
          ⟨sm2_inv, Or.inr sm2_loop, fun h => by omega⟩,
          sm2_inv.reg_Z, ?_⟩
        simp only [rankFn, sLoop1, sm2_loop, Nat.one_ne_zero, ↓reduceIte]
        rw [hsm_role, hsm_cent] at hrank_lt
        omega) (2 * n + 1) m1 hInv1 (by simp [rankFn, m1, hm1_rank])
  have hpart : IsStarPartition G C (labelBlocks C (memCenter baseC n m2)) :=
    isStarPartition_of_full hf m2_inv.packing (m2_done m2_loop0)
  refine ⟨m2, 1 + tw, exec_seq e1 ew, ?_, m2_inv, hpart⟩
  have hmul : (2 * n + 1) * (50 * n + 75 + 2) ≤ (2 * n + 1) * (50 * n + 80) :=
    Nat.mul_le_mul_left (2 * n + 1) (by omega)
  omega

/-! #### 4. Copy Output (`copyOutputStmt`) -/

private theorem exec_copyDown :
    ∀ (k : ℕ) {P : List Instr} {base baseCenter : ℕ}
      (hc : HasCodeAt P base ((copyDownStmt k).compile rZ base))
      {m : ℕ → ℕ}
      (hbase : k + 1 < baseCenter)
      (h1 : 1 ≤ k → m 1 = baseCenter + k)
      (h0 : m 0 = 1),
      ∃ m' t, Exec P rZ base (copyDownStmt k) m m' t ∧ t ≤ 2 * k ∧
        m' 0 = 1 ∧
        (1 ≤ k → m' 1 = baseCenter + 1) ∧
        (∀ j, 2 ≤ j → j ≤ k → m' j = m (baseCenter + j)) ∧
        (∀ j, k < j → m' j = m j) := by
  intro k
  induction k with
  | zero =>
    intro P base baseCenter hc m hbase h1 h0
    exact ⟨m, 0, exec_nop m, by omega, h0, fun h => by omega, fun j hj1 hj2 => by omega, fun _ _ => rfl⟩
  | succ k' ih =>
    cases k' with
    | zero =>
      intro P base baseCenter hc m hbase h1 h0
      exact ⟨m, 0, exec_nop m, by omega, h0, fun _ => h1 (by omega),
        fun j hj1 hj2 => by omega, fun _ _ => rfl⟩
    | succ k =>
      intro P base baseCenter hc m hbase h1 h0
      unfold copyDownStmt seqList at hc ⊢
      have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
      have hc2 := hasCodeAt_seq_left hcr1; have hc3 := hasCodeAt_seq_right hcr1
      have e1 := exec_load hc1 m; set m1 := Function.update m (k + 2) (m (m 1))
      have e2 := exec_sub hc2 m1; set m2 := Function.update m1 1 (m1 1 - m1 0)
      have hm_1 : m 1 = baseCenter + (k + 2) := h1 (by omega)
      have hm2_0 : m2 0 = 1 := by simp [m2, m1, h0]
      have hm2_1 : m2 1 = baseCenter + (k + 1) := by
        simp [m2, m1, hm_1, h0]
      have hm2_ge : ∀ j, k + 2 < j → m2 j = m j := fun j hj => by
        simp [m2, m1, Function.update_of_ne (by omega : j ≠ 1),
          Function.update_of_ne (by omega : j ≠ k + 2)]
      have hm2_k2 : m2 (k + 2) = m (baseCenter + (k + 2)) := by
        simp [m2, m1, hm_1]
      obtain ⟨m3, tr, er, htr, hm3_0, hm3_1, hm3_lo, hm3_hi⟩ :=
        ih hc3 (by omega) (fun _ => hm2_1) hm2_0
      refine ⟨m3, 1 + (1 + tr), exec_seq e1 (exec_seq e2 er), by omega, hm3_0,
        fun _ => hm3_1 (by omega), ?_, ?_⟩
      · intro j hj1 hj2
        by_cases hjeq : j = k + 2
        · subst hjeq
          rw [hm3_hi (k + 2) (by omega), hm2_k2]
        · have hjle : j ≤ k + 1 := by omega
          rw [hm3_lo j hj1 hjle, hm2_ge (baseCenter + j) (by omega)]
      · intro j hj
        rw [hm3_hi j (by omega), hm2_ge j hj]

private theorem exec_copyOutput {P : List Instr} {base n baseC : ℕ}
    {G : SimpleGraph (Fin n)} {C : Finset (Fin n)} {f : Fin n → Fin n}
    (hc : HasCodeAt P base (copyOutputStmt.compile rZ base))
    {m : ℕ → ℕ} (hinv : MachineInv n baseC G C f m) :
    ∃ m' t, Exec P rZ base copyOutputStmt m m' t ∧ t ≤ 10 * n + 100 ∧
      OutputIs m' (tabulate (memCenter baseC n m)) := by
  set baseCenter := baseC + 3 * n
  have hn := hinv.hn
  have hlo := hinv.hbase_lo
  have hge := hinv.hbase_ge
  have hbc_gt_n : n < baseCenter := by
    have : n ≤ n * n := Nat.le_mul_self n
    omega
  have hbc_gt_26 : 26 < baseCenter := by omega
  unfold copyOutputStmt seqList at hc ⊢
  have hc1 := hasCodeAt_seq_left hc; have hcr1 := hasCodeAt_seq_right hc
  have hc2 := hasCodeAt_seq_left hcr1; have hcr2 := hasCodeAt_seq_right hcr1
  have hc3 := hasCodeAt_seq_left hcr2; have hcr3 := hasCodeAt_seq_right hcr2
  have hc4 := hasCodeAt_seq_left hcr3; have hcr4 := hasCodeAt_seq_right hcr3
  have hc5 := hasCodeAt_seq_left hcr4; have hcr5 := hasCodeAt_seq_right hcr4
  have hc6 := hasCodeAt_seq_left hcr5; have hcr6 := hasCodeAt_seq_right hcr5
  have hc7 := hasCodeAt_seq_left hcr6; have hcr7 := hasCodeAt_seq_right hcr6
  have hc8 := hasCodeAt_seq_left hcr7; have hcr8 := hasCodeAt_seq_right hcr7
  have hc9 := hasCodeAt_seq_left hcr8; have hc10 := hasCodeAt_seq_right hcr8
  have e1 := exec_const hc1 m; set m1 := Function.update m rI 26
  have e2 := exec_sub hc2 m1; set m2 := Function.update m1 rRem (m1 rN - m1 rI)
  let Inv : (ℕ → ℕ) → Prop := fun st =>
    st rZ = 0 ∧ st rOne = 1 ∧ st rBaseCenter = baseCenter ∧
    26 ≤ st rI ∧ st rI + st rRem = max n 26 ∧
    (∀ k, 26 ≤ k → k < st rI → st k = m (baseCenter + k)) ∧
    (∀ a, baseCenter ≤ a → st a = m a)
  have hInv2 : Inv m2 := by
    refine ⟨by simp [m2, m1, hinv.reg_Z], by simp [m2, m1, hinv.reg_One],
      by simp [m2, m1, hinv.reg_BaseCenter, baseCenter], by simp [m2, m1],
      by simp [m2, m1, hinv.reg_N]; omega,
      fun k hk1 hk2 => by simp [m2, m1] at hk2; omega,
      fun a ha => by
        simp [m2, m1, Function.update_of_ne (by omega : a ≠ rRem),
          Function.update_of_ne (by omega : a ≠ rI)]⟩
  obtain ⟨m3, tw, ew, htw, ⟨_, _, m3_BC, _, m3_IR, m3_copied, m3_hi⟩, m3_rem0⟩ :=
    exec_whileNZ hc3 Inv (fun st => st rRem) 5 (by
      intro st ⟨sZ, sOne, sBC, sI26, sIR, scopied, shi⟩ hnz
      have hbc := hasCodeAt_while_body hc3
      have hb1 := hasCodeAt_seq_left hbc; have hbr1 := hasCodeAt_seq_right hbc
      have hb2 := hasCodeAt_seq_left hbr1; have hbr2 := hasCodeAt_seq_right hbr1
      have hb3 := hasCodeAt_seq_left hbr2; have hbr3 := hasCodeAt_seq_right hbr2
      have hb4 := hasCodeAt_seq_left hbr3; have hb5 := hasCodeAt_seq_right hbr3
      have s1 := exec_add hb1 st; set a1 := Function.update st rPtr (st rBaseCenter + st rI)
      have s2 := exec_load hb2 a1; set a2 := Function.update a1 rVal (a1 (a1 rPtr))
      have s3 := exec_store hb3 a2; set a3 := Function.update a2 (a2 rI) (a2 rVal)
      have s4 := exec_add hb4 a3; set a4 := Function.update a3 rI (a3 rI + a3 rOne)
      have s5 := exec_sub hb5 a4; set a5 := Function.update a4 rRem (a4 rRem - a4 rOne)
      have hi_lt_n : st rI < n := by omega
      have hi_lt_bc : st rI < baseCenter := by omega
      have ha1_ptr : a1 rPtr = baseCenter + st rI := by simp [a1, sBC]
      have ha2_val : a2 rVal = m (baseCenter + st rI) := by
        dsimp only [a2]; rw [Function.update_self, ha1_ptr]
        dsimp only [a1]; rw [Function.update_of_ne (by omega : baseCenter + st rI ≠ rPtr)]
        exact shi _ (by omega)
      have ha2_I : a2 rI = st rI := by simp [a2, a1]
      have ha3_low : ∀ r, r < 26 → r ≠ rPtr → r ≠ rVal → a3 r = st r := fun r hr1 hr2 hr3 => by
        simp [a3, a2, a1, Function.update_of_ne (by omega : r ≠ st rI),
          Function.update_of_ne hr3, Function.update_of_ne hr2]
      refine ⟨a5, 1 + (1 + (1 + (1 + 1))),
        exec_seq s1 (exec_seq s2 (exec_seq s3 (exec_seq s4 s5))), le_rfl,
        ?_, by simp [a5, a4, ha3_low rZ (by omega) (by decide) (by decide), sZ],
        by simp [a5, a4, ha3_low rRem (by omega) (by decide) (by decide),
             ha3_low rOne (by omega) (by decide) (by decide), sOne]; omega⟩
      refine ⟨by simp [a5, a4, ha3_low rZ (by omega) (by decide) (by decide), sZ],
        by simp [a5, a4, ha3_low rOne (by omega) (by decide) (by decide), sOne],
        by simp [a5, a4, ha3_low rBaseCenter (by omega) (by decide) (by decide), sBC],
        by simp [a5, a4, ha3_low rI (by omega) (by decide) (by decide),
             ha3_low rOne (by omega) (by decide) (by decide), sOne]; omega,
        by simp [a5, a4, ha3_low rI (by omega) (by decide) (by decide),
             ha3_low rRem (by omega) (by decide) (by decide),
             ha3_low rOne (by omega) (by decide) (by decide), sOne]; omega,
        ?_, ?_⟩
      · intro k hk1 hk2
        have ha5_I : a5 rI = st rI + 1 := by
          simp [a5, a4, ha3_low rI (by omega) (by decide) (by decide),
            ha3_low rOne (by omega) (by decide) (by decide), sOne]
        rw [ha5_I] at hk2
        simp only [a5, a4, a3, a2, a1, ha2_I, ha2_val,
          Function.update_of_ne (by omega : k ≠ rRem),
          Function.update_of_ne (by omega : k ≠ rI)]
        by_cases hkeq : k = st rI
        · rw [hkeq, Function.update_self]
        · rw [Function.update_of_ne hkeq,
              Function.update_of_ne (by omega : k ≠ rVal),
              Function.update_of_ne (by omega : k ≠ rPtr)]
          exact scopied k hk1 (by omega)
      · intro a ha
        simp only [a5, a4, a3, a2, a1, ha2_I,
          Function.update_of_ne (by omega : a ≠ rRem),
          Function.update_of_ne (by omega : a ≠ rI),
          Function.update_of_ne (by omega : a ≠ st rI),
          Function.update_of_ne (by omega : a ≠ rVal),
          Function.update_of_ne (by omega : a ≠ rPtr)]
        exact shi a ha) n m2 hInv2 (by simp [m2, m1, hinv.reg_N])
  have m3_I_ge : n ≤ m3 rI := by omega
  have e4 := exec_const hc4 m3; set m4 := Function.update m3 rTmp 25
  have e5 := exec_add hc5 m4; set m5 := Function.update m4 1 (m4 rBaseCenter + m4 rTmp)
  have e6 := exec_const hc6 m5; set m6 := Function.update m5 0 1
  have hm6_1 : m6 1 = baseCenter + 25 := by simp [m6, m5, m4, m3_BC]
  have hm6_0 : m6 0 = 1 := by simp [m6]
  have hm6_ge26 : ∀ a, 26 ≤ a → m6 a = m3 a := fun a ha => by
    simp [m6, m5, m4, Function.update_of_ne (by omega : a ≠ 0),
      Function.update_of_ne (by omega : a ≠ 1), Function.update_of_ne (by omega : a ≠ rTmp)]
  obtain ⟨m7, td, ed, htd, hm7_0, hm7_1, hm7_lo, hm7_hi⟩ :=
    exec_copyDown 25 hc7 (by omega) (fun _ => hm6_1) hm6_0
  have e8 := exec_sub hc8 m7; set m8 := Function.update m7 0 (m7 1 - m7 0)
  have e9 := exec_load hc9 m8; set m9 := Function.update m8 0 (m8 (m8 0))
  have e10 := exec_load hc10 m9; set m10 := Function.update m9 1 (m9 (m9 1))
  have hm8_0 : m8 0 = baseCenter := by simp [m8, hm7_1 (by omega), hm7_0]
  have hm8_1 : m8 1 = baseCenter + 1 := by simp [m8, hm7_1 (by omega)]
  have hm8_hi : ∀ a, 26 ≤ a → m8 a = m3 a := fun a ha => by
    simp [m8, Function.update_of_ne (by omega : a ≠ 0), hm7_hi a (by omega), hm6_ge26 a ha]
  refine ⟨m10, 1 + (1 + (tw + (1 + (1 + (1 + (td + (1 + (1 + 1)))))))),
    exec_seq e1 (exec_seq e2 (exec_seq ew (exec_seq e4 (exec_seq e5
      (exec_seq e6 (exec_seq ed (exec_seq e8 (exec_seq e9 e10)))))))),
    by omega, ?_⟩
  intro i hi
  rw [tabulate_len] at hi
  rw [List.getD_eq_getElem _ _ (by rw [tabulate_len]; exact hi)]
  simp only [tabulate, List.getElem_map, List.getElem_finRange]
  change m10 i = m (baseCenter + i)
  by_cases hi0 : i = 0
  · subst hi0
    simp only [m10, m9, Function.update_of_ne (by omega : (0 : ℕ) ≠ 1), Function.update_self, hm8_0]
    rw [hm8_hi baseCenter (by omega), m3_hi baseCenter le_rfl, Nat.add_zero]
  · by_cases hi1 : i = 1
    · subst hi1
      simp only [m10, Function.update_self]
      have hm9_1 : m9 1 = baseCenter + 1 := by simp [m9, hm8_1]
      rw [hm9_1]
      simp only [m9, Function.update_of_ne (by omega : baseCenter + 1 ≠ 0)]
      rw [hm8_hi (baseCenter + 1) (by omega), m3_hi (baseCenter + 1) (by omega)]
    · by_cases hi26 : i < 26
      · simp only [m10, m9, m8, Function.update_of_ne hi1, Function.update_of_ne hi0]
        rw [hm7_lo i (by omega) (by omega), hm6_ge26 _ (by omega), m3_hi _ (by omega)]
      · simp only [m10, m9, m8, Function.update_of_ne hi1, Function.update_of_ne hi0]
        rw [hm7_hi i (by omega), hm6_ge26 i (by omega), m3_copied i (by omega) (by omega)]

/-! #### 5. Full Program Correctness & Final Theorem -/

private theorem lemma7Prog_exec {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n))
    (f : Fin n → Fin n) (hf : IsStarMap G C f) :
    ∃ T, IsHalted lemma7Prog (run lemma7Prog ⟨0, inputMem (lemma7Input G C f)⟩ T) ∧
      T ≤ 150 * (n + 1) ^ 2 + 600 ∧
      ∃ lab : Fin n → ℕ,
        OutputIs (run lemma7Prog ⟨0, inputMem (lemma7Input G C f)⟩ T).mem (tabulate lab) ∧
        IsStarPartition G C (labelBlocks C lab) := by
  set m0 := inputMem (lemma7Input G C f)
  set bc := bodyStmt.compile rZ 1
  have hdef : lemma7Prog = ([Instr.jz rN (1 + bc.length)] ++ bc) ++ [Instr.halt] := rfl
  have hm0_0 : m0 rN = n := lemma7Input_get0 G C f
  have h0 : lemma7Prog[0]? = some (Instr.jz rN (1 + bc.length)) := by
    rw [hdef]; rfl
  have hhalt : lemma7Prog[1 + bc.length]? = some Instr.halt := by
    rw [hdef]
    have hlen : ([Instr.jz rN (1 + bc.length)] ++ bc).length = 1 + bc.length := by simp; omega
    rw [List.getElem?_append_right (le_of_eq hlen), hlen, Nat.sub_self]
    rfl
  have hbody : HasCodeAt lemma7Prog 1 (bodyStmt.compile rZ 1) := by
    have h1 : HasCodeAt lemma7Prog 0 ([Instr.jz rN (1 + bc.length)] ++ bc) := by
      rw [hdef]
      exact hasCodeAt_self_append _ [Instr.halt]
    simpa [bc] using hasCodeAt_append_right h1
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨1, ?_, by omega, fun v => Fin.elim0 v, ?_, ?_⟩
    · have hrun : run lemma7Prog ⟨0, m0⟩ 1 = ⟨1 + bc.length, m0⟩ := by
        simp [run, step, h0, hm0_0]
      rw [hrun]
      exact Or.inl hhalt
    · have hrun : run lemma7Prog ⟨0, m0⟩ 1 = ⟨1 + bc.length, m0⟩ := by
        simp [run, step, h0, hm0_0]
      rw [hrun]
      intro i hi; simp [tabulate] at hi
    · have hC0 : C = ∅ := Finset.eq_empty_of_isEmpty C
      subst hC0
      simp [IsStarPartition, labelBlocks]
  · have hn1 : 1 ≤ n := by omega
    unfold bodyStmt seqList at hbody
    have hb1 := hasCodeAt_seq_left hbody; have hbr1 := hasCodeAt_seq_right hbody
    have hb2 := hasCodeAt_seq_left hbr1; have hbr2 := hasCodeAt_seq_right hbr1
    have hb3 := hasCodeAt_seq_left hbr2; have hb4 := hasCodeAt_seq_right hbr2
    obtain ⟨m1, t1, off, e1, ht1, h1N, h1Z, h1Off, h1lo, h1C, h1F, h1Zero⟩ :=
      exec_bootstrap hn1 hb1
    obtain ⟨m2, t2, e2, ht2, h2inv, h2rank⟩ :=
      exec_initBases hn1 hb2 h1N h1Z h1Off h1lo h1C h1F h1Zero
    obtain ⟨m3, t3, e3, ht3, h3inv, h3part⟩ :=
      exec_mainLoop hf hb3 h2inv h2rank
    obtain ⟨m4, t4, e4, ht4, h4out⟩ :=
      exec_copyOutput hb4 h3inv
    have eall : Exec lemma7Prog rZ 1 bodyStmt m0 m4 (t1 + (t2 + (t3 + t4))) :=
      exec_seq e1 (exec_seq e2 (exec_seq e3 e4))
    have hstep0 : run lemma7Prog ⟨0, m0⟩ 1 = ⟨1, m0⟩ := by
      simp [run, step, h0, hm0_0, hn0]
    have hrun : run lemma7Prog ⟨0, m0⟩ (1 + (t1 + (t2 + (t3 + t4)))) = ⟨1 + bc.length, m4⟩ := by
      rw [run_add, hstep0, show bc.length = bodyStmt.len from Stmt.compile_length rZ bodyStmt 1]
      exact eall
    refine ⟨1 + (t1 + (t2 + (t3 + t4))), ?_, ?_, ?_⟩
    · rw [hrun]; exact Or.inl hhalt
    · have hsq : (2 * n + 1) * (50 * n + 80) + 10 ≤ 120 * (n + 1) ^ 2 + 100 := by nlinarith
      nlinarith
    · rw [hrun]
      exact ⟨memCenter (off + 2 + n * n) n m3, h4out, h3part⟩

private theorem lemma7_verified :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (f : Fin n → Fin n),
        IsStarMap G C f →
        RunsWithin prog (encodeGraph G ++ indicator C ++ tabulate (fun v => (f v : ℕ)))
          (polyBound c d n)
          (fun mem => ∃ lab : Fin n → ℕ,
            OutputIs mem (tabulate lab) ∧ IsStarPartition G C (labelBlocks C lab)) := by
  generalize hK : progConstBound lemma7Prog = K
  let C0 := 5000000 + 10000 * (K + 1)
  refine ⟨lemma7Prog, C0, 4, ?_⟩
  intro n G C f hf
  obtain ⟨T, hHalt, hT, hQ⟩ := lemma7Prog_exec G C f hf
  let L0 := (K + 1) + (2 + n * n + 2 * n + 1)
  have hpoly : polyBound C0 4 n = ((C0 * (n + 1) ^ 4 : ℕ) : ℝ) := by
    unfold polyBound
    push_cast
    rfl
  rw [hpoly]
  have hsq1 : 1 ≤ (n + 1) ^ 2 := Nat.one_le_pow 2 (n + 1) (by omega)
  have hsq_exp : (n + 1) ^ 2 = n * n + 2 * n + 1 := by ring
  have hT_le : T ≤ 750 * (n + 1) ^ 2 := by nlinarith
  have hL0_le : L0 ≤ (K + 4) * (n + 1) ^ 2 := by
    dsimp [L0]; rw [hsq_exp]; nlinarith
  have hlen : (lemma7Input G C f).length = 2 + n * n + 2 * n := lemma7Input_len G C f
  have hlen_le : (lemma7Input G C f).length ≤ 3 * (n + 1) ^ 2 := by
    rw [hlen, hsq_exp]; nlinarith
  have hL0T : L0 + T ≤ (K + 754) * (n + 1) ^ 2 := by nlinarith
  have hB_time : T * (1 + 7 * (L0 + T)) ≤ C0 * (n + 1) ^ 4 := by
    have h1 : 1 + 7 * (L0 + T) ≤ (7 * K + 5279) * (n + 1) ^ 2 := by nlinarith
    have h2 : T * (1 + 7 * (L0 + T)) ≤ (750 * (n + 1) ^ 2) * ((7 * K + 5279) * (n + 1) ^ 2) :=
      Nat.mul_le_mul hT_le h1
    have h3 : 750 * (7 * K + 5279) ≤ C0 := by dsimp [C0]; omega
    calc T * (1 + 7 * (L0 + T))
        ≤ (750 * (n + 1) ^ 2) * ((7 * K + 5279) * (n + 1) ^ 2) := h2
      _ = (750 * (7 * K + 5279)) * (n + 1) ^ 4 := by ring
      _ ≤ C0 * (n + 1) ^ 4 := Nat.mul_le_mul_right _ h3
  have hB_space : ((lemma7Input G C f).length + T) * (2 * (L0 + T)) ≤ C0 * (n + 1) ^ 4 := by
    have h1 : (lemma7Input G C f).length + T ≤ 753 * (n + 1) ^ 2 := by omega
    have h2 : 2 * (L0 + T) ≤ (2 * K + 1508) * (n + 1) ^ 2 := by nlinarith
    have h3 : ((lemma7Input G C f).length + T) * (2 * (L0 + T)) ≤
        (753 * (n + 1) ^ 2) * ((2 * K + 1508) * (n + 1) ^ 2) := Nat.mul_le_mul h1 h2
    have h4 : 753 * (2 * K + 1508) ≤ C0 := by dsimp [C0]; omega
    calc ((lemma7Input G C f).length + T) * (2 * (L0 + T))
        ≤ (753 * (n + 1) ^ 2) * ((2 * K + 1508) * (n + 1) ^ 2) := h3
      _ = (753 * (2 * K + 1508)) * (n + 1) ^ 4 := by ring
      _ ≤ C0 * (n + 1) ^ 4 := Nat.mul_le_mul_right _ h4
  exact runsWithin_of_steps lemma7Prog (lemma7Input G C f) n T L0 _
    (lemma7Input_le_n G C f)
    (by rw [hK]; exact le_trans (logLen_le_succ K) (by dsimp [L0]; omega))
    (le_trans (logLen_le_succ _) (by rw [hlen]; dsimp [L0]; omega))
    (le_trans (logLen_le_succ n) (by dsimp [L0]; omega))
    (by dsimp [L0]; omega)
    hHalt hQ (C0 * (n + 1) ^ 4) hB_time hB_space

end CountingLinExt33.Lemma7Proof

open CountingLinExt33 CountingLinExt33.Main MinrankTW

theorem solution :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) (f : Fin n → Fin n),
        IsStarMap G C f →
        RunsWithin prog (encodeGraph G ++ indicator C ++ tabulate (fun v => (f v : ℕ)))
          (polyBound c d n)
          (fun mem => ∃ lab : Fin n → ℕ,
            OutputIs mem (tabulate lab) ∧ IsStarPartition G C (labelBlocks C lab)) :=
  CountingLinExt33.Lemma7Proof.lemma7_verified


