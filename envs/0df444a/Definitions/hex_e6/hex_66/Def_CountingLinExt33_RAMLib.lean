-- Prove2me | Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
-- name    : CountingLinExt33_RAMLib
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T13:56:24.793328+00:00
-- url     : https://prove2.me/theorems/e6665138-8c76-5094-9fc4-f1c2a90b8bf1
-- title:
--   Structured RAM statement compiler and Hoare logic library
-- statement:
--   Defines structured control-flow statements (`Stmt`: sequential composition, conditionals, `whileNz`, `forRange`, and array load/store) compiling to the logarithmic-cost RAM instruction list (`MinrankTW.Instr`), together with the slice predicate `Contains`, step-bounded execution `Exec`, and Hoare triple combinators `Hoare`.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n (RAM formalization infrastructure)

import Mathlib
import Definitions.hex_da.hex_aa.Def_MinrankTW_RAM
import Definitions.hex_3e.hex_e7.Def_CountingLinExt33_Machine

set_option autoImplicit false

namespace RAMLib

open MinrankTW CountingLinExt33

/-! ## Basic RAM lemmas -/

lemma logLen_pos (v : ℕ) : 1 ≤ logLen v := by
  unfold logLen; omega

lemma logLen_mono {a b : ℕ} (h : a ≤ b) : logLen a ≤ logLen b := by
  unfold logLen
  have := Nat.size_le_size h
  omega

lemma logLen_add_le (a b : ℕ) : logLen (a + b) ≤ logLen (max a b) + 1 := by
  unfold logLen
  have h1 : a + b ≤ 2 * max a b := by omega
  have h2 : Nat.size (a + b) ≤ Nat.size (2 * max a b) := Nat.size_le_size h1
  have h3 : Nat.size (2 * max a b) ≤ Nat.size (max a b) + 1 := by
    by_cases hm : max a b = 0
    · simp [hm]
    · rw [Nat.size_le]
      calc 2 * max a b < 2 * 2 ^ Nat.size (max a b) := by
            have := Nat.lt_size_self (max a b)
            omega
        _ = 2 ^ (Nat.size (max a b) + 1) := by ring
  omega

lemma logLen_le_add_one (v : ℕ) : logLen v ≤ v + 1 := by
  unfold logLen
  have : Nat.size v ≤ v := by
    rw [Nat.size_le]
    exact Nat.lt_two_pow_self
  omega

lemma run_add (P : List Instr) (c : Config) (t₁ t₂ : ℕ) :
    run P c (t₁ + t₂) = run P (run P c t₁) t₂ := by
  induction t₁ generalizing c with
  | zero => simp [run]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    exact ih (step P c)

lemma runCost_add (P : List Instr) (c : Config) (t₁ t₂ : ℕ) :
    runCost P c (t₁ + t₂) = runCost P c t₁ + runCost P (run P c t₁) t₂ := by
  induction t₁ generalizing c with
  | zero => simp [run, runCost]
  | succ t₁ ih =>
    rw [Nat.succ_add]
    simp only [run, runCost]
    rw [ih (step P c)]
    omega

lemma step_of_isHalted {P : List Instr} {c : Config} (h : IsHalted P c) :
    step P c = c := by
  rcases h with h | h <;> simp [step, h]

lemma run_of_isHalted {P : List Instr} {c : Config} (h : IsHalted P c) (t : ℕ) :
    run P c t = c := by
  induction t with
  | zero => rfl
  | succ t ih => simp [run, step_of_isHalted h, ih]

/-! ## Universal SpaceWithin from HaltsWithin -/

/-- The register written by `step P c`, if any. -/
def stepWritten (P : List Instr) (c : Config) : Option (ℕ × ℕ) :=
  match P[c.pc]? with
  | none => none
  | some .halt => none
  | some (.const i v) => some (i, v)
  | some (.add i j k) => some (i, c.mem j + c.mem k)
  | some (.sub i j k) => some (i, c.mem j - c.mem k)
  | some (.half i j) => some (i, c.mem j / 2)
  | some (.load i j) => some (i, c.mem (c.mem j))
  | some (.store i j) => some (c.mem i, c.mem j)
  | some (.jz _ _) => none

lemma step_mem_eq (P : List Instr) (c : Config) :
    (step P c).mem = match stepWritten P c with
      | none => c.mem
      | some (idx, val) => Function.update c.mem idx val := by
  unfold step stepWritten
  cases h : P[c.pc]? with
  | none => rfl
  | some ins =>
    cases ins <;> simp
    split_ifs <;> rfl

lemma stepWritten_cost_le (P : List Instr) (c : Config) {idx val : ℕ}
    (h : stepWritten P c = some (idx, val)) :
    logLen idx + logLen val ≤ stepCost P c := by
  unfold stepWritten at h
  unfold stepCost
  cases hp : P[c.pc]? with
  | none => simp [hp] at h
  | some ins =>
    simp only [hp] at h ⊢
    cases ins <;> simp at h ⊢
    all_goals
      rcases h with ⟨rfl, rfl⟩
      omega

/-- Prefix space bound: after `T` steps from initial config `c` supported on `s₀`,
    all registers ever nonzero up to time `T` lie in a set `s` with bound `b`
    whose total log-space is at most the initial space plus `runCost`. -/
lemma space_prefix (P : List Instr) (c : Config) (s₀ : Finset ℕ)
    (hs₀ : ∀ i, c.mem i ≠ 0 → i ∈ s₀) (T : ℕ) :
    ∃ (s : Finset ℕ) (b : ℕ → ℕ),
      (∀ t ≤ T, ∀ i, (run P c t).mem i ≠ 0 → i ∈ s) ∧
      (∀ t ≤ T, ∀ i, (run P c t).mem i ≤ b i) ∧
      (∀ i, i ∉ s → b i = 0) ∧
      ∑ i ∈ s, (logLen i + logLen (b i)) ≤
        (∑ i ∈ s₀, (logLen i + logLen (c.mem i))) + runCost P c T := by
  induction T with
  | zero =>
    refine ⟨s₀, fun i => if i ∈ s₀ then c.mem i else 0, ?_, ?_, ?_, ?_⟩
    · intro t ht i hi
      have : t = 0 := by omega
      subst this; exact hs₀ i hi
    · intro t ht i
      have : t = 0 := by omega
      subst this
      by_cases hi : i ∈ s₀
      · simp [hi, run]
      · simp only [hi, ↓reduceIte, run]
        have : c.mem i = 0 := by
          by_contra hne; exact hi (hs₀ i hne)
        omega
    · intro i hi; simp [hi]
    · simp only [runCost, add_zero]
      apply le_of_eq
      refine Finset.sum_congr rfl ?_
      intro i hi; simp [hi]
  | succ T ih =>
    rcases ih with ⟨s, b, hs, hb, hb0, hsum⟩
    let cT := run P c T
    have hrun_succ : run P c (T + 1) = step P cT := by
      rw [run_add]; rfl
    have hcost_succ : runCost P c (T + 1) = runCost P c T + stepCost P cT := by
      rw [runCost_add]; simp [runCost, cT]
    cases hw : stepWritten P cT with
    | none =>
      refine ⟨s, b, ?_, ?_, hb0, ?_⟩
      · intro t ht i hi
        rcases Nat.le_succ_iff.mp ht with ht | rfl
        · exact hs t ht i hi
        · rw [hrun_succ, step_mem_eq, hw] at hi
          exact hs T le_rfl i hi
      · intro t ht i
        rcases Nat.le_succ_iff.mp ht with ht | rfl
        · exact hb t ht i
        · rw [hrun_succ, step_mem_eq, hw]
          exact hb T le_rfl i
      · rw [hcost_succ]; omega
    | some p =>
      rcases p with ⟨idx, val⟩
      have hcost_p : logLen idx + logLen val ≤ stepCost P cT :=
        stepWritten_cost_le P cT hw
      let s' := insert idx s
      let b' : ℕ → ℕ := Function.update b idx (max (b idx) val)
      refine ⟨s', b', ?_, ?_, ?_, ?_⟩
      · intro t ht i hi
        rcases Nat.le_succ_iff.mp ht with ht | rfl
        · exact Finset.mem_insert_of_mem (hs t ht i hi)
        · rw [hrun_succ, step_mem_eq, hw] at hi
          by_cases hix : i = idx
          · subst hix; exact Finset.mem_insert_self _ _
          · simp [hix] at hi
            exact Finset.mem_insert_of_mem (hs T le_rfl i hi)
      · intro t ht i
        rcases Nat.le_succ_iff.mp ht with ht | rfl
        · by_cases hix : i = idx
          · subst hix
            simp only [b', Function.update_self]
            exact le_trans (hb t ht i) (le_max_left _ _)
          · simp only [b', Function.update_of_ne hix]
            exact hb t ht i
        · rw [hrun_succ, step_mem_eq, hw]
          by_cases hix : i = idx
          · subst hix
            simp only [Function.update_self, b']
            exact le_max_right _ _
          · simp only [Function.update_of_ne hix, b']
            exact hb T le_rfl i
      · intro i hi
        have hne : i ≠ idx := fun h => hi (h ▸ Finset.mem_insert_self _ _)
        have hns : i ∉ s := fun h => hi (Finset.mem_insert_of_mem h)
        simp [b', Function.update_of_ne hne, hb0 i hns]
      · rw [hcost_succ]
        by_cases hmem : idx ∈ s
        · have hs' : s' = s := Finset.insert_eq_of_mem hmem
          rw [hs']
          have hdiff : ∑ i ∈ s, (logLen i + logLen (b' i)) ≤
              (∑ i ∈ s, (logLen i + logLen (b i))) + logLen val := by
            rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem]
            have hrest : ∑ i ∈ s.erase idx, (logLen i + logLen (b' i)) =
                ∑ i ∈ s.erase idx, (logLen i + logLen (b i)) := by
              refine Finset.sum_congr rfl ?_
              intro i hi
              have hne : i ≠ idx := (Finset.mem_erase.mp hi).1
              simp [b', Function.update_of_ne hne]
            rw [hrest]
            simp only [b', Function.update_self]
            have hmax : logLen (max (b idx) val) ≤ logLen (b idx) + logLen val := by
              rcases le_total (b idx) val with hle | hle
              · rw [max_eq_right hle]; omega
              · rw [max_eq_left hle]; omega
            omega
          omega
        · rw [Finset.sum_insert hmem]
          have hrest : ∑ i ∈ s, (logLen i + logLen (b' i)) =
              ∑ i ∈ s, (logLen i + logLen (b i)) := by
            refine Finset.sum_congr rfl ?_
            intro i hi
            have hne : i ≠ idx := fun h => hmem (h ▸ hi)
            simp [b', Function.update_of_ne hne]
          rw [hrest]
          simp only [b', Function.update_self, hb0 idx hmem, Nat.zero_max]
          omega

/-- Initial log-space of `inputMem input`. -/
def inputSpace (input : List ℕ) : ℕ :=
  ∑ i ∈ Finset.range input.length, (logLen i + logLen (input.getD i 0))

lemma spaceWithin_of_haltsWithin {prog : List Instr} {input : List ℕ} {C : ℕ}
    {Q : (ℕ → ℕ) → Prop} (h : HaltsWithin prog (inputMem input) C Q) :
    SpaceWithin prog (inputMem input) (inputSpace input + C) := by
  rcases h with ⟨T, hhalt, hcost, _⟩
  have hs₀ : ∀ i, inputMem input i ≠ 0 → i ∈ Finset.range input.length := by
    intro i hi
    rw [Finset.mem_range]
    by_contra hge
    have hge' : input.length ≤ i := Nat.le_of_not_lt hge
    simp [inputMem, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge'] at hi
  rcases space_prefix prog ⟨0, inputMem input⟩ (Finset.range input.length) hs₀ T with
    ⟨s, b, hs, hb, _, hsum⟩
  refine ⟨s, b, ?_, ?_, ?_⟩
  · intro t i hi
    by_cases ht : t ≤ T
    · exact hs t ht i hi
    · have heq : run prog ⟨0, inputMem input⟩ t = run prog ⟨0, inputMem input⟩ T := by
        have hsub : t = T + (t - T) := by omega
        rw [hsub, run_add, run_of_isHalted hhalt]
      rw [heq] at hi
      exact hs T le_rfl i hi
  · intro t i
    by_cases ht : t ≤ T
    · exact hb t ht i
    · have heq : run prog ⟨0, inputMem input⟩ t = run prog ⟨0, inputMem input⟩ T := by
        have hsub : t = T + (t - T) := by omega
        rw [hsub, run_add, run_of_isHalted hhalt]
      rw [heq]
      exact hb T le_rfl i
  · unfold inputSpace
    have hsum' : ∑ i ∈ Finset.range input.length, (logLen i + logLen (inputMem input i)) =
        ∑ i ∈ Finset.range input.length, (logLen i + logLen (input.getD i 0)) := rfl
    rw [hsum'] at hsum
    omega

lemma runsWithin_of_haltsWithin {prog : List Instr} {input : List ℕ} {C : ℕ} {T : ℝ}
    {Q : (ℕ → ℕ) → Prop} (h : HaltsWithin prog (inputMem input) C Q)
    (hT : inputSpace input + C ≤ ⌊T⌋₊) :
    RunsWithin prog input T Q := by
  refine ⟨?_, ?_⟩
  · rcases h with ⟨t, hh, hc, hq⟩
    exact ⟨t, hh, le_trans hc (by omega), hq⟩
  · rcases spaceWithin_of_haltsWithin h with ⟨s, b, h1, h2, h3⟩
    exact ⟨s, b, h1, h2, le_trans h3 hT⟩

/-! ## Structured Imperative DSL (`Stmt`) -/

inductive Stmt where
  | nop
  | const (i c : ℕ)
  | add (i j k : ℕ)
  | sub (i j k : ℕ)
  | half (i j : ℕ)
  | load (i j : ℕ)
  | store (i j : ℕ)
  | seq (s₁ s₂ : Stmt)
  | ifZero (rZ r : ℕ) (t e : Stmt)
  | whileNz (rZ r : ℕ) (body : Stmt)

def Stmt.len : Stmt → ℕ
  | .nop => 0
  | .const _ _ => 1
  | .add _ _ _ => 1
  | .sub _ _ _ => 1
  | .half _ _ => 1
  | .load _ _ => 1
  | .store _ _ => 1
  | .seq s₁ s₂ => s₁.len + s₂.len
  | .ifZero _ _ t e => 2 + e.len + t.len
  | .whileNz _ _ b => 2 + b.len

def Stmt.compile (base : ℕ) : Stmt → List Instr
  | .nop => []
  | .const i c => [.const i c]
  | .add i j k => [.add i j k]
  | .sub i j k => [.sub i j k]
  | .half i j => [.half i j]
  | .load i j => [.load i j]
  | .store i j => [.store i j]
  | .seq s₁ s₂ => s₁.compile base ++ s₂.compile (base + s₁.len)
  | .ifZero rZ r t e =>
      [.jz r (base + 2 + e.len)] ++
      e.compile (base + 1) ++
      [.jz rZ (base + 2 + e.len + t.len)] ++
      t.compile (base + 2 + e.len)
  | .whileNz rZ r b =>
      [.jz r (base + 2 + b.len)] ++
      b.compile (base + 1) ++
      [.jz rZ base]

lemma Stmt.compile_length (base : ℕ) (s : Stmt) : (s.compile base).length = s.len := by
  induction s generalizing base with
  | nop => simp [compile, len]
  | const _ _ => simp [compile, len]
  | add _ _ _ => simp [compile, len]
  | sub _ _ _ => simp [compile, len]
  | half _ _ => simp [compile, len]
  | load _ _ => simp [compile, len]
  | store _ _ => simp [compile, len]
  | seq s₁ s₂ ih₁ ih₂ => simp [compile, len, ih₁, ih₂]
  | ifZero _ _ t e iht ihe => simp [compile, len, iht, ihe]; omega
  | whileNz _ _ b ihb => simp [compile, len, ihb]; omega

/-- Program slice predicate: `P` contains `s.compile base` starting at `base`. -/
def Contains (P : List Instr) (base : ℕ) (s : Stmt) : Prop :=
  ∀ k < s.len, P[base + k]? = (s.compile base)[k]?

lemma contains_compile_self (s : Stmt) : Contains (s.compile 0 ++ [.halt]) 0 s := by
  intro k hk
  simp only [Nat.zero_add]
  have hlen : k < (s.compile 0).length := by rw [Stmt.compile_length]; exact hk
  rw [List.getElem?_append_left hlen]

lemma Contains.seq_left {P : List Instr} {base : ℕ} {s₁ s₂ : Stmt}
    (h : Contains P base (.seq s₁ s₂)) : Contains P base s₁ := by
  intro k hk
  have h1 := h k (by simp [Stmt.len]; omega)
  simp only [Stmt.compile] at h1
  rw [List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk)] at h1
  exact h1

lemma Contains.seq_right {P : List Instr} {base : ℕ} {s₁ s₂ : Stmt}
    (h : Contains P base (.seq s₁ s₂)) : Contains P (base + s₁.len) s₂ := by
  intro k hk
  have h1 := h (s₁.len + k) (by simp [Stmt.len]; omega)
  simp only [Stmt.compile, Nat.add_assoc] at h1 ⊢
  rw [List.getElem?_append_right (by rw [Stmt.compile_length]; omega)] at h1
  rw [Stmt.compile_length, Nat.add_sub_cancel_left] at h1
  exact h1

lemma Contains.at_zero {P : List Instr} {base : ℕ} {s : Stmt} {ins : Instr}
    (h : Contains P base s) (hlen : 0 < s.len) (h0 : (s.compile base)[0]? = some ins) :
    P[base]? = some ins := by
  have := h 0 hlen
  simpa [h0] using this

lemma Contains.ifZero_jz {P : List Instr} {base rZ r : ℕ} {t e : Stmt}
    (h : Contains P base (.ifZero rZ r t e)) :
    P[base]? = some (.jz r (base + 2 + e.len)) := by
  have := h 0 (by simp [Stmt.len])
  simpa [Stmt.compile] using this

lemma Contains.ifZero_else {P : List Instr} {base rZ r : ℕ} {t e : Stmt}
    (h : Contains P base (.ifZero rZ r t e)) :
    Contains P (base + 1) e := by
  intro k hk
  have h1 := h (k + 1) (by simp [Stmt.len]; omega)
  have hidx : base + 1 + k = base + (k + 1) := by omega
  rw [hidx, h1]
  simp only [Stmt.compile, List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk)]

lemma Contains.ifZero_jmp {P : List Instr} {base rZ r : ℕ} {t e : Stmt}
    (h : Contains P base (.ifZero rZ r t e)) :
    P[base + 1 + e.len]? = some (.jz rZ (base + 2 + e.len + t.len)) := by
  have h1 := h (e.len + 1) (by simp [Stmt.len]; omega)
  have hidx : base + 1 + e.len = base + (e.len + 1) := by omega
  rw [hidx, h1]
  simp only [Stmt.compile, List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [Stmt.compile_length])]
  simp [Stmt.compile_length]

lemma Contains.ifZero_then {P : List Instr} {base rZ r : ℕ} {t e : Stmt}
    (h : Contains P base (.ifZero rZ r t e)) :
    Contains P (base + 2 + e.len) t := by
  intro k hk
  have h1 := h (e.len + 1 + k + 1) (by simp [Stmt.len]; omega)
  have hidx : base + 2 + e.len + k = base + (e.len + 1 + k + 1) := by omega
  rw [hidx, h1]
  simp only [Stmt.compile, List.append_assoc, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [Stmt.compile_length]; omega)]
  rw [Stmt.compile_length]
  have h3 : e.len + 1 + k - e.len = k + 1 := by omega
  rw [h3]
  simp

lemma Contains.whileNz_jz {P : List Instr} {base rZ r : ℕ} {b : Stmt}
    (h : Contains P base (.whileNz rZ r b)) :
    P[base]? = some (.jz r (base + 2 + b.len)) := by
  have := h 0 (by simp [Stmt.len])
  simpa [Stmt.compile] using this

lemma Contains.whileNz_body {P : List Instr} {base rZ r : ℕ} {b : Stmt}
    (h : Contains P base (.whileNz rZ r b)) :
    Contains P (base + 1) b := by
  intro k hk
  have h1 := h (k + 1) (by simp [Stmt.len]; omega)
  have hidx : base + 1 + k = base + (k + 1) := by omega
  rw [hidx, h1]
  simp only [Stmt.compile, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk)]

lemma Contains.whileNz_back {P : List Instr} {base rZ r : ℕ} {b : Stmt}
    (h : Contains P base (.whileNz rZ r b)) :
    P[base + 1 + b.len]? = some (.jz rZ base) := by
  have h1 := h (b.len + 1) (by simp [Stmt.len]; omega)
  have hidx : base + 1 + b.len = base + (b.len + 1) := by omega
  rw [hidx, h1]
  simp only [Stmt.compile, List.cons_append, List.nil_append, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by rw [Stmt.compile_length])]
  simp [Stmt.compile_length]

/-- Big-step execution with step count and uniform cost bound `steps * (8 * logLen B)`. -/
def Exec (P : List Instr) (base len B : ℕ) (m m' : ℕ → ℕ) (steps : ℕ) : Prop :=
  run P ⟨base, m⟩ steps = ⟨base + len, m'⟩ ∧ runCost P ⟨base, m⟩ steps ≤ steps * (8 * logLen B)

lemma Exec.nop {P : List Instr} {base B : ℕ} {m : ℕ → ℕ} :
    Exec P base 0 B m m 0 := by
  simp [Exec, run, runCost]

lemma Exec.seq {P : List Instr} {base l₁ l₂ B : ℕ} {m m₁ m₂ : ℕ → ℕ} {t₁ t₂ : ℕ}
    (h₁ : Exec P base l₁ B m m₁ t₁) (h₂ : Exec P (base + l₁) l₂ B m₁ m₂ t₂) :
    Exec P base (l₁ + l₂) B m m₂ (t₁ + t₂) := by
  refine ⟨?_, ?_⟩
  · rw [run_add, h₁.1, h₂.1, Nat.add_assoc]
  · rw [runCost_add, h₁.1]
    have := Nat.add_le_add h₁.2 h₂.2
    linarith

lemma Exec.const {P : List Instr} {base i v B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.const i v)) (hi : i ≤ B) (hv : v ≤ B) :
    Exec P base 1 B m (Function.update m i v) 1 := by
  have hp : P[base]? = some (.const i v) := by
    have := hc 0 (by simp [Stmt.len]); simpa [Stmt.compile] using this
  refine ⟨by simp [run, step, hp], ?_⟩
  simp only [runCost, stepCost, hp, add_zero, one_mul]
  have := logLen_mono hi
  have := logLen_mono hv
  have := logLen_pos B
  omega

lemma Exec.add {P : List Instr} {base i j k B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.add i j k)) (hi : i ≤ B) (hj : j ≤ B) (hk : k ≤ B)
    (hmj : m j ≤ B) (hmk : m k ≤ B) :
    Exec P base 1 B m (Function.update m i (m j + m k)) 1 := by
  have hp : P[base]? = some (.add i j k) := by
    have := hc 0 (by simp [Stmt.len]); simpa [Stmt.compile] using this
  refine ⟨by simp [run, step, hp], ?_⟩
  simp only [runCost, stepCost, hp, add_zero, one_mul]
  have h1 := logLen_mono hi
  have h2 := logLen_mono hj
  have h3 := logLen_mono hk
  have h4 := logLen_mono hmj
  have h5 := logLen_mono hmk
  have h6 : logLen (m j + m k) ≤ logLen B + 1 := by
    calc logLen (m j + m k) ≤ logLen (max (m j) (m k)) + 1 := logLen_add_le _ _
      _ ≤ logLen B + 1 := by
        have := logLen_mono (max_le hmj hmk); omega
  have hpos := logLen_pos B
  omega

lemma Exec.sub {P : List Instr} {base i j k B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.sub i j k)) (hi : i ≤ B) (hj : j ≤ B) (hk : k ≤ B)
    (hmj : m j ≤ B) (hmk : m k ≤ B) :
    Exec P base 1 B m (Function.update m i (m j - m k)) 1 := by
  have hp : P[base]? = some (.sub i j k) := by
    have := hc 0 (by simp [Stmt.len]); simpa [Stmt.compile] using this
  refine ⟨by simp [run, step, hp], ?_⟩
  simp only [runCost, stepCost, hp, add_zero, one_mul]
  have h1 := logLen_mono hi
  have h2 := logLen_mono hj
  have h3 := logLen_mono hk
  have h4 := logLen_mono hmj
  have h5 := logLen_mono hmk
  have h6 := logLen_mono (le_trans (Nat.sub_le (m j) (m k)) hmj)
  have hpos := logLen_pos B
  omega

lemma Exec.half {P : List Instr} {base i j B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.half i j)) (hi : i ≤ B) (hj : j ≤ B) (hmj : m j ≤ B) :
    Exec P base 1 B m (Function.update m i (m j / 2)) 1 := by
  have hp : P[base]? = some (.half i j) := by
    have := hc 0 (by simp [Stmt.len]); simpa [Stmt.compile] using this
  refine ⟨by simp [run, step, hp], ?_⟩
  simp only [runCost, stepCost, hp, add_zero, one_mul]
  have h1 := logLen_mono hi
  have h2 := logLen_mono hj
  have h3 := logLen_mono hmj
  have h4 := logLen_mono (le_trans (Nat.div_le_self (m j) 2) hmj)
  have hpos := logLen_pos B
  omega

lemma Exec.load {P : List Instr} {base i j B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.load i j)) (hi : i ≤ B) (hj : j ≤ B)
    (hmj : m j ≤ B) (hmmj : m (m j) ≤ B) :
    Exec P base 1 B m (Function.update m i (m (m j))) 1 := by
  have hp : P[base]? = some (.load i j) := by
    have := hc 0 (by simp [Stmt.len]); simpa [Stmt.compile] using this
  refine ⟨by simp [run, step, hp], ?_⟩
  simp only [runCost, stepCost, hp, add_zero, one_mul]
  have h1 := logLen_mono hi
  have h2 := logLen_mono hj
  have h3 := logLen_mono hmj
  have h4 := logLen_mono hmmj
  have hpos := logLen_pos B
  omega

lemma Exec.store {P : List Instr} {base i j B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.store i j)) (hi : i ≤ B) (hj : j ≤ B)
    (hmi : m i ≤ B) (hmj : m j ≤ B) :
    Exec P base 1 B m (Function.update m (m i) (m j)) 1 := by
  have hp : P[base]? = some (.store i j) := by
    have := hc 0 (by simp [Stmt.len]); simpa [Stmt.compile] using this
  refine ⟨by simp [run, step, hp], ?_⟩
  simp only [runCost, stepCost, hp, add_zero, one_mul]
  have h1 := logLen_mono hi
  have h2 := logLen_mono hj
  have h3 := logLen_mono hmi
  have h4 := logLen_mono hmj
  have hpos := logLen_pos B
  omega

lemma Exec.ifZero_true {P : List Instr} {base rZ r B : ℕ} {t e : Stmt}
    {m m' : ℕ → ℕ} {steps : ℕ}
    (hc : Contains P base (.ifZero rZ r t e))
    (hr : r ≤ B) (hbl : base + 2 + e.len ≤ B) (hzero : m r = 0)
    (ht : Exec P (base + 2 + e.len) t.len B m m' steps) :
    Exec P base (Stmt.ifZero rZ r t e).len B m m' (1 + steps) := by
  have hjz := hc.ifZero_jz
  have hstep : step P ⟨base, m⟩ = ⟨base + 2 + e.len, m⟩ := by
    simp [step, hjz, hzero]
  have hsc : stepCost P ⟨base, m⟩ ≤ 8 * logLen B := by
    simp only [stepCost, hjz, hzero]
    have h1 := logLen_mono hr
    have h2 := logLen_mono hbl
    have h3 : logLen 0 ≤ logLen B := logLen_mono (Nat.zero_le B)
    have hpos := logLen_pos B
    omega
  refine ⟨?_, ?_⟩
  · rw [run_add]
    simp only [run, hstep]
    rw [ht.1]
    simp [Stmt.len]; omega
  · rw [runCost_add]
    simp only [run, runCost, hstep, add_zero]
    have := ht.2
    linarith

lemma Exec.ifZero_false {P : List Instr} {base rZ r B : ℕ} {t e : Stmt}
    {m m' : ℕ → ℕ} {steps : ℕ}
    (hc : Contains P base (.ifZero rZ r t e))
    (hr : r ≤ B) (hrZ : rZ ≤ B) (hbl : base + 2 + e.len + t.len ≤ B)
    (hmnz : m r ≠ 0) (hmr : m r ≤ B) (hmZ : m' rZ = 0)
    (he : Exec P (base + 1) e.len B m m' steps) :
    Exec P base (Stmt.ifZero rZ r t e).len B m m' (1 + steps + 1) := by
  have hjz := hc.ifZero_jz
  have hjmp := hc.ifZero_jmp
  have hstep1 : step P ⟨base, m⟩ = ⟨base + 1, m⟩ := by
    simp [step, hjz, hmnz]
  have hsc1 : stepCost P ⟨base, m⟩ ≤ 8 * logLen B := by
    simp only [stepCost, hjz]
    have h1 := logLen_mono hr
    have h2 := logLen_mono (show base + 2 + e.len ≤ B by omega)
    have h3 := logLen_mono hmr
    have hpos := logLen_pos B
    omega
  have hstep2 : step P ⟨base + 1 + e.len, m'⟩ = ⟨base + 2 + e.len + t.len, m'⟩ := by
    simp [step, hjmp, hmZ]
  have hsc2 : stepCost P ⟨base + 1 + e.len, m'⟩ ≤ 8 * logLen B := by
    simp only [stepCost, hjmp, hmZ]
    have h1 := logLen_mono hrZ
    have h2 := logLen_mono hbl
    have h3 : logLen 0 ≤ logLen B := logLen_mono (Nat.zero_le B)
    have hpos := logLen_pos B
    omega
  refine ⟨?_, ?_⟩
  · rw [run_add, run_add]
    simp only [run, hstep1]
    rw [he.1]
    simp only [hstep2, Stmt.len]
    congr 1; omega
  · have hrun1 : run P ⟨base, m⟩ (1 + steps) = ⟨base + 1 + e.len, m'⟩ := by
      rw [run_add]; simp only [run, hstep1]; exact he.1
    rw [runCost_add, hrun1, runCost_add]
    simp only [run, runCost, hstep1, add_zero]
    have := he.2
    linarith

lemma Exec.whileNz_exit {P : List Instr} {base rZ r B : ℕ} {b : Stmt} {m : ℕ → ℕ}
    (hc : Contains P base (.whileNz rZ r b))
    (hr : r ≤ B) (hbl : base + 2 + b.len ≤ B) (hzero : m r = 0) :
    Exec P base (Stmt.whileNz rZ r b).len B m m 1 := by
  have hjz := hc.whileNz_jz
  have hstep : step P ⟨base, m⟩ = ⟨base + 2 + b.len, m⟩ := by
    simp [step, hjz, hzero]
  have hsc : stepCost P ⟨base, m⟩ ≤ 8 * logLen B := by
    simp only [stepCost, hjz, hzero]
    have h1 := logLen_mono hr
    have h2 := logLen_mono hbl
    have h3 : logLen 0 ≤ logLen B := logLen_mono (Nat.zero_le B)
    have hpos := logLen_pos B
    omega
  refine ⟨?_, ?_⟩
  · simp [run, hstep, Stmt.len]; omega
  · simp [runCost, hsc]

lemma Exec.whileNz_step {P : List Instr} {base rZ r B : ℕ} {b : Stmt}
    {m m₁ m₂ : ℕ → ℕ} {t₁ t₂ : ℕ}
    (hc : Contains P base (.whileNz rZ r b))
    (hr : r ≤ B) (hrZ : rZ ≤ B) (hbl : base + 2 + b.len ≤ B)
    (hmnz : m r ≠ 0) (hmr : m r ≤ B) (hmZ : m₁ rZ = 0)
    (hb : Exec P (base + 1) b.len B m m₁ t₁)
    (hrest : Exec P base (Stmt.whileNz rZ r b).len B m₁ m₂ t₂) :
    Exec P base (Stmt.whileNz rZ r b).len B m m₂ (1 + t₁ + 1 + t₂) := by
  have hjz := hc.whileNz_jz
  have hback := hc.whileNz_back
  have hstep1 : step P ⟨base, m⟩ = ⟨base + 1, m⟩ := by
    simp [step, hjz, hmnz]
  have hsc1 : stepCost P ⟨base, m⟩ ≤ 8 * logLen B := by
    simp only [stepCost, hjz]
    have h1 := logLen_mono hr
    have h2 := logLen_mono hbl
    have h3 := logLen_mono hmr
    have hpos := logLen_pos B
    omega
  have hstep2 : step P ⟨base + 1 + b.len, m₁⟩ = ⟨base, m₁⟩ := by
    simp [step, hback, hmZ]
  have hsc2 : stepCost P ⟨base + 1 + b.len, m₁⟩ ≤ 8 * logLen B := by
    simp only [stepCost, hback, hmZ]
    have h1 := logLen_mono hrZ
    have h2 := logLen_mono (show base ≤ B by omega)
    have h3 : logLen 0 ≤ logLen B := logLen_mono (Nat.zero_le B)
    have hpos := logLen_pos B
    omega
  refine ⟨?_, ?_⟩
  · rw [run_add, run_add, run_add]
    simp only [run, hstep1]
    rw [hb.1]
    simp only [hstep2]
    exact hrest.1
  · have hrun1 : run P ⟨base, m⟩ (1 + t₁) = ⟨base + 1 + b.len, m₁⟩ := by
      rw [run_add]; simp only [run, hstep1]; exact hb.1
    have hrun2 : run P ⟨base, m⟩ (1 + t₁ + 1) = ⟨base, m₁⟩ := by
      rw [run_add, hrun1]; simp only [run, hstep2]
    rw [runCost_add, hrun2, runCost_add, hrun1, runCost_add]
    simp only [run, runCost, hstep1, add_zero]
    have := hb.2
    have := hrest.2
    linarith

lemma haltsWithin_of_exec {s : Stmt} {mem m' : ℕ → ℕ} {B steps : ℕ} {Q : (ℕ → ℕ) → Prop}
    (hex : Exec (s.compile 0 ++ [.halt]) 0 s.len B mem m' steps) (hq : Q m') :
    HaltsWithin (s.compile 0 ++ [.halt]) mem (steps * (8 * logLen B)) Q := by
  refine ⟨steps, ?_, hex.2, ?_⟩
  · rw [hex.1]
    left
    simp only [Nat.zero_add]
    rw [List.getElem?_append_right (by rw [Stmt.compile_length])]
    simp [Stmt.compile_length]
  · rw [hex.1]; exact hq

end RAMLib

/-! ## Reusable high-level `Stmt` combinators -/

namespace RAMLib

open MinrankTW

/-- Copy `src` to `dst` assuming `m rZ = 0`. -/
def Stmt.mov (rZ dst src : ℕ) : Stmt := .add dst src rZ

/-- Increment `r` assuming `m r1 = 1`. -/
def Stmt.inc (r1 r : ℕ) : Stmt := .add r r r1

/-- Decrement `r` assuming `m r1 = 1`. -/
def Stmt.dec (r1 r : ℕ) : Stmt := .sub r r r1

/-- Sequence a list of statements. -/
def Stmt.seqs : List Stmt → Stmt
  | [] => .nop
  | [s] => s
  | s :: ss => .seq s (Stmt.seqs ss)

/-- `ifNz rZ r thenS elseS`: run `thenS` if `m r ≠ 0`, else `elseS`. -/
def Stmt.ifNz (rZ r : ℕ) (thenS elseS : Stmt) : Stmt :=
  .ifZero rZ r elseS thenS

/-- `forRange rZ r1 idx rem lim body`:
    runs `body` for `idx = 0, 1, ..., m lim - 1`, using `rem` as countdown register. -/
def Stmt.forRange (rZ r1 idx rem lim : ℕ) (body : Stmt) : Stmt :=
  .seq (.const idx 0)
    (.seq (.mov rZ rem lim)
      (.whileNz rZ rem (.seq body (.seq (.inc r1 idx) (.dec r1 rem)))))

/-- `arrayLoad dst base idx tmp`: `dst := mem (mem base + mem idx)`. -/
def Stmt.arrayLoad (dst base idx tmp : ℕ) : Stmt :=
  .seq (.add tmp base idx) (.load dst tmp)

/-- `arrayStore base idx val tmp`: `mem (mem base + mem idx) := mem val`. -/
def Stmt.arrayStore (base idx val tmp : ℕ) : Stmt :=
  .seq (.add tmp base idx) (.store tmp val)

/-- `eqReg rZ dst a b t1 t2`: sets `dst := if m a = m b then 1 else 0`. -/
def Stmt.eqReg (rZ dst a b t1 t2 : ℕ) : Stmt :=
  .seq (.sub t1 a b)
    (.seq (.sub t2 b a)
      (.seq (.add t1 t1 t2)
        (.ifZero rZ t1 (.const dst 1) (.const dst 0))))

lemma Exec.mov {P : List Instr} {base rZ dst src B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.mov rZ dst src))
    (hd : dst ≤ B) (hs : src ≤ B) (hZ : rZ ≤ B) (hmZ : m rZ = 0) (hms : m src ≤ B) :
    Exec P base 1 B m (Function.update m dst (m src)) 1 := by
  have h := Exec.add hc hd hs hZ hms (by rw [hmZ]; exact Nat.zero_le B)
  simpa [hmZ] using h

lemma Exec.inc {P : List Instr} {base r1 r B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.inc r1 r))
    (hr : r ≤ B) (h1 : r1 ≤ B) (hB1 : 1 ≤ B) (hm1 : m r1 = 1) (hmr : m r ≤ B) :
    Exec P base 1 B m (Function.update m r (m r + 1)) 1 := by
  have h := Exec.add hc hr hr h1 hmr (by rw [hm1]; exact hB1)
  simpa [hm1] using h

lemma Exec.dec {P : List Instr} {base r1 r B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P base (.dec r1 r))
    (hr : r ≤ B) (h1 : r1 ≤ B) (hB1 : 1 ≤ B) (hm1 : m r1 = 1) (hmr : m r ≤ B) :
    Exec P base 1 B m (Function.update m r (m r - 1)) 1 := by
  have h := Exec.sub hc hr hr h1 hmr (by rw [hm1]; exact hB1)
  simpa [hm1] using h

lemma Exec.arrayLoad {P : List Instr} {basePtr dst baseR idx tmp B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P basePtr (.arrayLoad dst baseR idx tmp))
    (hd : dst ≤ B) (hb : baseR ≤ B) (hi : idx ≤ B) (ht : tmp ≤ B)
    (hmb : m baseR ≤ B) (hmi : m idx ≤ B)
    (hsum : m baseR + m idx ≤ B) (hval : m (m baseR + m idx) ≤ B)
    (ht_ne : tmp ≠ m baseR + m idx) :
    Exec P basePtr 2 B m
      (Function.update (Function.update m tmp (m baseR + m idx)) dst (m (m baseR + m idx))) 2 := by
  have h1 := Exec.add hc.seq_left ht hb hi hmb hmi
  let m₁ := Function.update m tmp (m baseR + m idx)
  have hm1_t : m₁ tmp = m baseR + m idx := Function.update_self ..
  have hm1_v : m₁ (m₁ tmp) = m (m baseR + m idx) := by
    rw [hm1_t]; exact Function.update_of_ne ht_ne.symm ..
  have h2 := Exec.load (m := m₁) hc.seq_right hd ht (by rw [hm1_t]; exact hsum) (by rw [hm1_v]; exact hval)
  rw [hm1_v] at h2
  exact h1.seq h2

lemma Exec.arrayStore {P : List Instr} {basePtr baseR idx val tmp B : ℕ} {m : ℕ → ℕ}
    (hc : Contains P basePtr (.arrayStore baseR idx val tmp))
    (hb : baseR ≤ B) (hi : idx ≤ B) (hv : val ≤ B) (ht : tmp ≤ B)
    (htv : tmp ≠ val)
    (hmb : m baseR ≤ B) (hmi : m idx ≤ B) (hmv : m val ≤ B)
    (hsum : m baseR + m idx ≤ B) :
    Exec P basePtr 2 B m
      (Function.update (Function.update m tmp (m baseR + m idx)) (m baseR + m idx) (m val)) 2 := by
  have h1 := Exec.add hc.seq_left ht hb hi hmb hmi
  let m₁ := Function.update m tmp (m baseR + m idx)
  have hm1_t : m₁ tmp = m baseR + m idx := Function.update_self ..
  have hm1_v : m₁ val = m val := Function.update_of_ne htv.symm ..
  have h2 := Exec.store (m := m₁) hc.seq_right ht hv (by rw [hm1_t]; exact hsum) (by rw [hm1_v]; exact hmv)
  rw [hm1_t, hm1_v] at h2
  exact h1.seq h2

/-- Generic `whileNz` loop induction with a decreasing measure `meas : (ℕ → ℕ) → ℕ`. -/
lemma Exec.whileNz_ind {P : List Instr} {base rZ r B : ℕ} {b : Stmt}
    (hc : Contains P base (.whileNz rZ r b))
    (hr : r ≤ B) (hrZ : rZ ≤ B) (hbl : base + 2 + b.len ≤ B)
    (Inv : (ℕ → ℕ) → Prop) (meas : (ℕ → ℕ) → ℕ) (stepCap : ℕ)
    (hbody : ∀ m, Inv m → m r ≠ 0 →
      m r ≤ B ∧ ∃ m' t, t ≤ stepCap ∧ Exec P (base + 1) b.len B m m' t ∧
        m' rZ = 0 ∧ Inv m' ∧ meas m' < meas m) :
    ∀ k m, Inv m → meas m ≤ k →
      ∃ m' steps, steps ≤ k * (stepCap + 2) + 1 ∧
        Exec P base (Stmt.whileNz rZ r b).len B m m' steps ∧ Inv m' ∧ m' r = 0 := by
  intro k
  induction k with
  | zero =>
    intro m hI hm
    by_cases h0 : m r = 0
    · exact ⟨m, 1, by omega, Exec.whileNz_exit hc hr hbl h0, hI, h0⟩
    · rcases hbody m hI h0 with ⟨_, _, _, _, _, _, _, hlt⟩
      omega
  | succ k ih =>
    intro m hI hm
    by_cases h0 : m r = 0
    · exact ⟨m, 1, by omega, Exec.whileNz_exit hc hr hbl h0, hI, h0⟩
    · rcases hbody m hI h0 with ⟨hmr, m₁, t₁, ht₁, hb, hmZ, hI₁, hlt⟩
      rcases ih m₁ hI₁ (by omega) with ⟨m₂, t₂, ht₂, hrest, hI₂, h0₂⟩
      refine ⟨m₂, 1 + t₁ + 1 + t₂, ?_,
        Exec.whileNz_step hc hr hrZ hbl h0 hmr hmZ hb hrest, hI₂, h0₂⟩
      have : (k + 1) * (stepCap + 2) = k * (stepCap + 2) + (stepCap + 2) := by ring
      omega

end RAMLib

/-! ## Hoare-triple layer over `Exec` -/

namespace RAMLib

open MinrankTW

/-- Bounded-cost Hoare triple for `Stmt` slices. -/
def Hoare (P : List Instr) (base B : ℕ) (s : Stmt)
    (Pre Post : (ℕ → ℕ) → Prop) (stepCap : ℕ) : Prop :=
  Contains P base s →
  ∀ m, Pre m → ∃ m' steps, steps ≤ stepCap ∧ Exec P base s.len B m m' steps ∧ Post m'

lemma Hoare.weaken {P : List Instr} {base B c₁ c₂ : ℕ} {s : Stmt}
    {Pre Pre' Post Post' : (ℕ → ℕ) → Prop}
    (h : Hoare P base B s Pre Post c₁)
    (hpre : ∀ m, Pre' m → Pre m)
    (hpost : ∀ m, Post m → Post' m)
    (hc : c₁ ≤ c₂) :
    Hoare P base B s Pre' Post' c₂ := by
  intro hcont m hm
  rcases h hcont m (hpre m hm) with ⟨m', st, hst, hex, hp⟩
  exact ⟨m', st, le_trans hst hc, hex, hpost m' hp⟩

lemma Hoare.nop {P : List Instr} {base B : ℕ} {Pre : (ℕ → ℕ) → Prop} :
    Hoare P base B .nop Pre Pre 0 := by
  intro _ m hm
  exact ⟨m, 0, le_rfl, Exec.nop, hm⟩

lemma Hoare.seq {P : List Instr} {base B c₁ c₂ : ℕ} {s₁ s₂ : Stmt}
    {Pre Mid Post : (ℕ → ℕ) → Prop}
    (h₁ : Hoare P base B s₁ Pre Mid c₁)
    (h₂ : Hoare P (base + s₁.len) B s₂ Mid Post c₂) :
    Hoare P base B (.seq s₁ s₂) Pre Post (c₁ + c₂) := by
  intro hc m hm
  rcases h₁ hc.seq_left m hm with ⟨m₁, t₁, ht₁, hex₁, hmid⟩
  rcases h₂ hc.seq_right m₁ hmid with ⟨m₂, t₂, ht₂, hex₂, hpost⟩
  exact ⟨m₂, t₁ + t₂, Nat.add_le_add ht₁ ht₂, hex₁.seq hex₂, hpost⟩

lemma Hoare.ifZero {P : List Instr} {base rZ r B c₁ c₂ : ℕ} {t e : Stmt}
    {Pre Post : (ℕ → ℕ) → Prop}
    (hr : r ≤ B) (hrZ : rZ ≤ B) (hbl : base + 2 + e.len + t.len ≤ B)
    (hmr : ∀ m, Pre m → m r ≤ B)
    (ht : Hoare P (base + 2 + e.len) B t (fun m => Pre m ∧ m r = 0) Post c₁)
    (he : Hoare P (base + 1) B e (fun m => Pre m ∧ m r ≠ 0) (fun m => Post m ∧ m rZ = 0) c₂) :
    Hoare P base B (.ifZero rZ r t e) Pre Post (max c₁ c₂ + 2) := by
  intro hc m hm
  by_cases h0 : m r = 0
  · rcases ht hc.ifZero_then m ⟨hm, h0⟩ with ⟨m', st, hst, hex, hpost⟩
    exact ⟨m', 1 + st, by omega,
      Exec.ifZero_true hc hr (by omega) h0 hex, hpost⟩
  · rcases he hc.ifZero_else m ⟨hm, h0⟩ with ⟨m', st, hst, hex, hpost, hmZ⟩
    exact ⟨m', 1 + st + 1, by omega,
      Exec.ifZero_false hc hr hrZ hbl h0 (hmr m hm) hmZ hex, hpost⟩

lemma Hoare.forRange {P : List Instr} {base rZ r1 idx rem lim B N stepCap : ℕ} {body : Stmt}
    (hidx : idx ≤ B) (hrem : rem ≤ B) (hlim : lim ≤ B) (hrZ : rZ ≤ B) (hr1 : r1 ≤ B)
    (hB1 : 1 ≤ B) (hN : N ≤ B)
    (hbl : base + 4 + (body.len + 2) ≤ B)
    (hne_ir : idx ≠ rem) (hne_iZ : idx ≠ rZ) (hne_i1 : idx ≠ r1)
    (hne_rZ : rem ≠ rZ) (hne_r1 : rem ≠ r1) (hne_l_i : lim ≠ idx)
    (Inv : ℕ → (ℕ → ℕ) → Prop)
    (hInv_init : ∀ m, Inv 0 m → m lim = N → m rZ = 0 → m r1 = 1 →
      Inv 0 (Function.update (Function.update m idx 0) rem N))
    (hInv_step : ∀ k < N, ∀ m, Inv (k + 1) m → m idx = k → m rem = N - k →
      m rZ = 0 → m r1 = 1 →
      Inv (k + 1) (Function.update (Function.update m idx (k + 1)) rem (N - k - 1)))
    (hbody : ∀ k < N,
      Hoare P (base + 3) B body
        (fun m => Inv k m ∧ m idx = k ∧ m rem = N - k ∧ m rZ = 0 ∧ m r1 = 1)
        (fun m => Inv (k + 1) m ∧ m idx = k ∧ m rem = N - k ∧ m rZ = 0 ∧ m r1 = 1)
        stepCap) :
    Hoare P base B (.forRange rZ r1 idx rem lim body)
      (fun m => Inv 0 m ∧ m lim = N ∧ m rZ = 0 ∧ m r1 = 1)
      (fun m => Inv N m ∧ m idx = N ∧ m rem = 0 ∧ m rZ = 0 ∧ m r1 = 1)
      (N * (stepCap + 4) + 3) := by
  intro hc m ⟨hI0, hmlim, hmZ, hm1⟩
  have h1 := Exec.const (m := m) hc.seq_left hidx (Nat.zero_le B)
  let m₁ := Function.update m idx 0
  have hm1Z : m₁ rZ = 0 := by simp [m₁, hne_iZ.symm, hmZ]
  have hm1lim : m₁ lim = N := by simp [m₁, hne_l_i, hmlim]
  have h2 := Exec.mov (m := m₁) hc.seq_right.seq_left hrem hlim hrZ hm1Z (by rw [hm1lim]; exact hN)
  rw [hm1lim] at h2
  let m₂ := Function.update m₁ rem N
  have hInv2 : Inv 0 m₂ ∧ m₂ idx = 0 ∧ m₂ rem = N ∧ m₂ rZ = 0 ∧ m₂ r1 = 1 := by
    refine ⟨hInv_init m hI0 hmlim hmZ hm1, ?_, ?_, ?_, ?_⟩
    · simp [m₂, m₁, hne_ir]
    · simp [m₂]
    · simp [m₂, m₁, hne_rZ.symm, hne_iZ.symm, hmZ]
    · simp [m₂, m₁, hne_r1.symm, hne_i1.symm, hm1]
  have hwhile_hc : Contains P (base + 2)
      (.whileNz rZ rem (.seq body (.seq (.inc r1 idx) (.dec r1 rem)))) := by
    simpa [Nat.add_assoc, Stmt.len, Stmt.mov] using hc.seq_right.seq_right
  have hwhile := Exec.whileNz_ind hwhile_hc hrem hrZ (by simp [Stmt.len, Stmt.inc, Stmt.dec]; omega)
    (fun m => ∃ k ≤ N, Inv k m ∧ m idx = k ∧ m rem = N - k ∧ m rZ = 0 ∧ m r1 = 1)
    (fun m => m rem) (stepCap + 2)
    (by
      intro m' ⟨k, hkN, hIk, hmidx, hmrem, hm'Z, hm'1⟩ hnz
      have hklt : k < N := by omega
      refine ⟨by omega, ?_⟩
      rcases hbody k hklt (by simpa [Nat.add_assoc] using hwhile_hc.whileNz_body.seq_left)
          m' ⟨hIk, hmidx, hmrem, hm'Z, hm'1⟩ with
        ⟨m₃, t₃, ht₃, hex₃, hI₃, hm3idx, hm3rem, hm3Z, hm31⟩
      have hinc_hc : Contains P (base + 3 + body.len) (.inc r1 idx) := by
        simpa [Nat.add_assoc, Stmt.len] using hwhile_hc.whileNz_body.seq_right.seq_left
      have hdec_hc : Contains P (base + 3 + body.len + 1) (.dec r1 rem) := by
        simpa [Nat.add_assoc, Stmt.len, Stmt.inc] using hwhile_hc.whileNz_body.seq_right.seq_right
      have hinc := Exec.inc hinc_hc hidx hr1 hB1 hm31 (by omega)
      rw [hm3idx] at hinc
      let m₄ := Function.update m₃ idx (k + 1)
      have hm4_1 : m₄ r1 = 1 := by simp [m₄, hne_i1.symm, hm31]
      have hm4_rem : m₄ rem = N - k := by simp [m₄, hne_ir.symm, hm3rem]
      have hdec := Exec.dec (m := m₄) hdec_hc hrem hr1 hB1 hm4_1 (by omega)
      rw [hm4_rem] at hdec
      let m₅ := Function.update m₄ rem (N - k - 1)
      have hseq_all : Exec P (base + 2 + 1) (body.len + (1 + 1)) B m' m₅ (t₃ + (1 + 1)) := by
        have hinc_dec := hinc.seq hdec
        exact hex₃.seq (by simpa [Nat.add_assoc] using hinc_dec)
      refine ⟨m₅, t₃ + 2, by omega, by simpa [Stmt.len, Stmt.inc, Stmt.dec, Nat.add_assoc] using hseq_all, ?_, ?_, ?_⟩
      · simp [m₅, m₄, hne_rZ.symm, hne_iZ.symm, hm3Z]
      · refine ⟨k + 1, by omega, hInv_step k hklt m₃ hI₃ hm3idx hm3rem hm3Z hm31, ?_, ?_, ?_, ?_⟩
        · simp [m₅, m₄, hne_ir]
        · simp [m₅]; omega
        · simp [m₅, m₄, hne_rZ.symm, hne_iZ.symm, hm3Z]
        · simp [m₅, m₄, hne_r1.symm, hne_i1.symm, hm31]
      · simp [m₅]; omega)
    N m₂ ⟨0, Nat.zero_le N, hInv2.1, hInv2.2.1, by simp [hInv2.2.2.1], hInv2.2.2.2.1, hInv2.2.2.2.2⟩
    (by simp [hInv2.2.2.1])
  rcases hwhile with ⟨m_end, t_end, ht_end, hex_end, ⟨k_end, hk_end, hI_end, hi_end, hr_end, hZ_end, h1_end⟩, hrem0⟩
  have hk_eq : k_end = N := by omega
  rw [hk_eq] at hI_end hi_end
  have hfull : Exec P base (1 + (1 + (Stmt.whileNz rZ rem (.seq body (.seq (.inc r1 idx) (.dec r1 rem)))).len))
      B m m_end (1 + (1 + t_end)) :=
    h1.seq (h2.seq (by simpa [Nat.add_assoc, Stmt.len] using hex_end))
  refine ⟨m_end, 1 + (1 + t_end), ?_,
    by simpa [Stmt.forRange, Stmt.len, Stmt.mov, Stmt.inc, Stmt.dec, Nat.add_assoc] using hfull,
    hI_end, hi_end, hrem0, hZ_end, h1_end⟩
  have : N * (stepCap + 2 + 2) = N * (stepCap + 4) := by ring
  omega

end RAMLib


