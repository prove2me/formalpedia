-- Prove2me | Definitions.hex_14.hex_82.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Growth
-- name    : SubsetSumPartialMatch_SubsetSum_RAMLib_Growth
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-27T17:36:20.384838+00:00
-- url     : https://prove2.me/theorems/14821b85-bb3e-4206-b779-3cb5d467fe26
-- title:
--   RAM library II: word lengths and the value-growth bound
-- statement:
--   Word-length arithmetic and the value-growth bound for the logarithmic-cost RAM.
--
--   Write $\lambda(v) = \lfloor \log_2 |v| \rfloor + 2$ (and $\lambda(0)=1$) for the bit length of an integer word (`wordLen`). This file proves the elementary bounds
--   $$\lambda(x \pm y) \le \lambda(x)+\lambda(y),\qquad \lambda(xy) \le \lambda(x)\lambda(y),\qquad \lambda(x / y),\ \lambda(x \bmod y) \le \lambda(x)\lambda(y),$$
--   together with monotonicity and the bound $|v| < 2^{\lambda(v)-1}$.
--
--   The main result is a **value-growth bound**: executing one instruction increases the total bit length of the memory cells in any finite set $S$ by at most the cost charged for that instruction,
--   $$\sum_{a\in S}\lambda(\mathrm{mem}'(a)) + \mathrm{cost} \le \sum_{a\in S}\lambda(\mathrm{mem}(a)) + \mathrm{cost}'.$$
--   Iterating over a run, if a program $P$ on input $w$ outputs the list $u$ and halts with charged cost at most $T$, then
--   $$\sum_{v\in u}\lambda(v) \le T + \sum_{v\in w}\lambda(v) + |u|.$$
--   In particular every output word of a black-box program has bit length bounded by its running-time budget plus the input length; this is how the sizes of names and coefficients produced by subroutines are controlled.
--
--   **Formalization Note** `adrLen d` is the bit length of a direct address $d$, i.e. `wordLen d`.
-- source:
--   Library for the logarithmic-cost random access machine defined in the platform definition SubsetSumPartialMatch_SubsetSum_RAM (mission 'Subset Sum via Partial Match'). Cost model: S. A. Cook and R. A. Reckhow, Time bounded random access machines, J. Comput. System Sci. 7 (1973) 354-375, Section 2 (logarithmic cost criterion); Hoare-style program reasoning after C. A. R. Hoare, An axiomatic basis for computer programming, CACM 12 (1969) 576-580.

import Mathlib
import Definitions.hex_93.hex_1d.Def_SubsetSumPartialMatch_SubsetSum_RAMLib_Core

/-!
# RAM library, part 2: bit-length arithmetic and value growth

* Arithmetic of `wordLen` (sums, products, quotients, remainders).
* Value growth: every value written by an instruction has bit length at most the charge of that
  instruction. Hence over a run, for every finite set `S` of cells,
  `∑_{a∈S} wordLen (mem' a) ≤ ∑_{a∈S} wordLen (mem a) + (cost' - cost)`, and the output of a run
  of cost at most `T` has total bit length at most `T + wordsLen input + #words`.
-/

namespace SubsetSumPartialMatch.SubsetSum

/-! ## `wordLen` arithmetic -/

theorem one_le_wordLen (v : ℤ) : 1 ≤ wordLen v := by unfold wordLen; omega

theorem one_le_adrLen (d : ℕ) : 1 ≤ adrLen d := one_le_wordLen _

theorem wordLen_mono {u v : ℤ} (h : u.natAbs ≤ v.natAbs) : wordLen u ≤ wordLen v := by
  unfold wordLen; have := Nat.size_le_size h; omega

@[simp] theorem wordLen_neg (v : ℤ) : wordLen (-v) = wordLen v := by simp [wordLen]

@[simp] theorem wordLen_natAbs (v : ℤ) : wordLen (v.natAbs : ℤ) = wordLen v := by
  unfold wordLen; rw [Int.natAbs_natCast]

theorem wordLen_natCast (n : ℕ) : wordLen (n : ℤ) = Nat.size n + 1 := by simp [wordLen]

theorem adrLen_mono {d e : ℕ} (h : d ≤ e) : adrLen d ≤ adrLen e :=
  wordLen_mono (by simpa using h)

@[simp] theorem wordLen_zero : wordLen 0 = 1 := by simp [wordLen]

@[simp] theorem wordLen_one : wordLen 1 = 2 := by simp [wordLen]

theorem natAbs_lt_two_pow (v : ℤ) : v.natAbs < 2 ^ (wordLen v - 1) := by
  unfold wordLen; simpa using Nat.lt_size_self v.natAbs

theorem wordLen_le_of_lt_two_pow {v : ℤ} {m : ℕ} (h : v.natAbs < 2 ^ m) : wordLen v ≤ m + 1 := by
  unfold wordLen; have := Nat.size_le.mpr h; omega

theorem wordLen_add_le (x y : ℤ) : wordLen (x + y) ≤ wordLen x + wordLen y := by
  have hx := natAbs_lt_two_pow x
  have hy := natAbs_lt_two_pow y
  have h1 := one_le_wordLen x
  have h2 := one_le_wordLen y
  have : (x + y).natAbs < 2 ^ (wordLen x + wordLen y - 1) := by
    have ha : 2 ^ (wordLen x - 1) ≤ 2 ^ (wordLen x + wordLen y - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hb : 2 ^ (wordLen y - 1) ≤ 2 ^ (wordLen x + wordLen y - 2) :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    have hc : 2 ^ (wordLen x + wordLen y - 1) = 2 * 2 ^ (wordLen x + wordLen y - 2) := by
      rw [← pow_succ']; congr 1; omega
    have := Int.natAbs_add_le x y
    omega
  have := wordLen_le_of_lt_two_pow this
  omega

theorem wordLen_sub_le (x y : ℤ) : wordLen (x - y) ≤ wordLen x + wordLen y := by
  rw [sub_eq_add_neg]; exact (wordLen_add_le x (-y)).trans (by simp)

theorem wordLen_mul_le_add (x y : ℤ) : wordLen (x * y) ≤ wordLen x + wordLen y := by
  have hx := natAbs_lt_two_pow x
  have hy := natAbs_lt_two_pow y
  have h1 := one_le_wordLen x
  have h2 := one_le_wordLen y
  have : (x * y).natAbs < 2 ^ (wordLen x - 1 + (wordLen y - 1)) := by
    rw [Int.natAbs_mul, pow_add]
    exact Nat.mul_lt_mul'' hx hy
  have := wordLen_le_of_lt_two_pow this
  omega

theorem add_le_mul_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : a + b ≤ a * b + 1 := by
  nlinarith

theorem wordLen_mul_le (x y : ℤ) : wordLen (x * y) ≤ wordLen x * wordLen y := by
  have := wordLen_mul_le_add x y
  have h1 := one_le_wordLen x
  have h2 := one_le_wordLen y
  -- (a + b - 1) ≤ a * b
  have hx := natAbs_lt_two_pow x
  have hy := natAbs_lt_two_pow y
  have h3 : (x * y).natAbs < 2 ^ (wordLen x - 1 + (wordLen y - 1)) := by
    rw [Int.natAbs_mul, pow_add]; exact Nat.mul_lt_mul'' hx hy
  have h4 := wordLen_le_of_lt_two_pow h3
  have := add_le_mul_of_one_le h1 h2
  omega

theorem wordLen_div_le (x y : ℤ) : wordLen (x / y) ≤ wordLen x :=
  wordLen_mono (Int.natAbs_ediv_le_natAbs x y)

theorem wordLen_mod_le (x y : ℤ) : wordLen (x % y) ≤ max (wordLen x) (wordLen y) := by
  by_cases hy : y = 0
  · subst hy; simp
  · have h1 := Int.emod_lt x hy
    have h2 := Int.emod_nonneg x hy
    have : (x % y).natAbs ≤ y.natAbs := by omega
    exact (wordLen_mono this).trans (le_max_right _ _)

theorem max_le_mul_of_one_le {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) : max a b ≤ a * b := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]; nlinarith
  · rw [max_eq_left h]; nlinarith

theorem wordLen_div_le_mul (x y : ℤ) : wordLen (x / y) ≤ wordLen x * wordLen y :=
  (wordLen_div_le x y).trans (by have := one_le_wordLen y; nlinarith)

theorem wordLen_mod_le_mul (x y : ℤ) : wordLen (x % y) ≤ wordLen x * wordLen y :=
  (wordLen_mod_le x y).trans (max_le_mul_of_one_le (one_le_wordLen x) (one_le_wordLen y))

/-! ## Value growth -/

theorem sum_wordLen_update_le (S : Finset ℕ) (m : ℕ → ℤ) (d : ℕ) (v : ℤ) :
    ∑ a ∈ S, wordLen (Function.update m d v a) ≤ ∑ a ∈ S, wordLen (m a) + wordLen v := by
  classical
  by_cases hd : d ∈ S
  · have := Finset.sum_update_of_mem (M := ℕ) hd (fun a : ℕ => wordLen (m a)) (wordLen v)
    have e : ∑ a ∈ S, wordLen (Function.update m d v a) =
        ∑ a ∈ S, Function.update (fun a => wordLen (m a)) d (wordLen v) a := by
      apply Finset.sum_congr rfl; intro a _
      by_cases h : a = d
      · subst h; simp
      · simp [Function.update_of_ne h]
    rw [e, this, add_comm]
    gcongr
    exact Finset.sdiff_subset
  · have e : ∑ a ∈ S, wordLen (Function.update m d v a) = ∑ a ∈ S, wordLen (m a) := by
      apply Finset.sum_congr rfl; intro a ha
      have : a ≠ d := fun h => hd (h ▸ ha)
      simp [Function.update_of_ne this]
    omega

/-- One instruction increases the total bit length of any finite set of cells by at most its
charge. -/
theorem sum_wordLen_exec_le (S : Finset ℕ) (i : Instr) (ω : ℕ → Bool) (c : Config) :
    ∑ a ∈ S, wordLen ((exec i ω c).mem a) + c.cost ≤
      ∑ a ∈ S, wordLen (c.mem a) + (exec i ω c).cost := by
  have hw := fun d v => sum_wordLen_update_le S c.mem d v
  cases i with
  | const d v => have := hw d v; simp only [exec, Config.write]; omega
  | add d a b =>
    have := hw d (c.mem a + c.mem b); have := wordLen_add_le (c.mem a) (c.mem b)
    simp only [exec, Config.write]; omega
  | sub d a b =>
    have := hw d (c.mem a - c.mem b); have := wordLen_sub_le (c.mem a) (c.mem b)
    simp only [exec, Config.write]; omega
  | mul d a b =>
    have := hw d (c.mem a * c.mem b); have := wordLen_mul_le (c.mem a) (c.mem b)
    simp only [exec, Config.write]; omega
  | div d a b =>
    have := hw d (c.mem a / c.mem b); have := wordLen_div_le_mul (c.mem a) (c.mem b)
    simp only [exec, Config.write]; omega
  | mod d a b =>
    have := hw d (c.mem a % c.mem b); have := wordLen_mod_le_mul (c.mem a) (c.mem b)
    simp only [exec, Config.write]; omega
  | load d a =>
    have := hw d (c.mem (c.mem a).natAbs); simp only [exec, Config.write]; omega
  | store a s =>
    have := hw (c.mem a).natAbs (c.mem s); simp only [exec, Config.write]; omega
  | jump t => simp [exec]
  | jumpPos b t => simp [exec]
  | rand d =>
    have := hw d (if ω c.coins then 1 else 0)
    have : wordLen (if ω c.coins then 1 else 0) ≤ 2 := by split_ifs <;> simp
    simp only [exec, Config.write]; omega

theorem sum_wordLen_step_le (S : Finset ℕ) (P : Program) (ω : ℕ → Bool) (c : Config) :
    ∑ a ∈ S, wordLen ((step P ω c).mem a) + c.cost ≤
      ∑ a ∈ S, wordLen (c.mem a) + (step P ω c).cost := by
  unfold step
  cases P[c.pc]? with
  | none => exact le_rfl
  | some i => exact sum_wordLen_exec_le S i ω c

theorem sum_wordLen_iterate_le (S : Finset ℕ) (P : Program) (ω : ℕ → Bool) (c : Config)
    (t : ℕ) :
    ∑ a ∈ S, wordLen (((step P ω)^[t] c).mem a) + c.cost ≤
      ∑ a ∈ S, wordLen (c.mem a) + ((step P ω)^[t] c).cost := by
  induction t generalizing c with
  | zero => exact le_rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply]
    have h1 := sum_wordLen_step_le S P ω c
    have h2 := ih (step P ω c)
    omega

/-- Over any stretch of a run, the total bit length of a finite set of cells grows by at most the
cost charged in between. -/
theorem Reaches.sum_wordLen_le {P : Program} {ω : ℕ → Bool} {c c' : Config}
    (h : Reaches P ω c c') (S : Finset ℕ) :
    ∑ a ∈ S, wordLen (c'.mem a) + c.cost ≤ ∑ a ∈ S, wordLen (c.mem a) + c'.cost := by
  obtain ⟨t, rfl⟩ := h; exact sum_wordLen_iterate_le S P ω c t

/-- Single-cell form: `wordLen (mem' a) ≤ wordLen (mem a) + (cost' - cost)`. -/
theorem Reaches.wordLen_le {P : Program} {ω : ℕ → Bool} {c c' : Config}
    (h : Reaches P ω c c') (a : ℕ) :
    wordLen (c'.mem a) + c.cost ≤ wordLen (c.mem a) + c'.cost := by
  simpa using h.sum_wordLen_le {a}

theorem sum_range_wordLen_getD_le (l : List ℤ) (m : ℕ) :
    ∑ i ∈ Finset.range m, wordLen (l.getD i 0) ≤ wordsLen l + m := by
  induction l generalizing m with
  | nil => simp [wordsLen]
  | cons x l ih =>
    cases m with
    | zero => simp
    | succ m =>
      rw [Finset.sum_range_succ']
      have := ih m
      simp only [List.getD_cons_succ, List.getD_cons_zero, wordsLen, List.map_cons,
        List.sum_cons] at this ⊢
      omega

theorem wordsLen_map_range (f : ℕ → ℤ) (m : ℕ) :
    wordsLen ((List.range m).map f) = ∑ i ∈ Finset.range m, wordLen (f i) := by
  unfold wordsLen
  rw [List.map_map]
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]
                 simp

/-- **Value growth for outputs.** The output of a halting run of cost at most `T` has total bit
length at most `T + wordsLen input + (number of output words)`. -/
theorem wordsLen_output_le {P : Program} {ω : ℕ → Bool} {input out : List ℤ} {T : ℝ}
    (ho : Outputs P ω input out) (hc : CostWithin P ω input T) :
    (wordsLen out : ℝ) ≤ T + wordsLen input + out.length := by
  obtain ⟨t, _, hout, hcost⟩ := outputs_costWithin ho hc
  set c := runFor P ω input t
  set m := (c.mem 0).toNat
  have hr : Reaches P ω (initConfig input) c := ⟨t, rfl⟩
  have hS := hr.sum_wordLen_le ((Finset.range m).image (· + 1))
  rw [Finset.sum_image (by intro a _ b _ h; simpa using h),
    Finset.sum_image (by intro a _ b _ h; simpa using h)] at hS
  have hinit : ∑ x ∈ Finset.range m, wordLen ((initConfig input).mem (x + 1)) ≤
      wordsLen input + m := by
    simpa [initConfig, initMem] using sum_range_wordLen_getD_le input m
  have hlen : out.length = m := by rw [← hout]; simp [outputOf, m]
  have hw : wordsLen out = ∑ x ∈ Finset.range m, wordLen (c.mem (x + 1)) := by
    rw [← hout]; unfold outputOf; exact wordsLen_map_range _ _
  have h0 : (initConfig input).cost = 0 := rfl
  have : wordsLen out ≤ c.cost + wordsLen input + out.length := by omega
  calc (wordsLen out : ℝ) ≤ (c.cost : ℝ) + wordsLen input + out.length := by exact_mod_cast this
    _ ≤ T + wordsLen input + out.length := by linarith

/-- Every word of the output has bit length at most `T + wordsLen input + #words`. -/
theorem wordLen_mem_output_le {P : Program} {ω : ℕ → Bool} {input out : List ℤ} {T : ℝ}
    (ho : Outputs P ω input out) (hc : CostWithin P ω input T) {v : ℤ} (hv : v ∈ out) :
    (wordLen v : ℝ) ≤ T + wordsLen input + out.length := by
  have h := wordsLen_output_le ho hc
  have : wordLen v ≤ wordsLen out := by
    unfold wordsLen; exact List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map_of_mem hv)
  exact le_trans (by exact_mod_cast this) h

end SubsetSumPartialMatch.SubsetSum


