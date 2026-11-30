-- Prove2me | Definitions.hex_0c.hex_c9.Def_CS494X_N1
-- name    : CS494X_N1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:20:39.240057+00:00
-- url     : https://prove2.me/theorems/0cc91eba-e9af-5e95-a7e1-b249f9863212
-- title:
--   Catalytic sorting machine library, part N1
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

import Mathlib
import Definitions.hex_b1.hex_bf.Def_CSL_Sorting_Local_Columnsort_ColumnsortParameters

section
set_option autoImplicit false
namespace CS494S.Net
def cs (c0 : ℕ) : ℕ → ℕ
  | 0 => c0
  | k + 1 => cs c0 k + (cs c0 k - 2) / 2
def as (c0 k : ℕ) : ℕ := (cs c0 k - 2) / 2
def phaseMap (M s : ℕ) (φ r : ℕ) : ℕ :=
  if φ = 0 then r
  else if φ = 1 then (r % M / (M / s)) * M + (r % M % (M / s)) * s + r / M
  else if φ = 2 then (r % s) * M + r / s
  else if r < M / 2 then r else if r < M then s * M - M + r else r - M / 2
def finalMap (M s p : ℕ) : ℕ :=
  if p < M / 2 then p else if s * M - M / 2 ≤ p then p + M - s * M else p + M / 2
def fout (c0 : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | k + 1, p =>
    let M := 2 ^ cs c0 k
    let f := finalMap M (2 ^ as c0 k) p
    (f / M) * M + fout c0 k (f % M)
def wire (c0 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, r => r
  | k + 1, j, r =>
    let M := 2 ^ cs c0 k
    let s := 2 ^ as c0 k
    let φ := j / 4 ^ k
    let j' := j % 4 ^ k
    let inner := (r / M) * M + wire c0 k j' (r % M)
    if j' = 0 ∧ φ ≠ 0 then
      let r' := phaseMap M s φ inner
      (r' / M) * M + fout c0 k (r' % M)
    else inner
def gsort (g : ℕ) (Y : ℕ → ℕ) (r : ℕ) : ℕ :=
  ((List.ofFn (fun j : Fin g => Y (r / g * g + j))).insertionSort (· ≤ ·)).getD (r % g) 0
def runNet (c0 K : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => gsort (2 ^ c0) (fun r => f (wire c0 K 0 r))
  | j + 1 => gsort (2 ^ c0) (fun r => runNet c0 K f j (wire c0 K (j + 1) r))
def netOut (c0 K : ℕ) (f : ℕ → ℕ) (p : ℕ) : ℕ := runNet c0 K f (4 ^ K - 1) (fout c0 K p)
end CS494S.Net
end

section
set_option autoImplicit false
namespace CS494S.Net
theorem cs_ge (c0 k : ℕ) : c0 ≤ cs c0 k := by
  induction k with
  | zero => simp [cs]
  | succ k ih => simp only [cs]; omega
theorem cs_succ' (c0 k : ℕ) : cs c0 (k + 1) = cs c0 k + as c0 k := rfl
theorem as_le (c0 k : ℕ) : as c0 k ≤ cs c0 k := by unfold as; omega
theorem pow_cs_succ (c0 k : ℕ) : 2 ^ cs c0 (k + 1) = 2 ^ as c0 k * 2 ^ cs c0 k := by
  rw [cs_succ', pow_add, mul_comm]
theorem q_mul_s (c0 k : ℕ) : 2 ^ cs c0 k / 2 ^ as c0 k * 2 ^ as c0 k = 2 ^ cs c0 k := by
  rw [Nat.div_mul_cancel (Nat.pow_dvd_pow 2 (as_le c0 k))]
theorem M_half (c0 k : ℕ) (hc0 : 4 ≤ c0) : 2 * (2 ^ cs c0 k / 2) = 2 ^ cs c0 k := by
  have h := cs_ge c0 k
  obtain ⟨t, ht⟩ : ∃ t, cs c0 k = t + 1 := ⟨cs c0 k - 1, by omega⟩
  rw [ht, pow_succ]; omega
theorem colsort_cond (c0 k : ℕ) (hc0 : 4 ≤ c0) :
    2 * 2 ^ as c0 k * (2 ^ as c0 k + 1) ≤ 2 ^ cs c0 k := by
  have h := cs_ge c0 k
  have h1 : 2 * as c0 k + 2 ≤ cs c0 k := by unfold as; omega
  have h2 : as c0 k + 2 ≤ cs c0 k := by unfold as; omega
  have e1 : 2 * 2 ^ as c0 k * (2 ^ as c0 k + 1) = 2 ^ (2 * as c0 k + 1) + 2 ^ (as c0 k + 1) := by
    ring
  rw [e1]
  have a1 : 2 ^ (2 * as c0 k + 1) ≤ 2 ^ (cs c0 k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a2 : 2 ^ (as c0 k + 1) ≤ 2 ^ (cs c0 k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have a3 : 2 ^ cs c0 k = 2 * 2 ^ (cs c0 k - 1) := by
    rw [← pow_succ']; congr 1; omega
  omega
theorem g_dvd_M (c0 k : ℕ) : 2 ^ c0 ∣ 2 ^ cs c0 k := Nat.pow_dvd_pow 2 (cs_ge c0 k)
theorem lt_mul_of_div {A B M s : ℕ} (hA : A < s) (hB : B < M) : A * M + B < s * M := by
  have : (A + 1) * M ≤ s * M := Nat.mul_le_mul_right M hA
  rw [add_mul, one_mul] at this; omega
theorem phaseMap_lt (M s φ r : ℕ) (hs : 0 < s) (hsM : M / s * s = M) (hr : r < s * M) :
    phaseMap M s φ r < s * M := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hr
    · exact h
  have hsM' : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  unfold phaseMap
  split_ifs with h0 h1 h2 h3 h4
  · exact hr
  · set q := M / s
    have hq : 0 < q := by
      rcases Nat.eq_zero_or_pos q with h | h
      · rw [h] at hsM; omega
      · exact h
    have hrM : r % M < M := Nat.mod_lt _ hM
    have hA : r % M / q < s := by
      rw [Nat.div_lt_iff_lt_mul hq, mul_comm]; omega
    have hB1 : r % M % q < q := Nat.mod_lt _ hq
    have hB2 : r / M < s := by rw [Nat.div_lt_iff_lt_mul hM]; exact hr
    have hB : r % M % q * s + r / M < M := by
      have : (r % M % q + 1) * s ≤ q * s := Nat.mul_le_mul_right s hB1
      rw [add_mul, one_mul] at this; omega
    have := lt_mul_of_div hA hB; omega
  · have hA : r % s < s := Nat.mod_lt _ hs
    have hB : r / s < M := by rw [Nat.div_lt_iff_lt_mul hs, mul_comm]; exact hr
    exact lt_mul_of_div hA hB
  · omega
  · omega
  · omega
theorem finalMap_lt (M s p : ℕ) (hs : 0 < s) (hp : p < s * M) : finalMap M s p < s * M := by
  have hsM' : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  unfold finalMap
  obtain ⟨N, hN⟩ : ∃ N, N = s * M := ⟨_, rfl⟩
  rw [← hN] at hp hsM' ⊢
  by_cases h1 : p < M / 2
  · rw [if_pos h1]; omega
  · rw [if_neg h1]
    by_cases h2 : N - M / 2 ≤ p
    · rw [if_pos h2]; omega
    · rw [if_neg h2]; omega
theorem gsort_local (g M b r : ℕ) (Y1 Y2 : ℕ → ℕ) (hg : 0 < g) (hgM : g ∣ M) (hr : r < M)
    (h : ∀ i < M, Y1 (b * M + i) = Y2 i) : gsort g Y1 (b * M + r) = gsort g Y2 r := by
  obtain ⟨m, rfl⟩ := hgM
  have e1 : (b * (g * m) + r) / g = b * m + r / g := by
    rw [show b * (g * m) + r = r + g * (b * m) by ring, Nat.add_mul_div_left _ _ hg]; ring
  have e2 : (b * (g * m) + r) % g = r % g := by
    rw [show b * (g * m) + r = r + g * (b * m) by ring, Nat.add_mul_mod_self_left]
  have hrg : r / g < m := by rw [Nat.div_lt_iff_lt_mul hg, mul_comm]; exact hr
  unfold gsort
  rw [e1, e2]
  congr 3
  funext j
  have hj := j.isLt
  have : r / g * g + j < g * m := by
    have : (r / g + 1) * g ≤ m * g := Nat.mul_le_mul_right g hrg
    rw [add_mul, one_mul] at this; rw [mul_comm g m]; omega
  rw [← h _ this]
  congr 1; ring
theorem gsort_congr (g M r : ℕ) (Y1 Y2 : ℕ → ℕ) (hg : 0 < g) (hgM : g ∣ M) (hr : r < M)
    (h : ∀ i < M, Y1 i = Y2 i) : gsort g Y1 r = gsort g Y2 r := by
  have := gsort_local g M 0 r Y1 Y2 hg hgM hr (by simpa using h)
  simpa using this
theorem divmod_block (M b i : ℕ) (hi : i < M) : (b * M + i) / M = b ∧ (b * M + i) % M = i := by
  have hM : 0 < M := by omega
  constructor
  · rw [show b * M + i = i + M * b by ring, Nat.add_mul_div_left _ _ hM, Nat.div_eq_of_lt hi]
    simp
  · rw [show b * M + i = i + M * b by ring, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi]
end CS494S.Net
end

section
set_option autoImplicit false
namespace CS494S.Net
theorem wire_succ_then (c0 k j b i : ℕ) (hi : i < 2 ^ cs c0 k) (h : j % 4 ^ k = 0 ∧ j / 4 ^ k ≠ 0) :
    wire c0 (k + 1) j (b * 2 ^ cs c0 k + i) =
      phaseMap (2 ^ cs c0 k) (2 ^ as c0 k) (j / 4 ^ k) (b * 2 ^ cs c0 k + wire c0 k (j % 4 ^ k) i)
        / 2 ^ cs c0 k * 2 ^ cs c0 k +
      fout c0 k (phaseMap (2 ^ cs c0 k) (2 ^ as c0 k) (j / 4 ^ k)
        (b * 2 ^ cs c0 k + wire c0 k (j % 4 ^ k) i) % 2 ^ cs c0 k) := by
  have hd := divmod_block (2 ^ cs c0 k) b i hi
  simp only [wire, hd.1, hd.2]
  rw [if_pos h]
theorem wire_succ_else (c0 k j b i : ℕ) (hi : i < 2 ^ cs c0 k) (h : ¬ (j % 4 ^ k = 0 ∧ j / 4 ^ k ≠ 0)) :
    wire c0 (k + 1) j (b * 2 ^ cs c0 k + i) = b * 2 ^ cs c0 k + wire c0 k (j % 4 ^ k) i := by
  have hd := divmod_block (2 ^ cs c0 k) b i hi
  simp only [wire, hd.1, hd.2]
  rw [if_neg h]
theorem fout_succ (c0 k p : ℕ) :
    fout c0 (k + 1) p = finalMap (2 ^ cs c0 k) (2 ^ as c0 k) p / 2 ^ cs c0 k * 2 ^ cs c0 k +
      fout c0 k (finalMap (2 ^ cs c0 k) (2 ^ as c0 k) p % 2 ^ cs c0 k) := rfl
theorem block_lt (c0 k r : ℕ) (hr : r < 2 ^ cs c0 (k + 1)) :
    r / 2 ^ cs c0 k < 2 ^ as c0 k := by
  rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_cs_succ]; exact hr
theorem block_decomp (M r : ℕ) : r = r / M * M + r % M := (Nat.div_add_mod' r M).symm
theorem fout_lt' (c0 K p : ℕ) (hc0 : 4 ≤ c0) (hp : p < 2 ^ cs c0 K) : fout c0 K p < 2 ^ cs c0 K := by
  induction K generalizing p with
  | zero => simpa [fout] using hp
  | succ k ih =>
    rw [fout_succ]
    have hM : 0 < 2 ^ cs c0 k := by positivity
    have hs : 0 < 2 ^ as c0 k := by positivity
    have hp' : p < 2 ^ as c0 k * 2 ^ cs c0 k := by rw [← pow_cs_succ]; exact hp
    have hf := finalMap_lt (2 ^ cs c0 k) (2 ^ as c0 k) p hs hp'
    rw [pow_cs_succ]
    apply lt_mul_of_div
    · rw [Nat.div_lt_iff_lt_mul hM]; exact hf
    · exact ih _ (Nat.mod_lt _ hM)
theorem wire_lt' (c0 K j r : ℕ) (hc0 : 4 ≤ c0) (hj : j < 4 ^ K) (hr : r < 2 ^ cs c0 K) :
    wire c0 K j r < 2 ^ cs c0 K := by
  induction K generalizing j r with
  | zero => simpa [wire] using hr
  | succ k ih =>
    have hM : 0 < 2 ^ cs c0 k := by positivity
    have hs : 0 < 2 ^ as c0 k := by positivity
    have hP : 0 < 4 ^ k := by positivity
    have hb := block_lt c0 k r hr
    have hi : r % 2 ^ cs c0 k < 2 ^ cs c0 k := Nat.mod_lt _ hM
    have hw := ih (j % 4 ^ k) (r % 2 ^ cs c0 k) (Nat.mod_lt _ hP) hi
    rw [block_decomp (2 ^ cs c0 k) r, pow_cs_succ]
    by_cases h : j % 4 ^ k = 0 ∧ j / 4 ^ k ≠ 0
    · rw [wire_succ_then c0 k j _ _ hi h]
      have hin : r / 2 ^ cs c0 k * 2 ^ cs c0 k + wire c0 k (j % 4 ^ k) (r % 2 ^ cs c0 k) <
          2 ^ as c0 k * 2 ^ cs c0 k := lt_mul_of_div hb hw
      have hph := phaseMap_lt (2 ^ cs c0 k) (2 ^ as c0 k) (j / 4 ^ k) _ hs (q_mul_s c0 k) hin
      apply lt_mul_of_div
      · rw [Nat.div_lt_iff_lt_mul hM]; exact hph
      · exact fout_lt' c0 k _ hc0 (Nat.mod_lt _ hM)
    · rw [wire_succ_else c0 k j _ _ hi h]
      exact lt_mul_of_div hb hw
def Aph (c0 k : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | φ + 1 => fun x =>
    netOut c0 k (fun i => Aph c0 k f φ
      (phaseMap (2 ^ cs c0 k) (2 ^ as c0 k) (φ + 1) x / 2 ^ cs c0 k * 2 ^ cs c0 k + i))
      (phaseMap (2 ^ cs c0 k) (2 ^ as c0 k) (φ + 1) x % 2 ^ cs c0 k)
theorem divmod_P (P j φ j' : ℕ) (hP : 0 < P) (h : j = j' + P * φ) (hj' : j' < P) :
    j / P = φ ∧ j % P = j' := (Nat.div_mod_unique hP).2 ⟨h.symm, hj'⟩
theorem runNet_succ (c0 k : ℕ) (hc0 : 4 ≤ c0) (f : ℕ → ℕ) :
    ∀ j, j < 4 ^ (k + 1) → ∀ b r, b < 2 ^ as c0 k → r < 2 ^ cs c0 k →
      runNet c0 (k + 1) f j (b * 2 ^ cs c0 k + r) =
        runNet c0 k (fun i => Aph c0 k f (j / 4 ^ k) (b * 2 ^ cs c0 k + i)) (j % 4 ^ k) r := by
  have hM : 0 < 2 ^ cs c0 k := by positivity
  have hs : 0 < 2 ^ as c0 k := by positivity
  have hP : 0 < 4 ^ k := by positivity
  have hg : 0 < 2 ^ c0 := by positivity
  have hgM := g_dvd_M c0 k
  intro j
  induction j with
  | zero =>
    intro _ b r hb hr
    simp only [runNet, Nat.zero_div, Nat.zero_mod]
    apply gsort_local _ _ _ _ _ _ hg hgM hr
    intro i hi
    rw [wire_succ_else c0 k 0 b i hi (by simp)]
    simp [Aph]
  | succ j ih =>
    intro hj b r hb hr
    have hjj : j < 4 ^ (k + 1) := by omega
    have hdm := Nat.div_add_mod (j + 1) (4 ^ k)
    rcases Nat.eq_zero_or_pos ((j + 1) % 4 ^ k) with h0 | h0
    · 
      obtain ⟨φ, hφ⟩ : ∃ φ, (j + 1) / 4 ^ k = φ + 1 := by
        rcases Nat.eq_zero_or_pos ((j + 1) / 4 ^ k) with h1 | h1
        · rw [h1, h0] at hdm; omega
        · exact ⟨_, (Nat.succ_pred_eq_of_pos h1).symm⟩
      have hjd : j / 4 ^ k = φ ∧ j % 4 ^ k = 4 ^ k - 1 := by
        apply divmod_P _ _ _ _ hP _ (by omega)
        rw [hφ, h0] at hdm
        have : 4 ^ k * (φ + 1) = 4 ^ k * φ + 4 ^ k := by ring
        omega
      rw [h0, hφ]
      simp only [runNet]
      apply gsort_local _ _ _ _ _ _ hg hgM hr
      intro i hi
      have hcond : (j + 1) % 4 ^ k = 0 ∧ (j + 1) / 4 ^ k ≠ 0 := ⟨h0, by omega⟩
      rw [wire_succ_then c0 k (j + 1) b i hi hcond, h0, hφ]
      have hw := wire_lt' c0 k 0 i hc0 hP hi
      have hin : b * 2 ^ cs c0 k + wire c0 k 0 i < 2 ^ as c0 k * 2 ^ cs c0 k := lt_mul_of_div hb hw
      have hph := phaseMap_lt (2 ^ cs c0 k) (2 ^ as c0 k) (φ + 1) _ hs (q_mul_s c0 k) hin
      have hb' : phaseMap (2 ^ cs c0 k) (2 ^ as c0 k) (φ + 1) (b * 2 ^ cs c0 k + wire c0 k 0 i)
          / 2 ^ cs c0 k < 2 ^ as c0 k := by rw [Nat.div_lt_iff_lt_mul hM]; exact hph
      rw [ih hjj _ _ hb' (fout_lt' c0 k _ hc0 (Nat.mod_lt _ hM)), hjd.1, hjd.2]
      rfl
    · obtain ⟨j'', hj''⟩ : ∃ j'', (j + 1) % 4 ^ k = j'' + 1 :=
        ⟨_, (Nat.succ_pred_eq_of_pos h0).symm⟩
      have hlt := Nat.mod_lt (j + 1) hP
      have hjd : j / 4 ^ k = (j + 1) / 4 ^ k ∧ j % 4 ^ k = j'' := by
        apply divmod_P _ _ _ _ hP _ (by omega)
        omega
      rw [hj'']
      simp only [runNet]
      apply gsort_local _ _ _ _ _ _ hg hgM hr
      intro i hi
      have hcond : ¬ ((j + 1) % 4 ^ k = 0 ∧ (j + 1) / 4 ^ k ≠ 0) := by omega
      rw [wire_succ_else c0 k (j + 1) b i hi hcond, hj'']
      have hw := wire_lt' c0 k (j'' + 1) i hc0 (by omega) hi
      rw [ih hjj _ _ hb hw, hjd.1, hjd.2]
theorem netOut_succ (c0 k : ℕ) (hc0 : 4 ≤ c0) (f : ℕ → ℕ) (p : ℕ) (hp : p < 2 ^ cs c0 (k + 1)) :
    netOut c0 (k + 1) f p =
      netOut c0 k (fun i => Aph c0 k f 3
        (finalMap (2 ^ cs c0 k) (2 ^ as c0 k) p / 2 ^ cs c0 k * 2 ^ cs c0 k + i))
        (finalMap (2 ^ cs c0 k) (2 ^ as c0 k) p % 2 ^ cs c0 k) := by
  have hM : 0 < 2 ^ cs c0 k := by positivity
  have hs : 0 < 2 ^ as c0 k := by positivity
  have hP : 0 < 4 ^ k := by positivity
  have hp' : p < 2 ^ as c0 k * 2 ^ cs c0 k := by rw [← pow_cs_succ]; exact hp
  have hf := finalMap_lt (2 ^ cs c0 k) (2 ^ as c0 k) p hs hp'
  have hb : finalMap (2 ^ cs c0 k) (2 ^ as c0 k) p / 2 ^ cs c0 k < 2 ^ as c0 k := by
    rw [Nat.div_lt_iff_lt_mul hM]; exact hf
  have e4 : 4 ^ (k + 1) - 1 = (4 ^ k - 1) + 4 ^ k * 3 := by
    rw [pow_succ]; omega
  have hjd : (4 ^ (k + 1) - 1) / 4 ^ k = 3 ∧ (4 ^ (k + 1) - 1) % 4 ^ k = 4 ^ k - 1 :=
    divmod_P _ _ _ _ hP e4 (by omega)
  unfold netOut
  rw [fout_succ, runNet_succ c0 k hc0 f _ (by omega) _ _ hb
    (fout_lt' c0 k _ hc0 (Nat.mod_lt _ hM)), hjd.1, hjd.2]
end CS494S.Net
end

section
set_option autoImplicit false
namespace CS494S.Net
open CSL.Columnsort
def bs (M : ℕ) (F : ℕ → ℕ) (x : ℕ) : ℕ :=
  ((List.ofFn (fun i : Fin M => F (x / M * M + i))).insertionSort (· ≤ ·)).getD (x % M) 0
def Bph (M s : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => f
  | φ + 1 => fun x => bs M (Bph M s f φ) (phaseMap M s (φ + 1) x)
theorem bs_block (M : ℕ) (F : ℕ → ℕ) (b t : ℕ) (ht : t < M) :
    bs M F (b * M + t) = ((List.ofFn (fun i : Fin M => F (b * M + i))).insertionSort (· ≤ ·)).getD t 0 := by
  unfold bs; rw [(divmod_block M b t ht).1, (divmod_block M b t ht).2]
section helpers
variable {α : Type*} [LinearOrder α]
theorem ofFn_sortColumn' {n : ℕ} (h : Fin n → α) :
    List.ofFn (sortColumn h) = (List.ofFn h).insertionSort (· ≤ ·) :=
  List.eq_of_perm_of_sorted ((sortColumn_perm h).trans (List.perm_insertionSort _ _).symm)
    (sortColumn_monotone h).ofFn_sorted (List.sorted_insertionSort _ _)
theorem sortColumn_getD {n : ℕ} (h : Fin n → α) (i : Fin n) (d : α) :
    sortColumn h i = ((List.ofFn h).insertionSort (· ≤ ·)).getD i d := by
  rw [← ofFn_sortColumn']; simp [List.getD_eq_getElem?_getD]
theorem sortColumn_const {n : ℕ} (h : Fin n → α) (c : α) (hc : ∀ i, h i = c) (i : Fin n) :
    sortColumn h i = c := hc _
end helpers
theorem ofFn_len {β : Type*} (n n' : ℕ) (h : n = n') (g : ℕ → β) :
    List.ofFn (fun t : Fin n => g t) = List.ofFn (fun t : Fin n' => g t) := by subst h; rfl
theorem insertionSort_map_coe (L : List ℕ) :
    (L.map (fun x : ℕ => (x : WithTop ℕ))).insertionSort (· ≤ ·) =
      (L.insertionSort (· ≤ ·)).map (fun x : ℕ => (x : WithTop ℕ)) := by
  apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
  · exact (List.perm_insertionSort _ _).trans ((List.perm_insertionSort _ L).symm.map _)
  · exact List.sorted_insertionSort _ _
  · exact List.Pairwise.map _ (fun a b h => WithTop.coe_le_coe.2 h) (List.sorted_insertionSort _ L)
theorem sortColumn_coe (n : ℕ) (g : ℕ → ℕ) (i : Fin n) :
    sortColumn (fun t : Fin n => ((g t : ℕ) : WithTop ℕ)) i =
      ((((List.ofFn (fun t : Fin n => g t)).insertionSort (· ≤ ·)).getD i 0 : ℕ) : WithTop ℕ) := by
  rw [sortColumn_getD _ i ((0 : ℕ) : WithTop ℕ)]
  rw [show List.ofFn (fun t : Fin n => ((g t : ℕ) : WithTop ℕ)) =
      (List.ofFn (fun t : Fin n => g t)).map (fun x : ℕ => (x : WithTop ℕ)) by
      rw [List.map_ofFn]; rfl, insertionSort_map_coe, List.getD_map]
section pipe
variable (M s : ℕ) (f : ℕ → ℕ)
def Fin_in : Fin s → Fin (M / s * s * 1) → WithTop ℕ := fun a t => ((f (a * M + t) : ℕ) : WithTop ℕ)
variable {M s}
theorem S0 (hq : M / s * s = M) (a : Fin s) (t : Fin (M / s * s * 1)) :
    sortColumn (Fin_in M s f a) t = ((bs M f (a * M + t) : ℕ) : WithTop ℕ) := by
  have ht : (t : ℕ) < M := lt_of_lt_of_eq t.isLt (by rw [mul_one, hq])
  rw [bs_block M f _ _ ht]
  refine (sortColumn_coe _ (fun x => f (a * M + x)) t).trans ?_
  rw [ofFn_len _ M (by rw [mul_one, hq]) (fun x => f (a * M + x))]
theorem S1 (hq : M / s * s = M) (c : Fin s) (t : Fin (s * (M / s * 1))) :
    newColumnKeys (M / s) s 1 one_pos c (Fin_in M s f) t =
      ((Bph M s f 1 (c * M + t) : ℕ) : WithTop ℕ) := by
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; have := t.isLt; simp at this
    · exact h
  have ht : (t : ℕ) < M := lt_of_lt_of_eq t.isLt (by rw [mul_one, mul_comm, hq])
  simp only [newColumnKeys, stripeKeys]
  rw [S0 f hq]
  simp only [Bph, phaseMap, if_neg (show (1 : ℕ) ≠ 0 by decide), if_true,
    (divmod_block M c t ht).1, (divmod_block M c t ht).2]
  congr 2
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat, stripeIndex, Nat.mod_one]
  ring
theorem S2 (hq : M / s * s = M) (u : Fin (s * (M / s))) (c : Fin s) (v : Fin 1) :
    afterStepFourKeys (M / s) s 1 one_pos (Fin_in M s f) u c v =
      ((bs M (Bph M s f 1) (c * M + u) : ℕ) : WithTop ℕ) := by
  have hu : (u : ℕ) < M := lt_of_lt_of_eq u.isLt (by rw [mul_comm, hq])
  have hv : (v : ℕ) = 0 := by have := v.isLt; omega
  have hfun : newColumnKeys (M / s) s 1 one_pos c (Fin_in M s f) =
      fun t : Fin (s * (M / s * 1)) => (((fun x => Bph M s f 1 (c * M + x)) t : ℕ) : WithTop ℕ) :=
    funext (S1 f hq c)
  unfold afterStepFourKeys
  rw [hfun]
  refine (sortColumn_coe _ (fun x => Bph M s f 1 (c * M + x)) _).trans ?_
  rw [ofFn_len _ M (by rw [mul_one, mul_comm, hq]) (fun x => Bph M s f 1 (c * M + x)),
    bs_block M _ _ _ hu]
  simp [hv]
theorem S3 (hq : M / s * s = M) (n : ℕ) (hn : n < s * M) :
    stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f) (n : ℤ) =
      ((Bph M s f 2 n : ℕ) : WithTop ℕ) := by
  have hs : 0 < s := by
    rcases Nat.eq_zero_or_pos s with h | h
    · subst h; simp at hn
    · exact h
  have hsz : s * (M / s) * (s * 1) = s * M := by rw [mul_one, mul_assoc, hq]
  unfold stepFourTapeKeys
  rw [dif_pos ⟨by positivity, by rw [hsz]; exact_mod_cast hn⟩]
  simp only
  rw [S2 f hq]
  have hM : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · subst h; simp at hn
    · exact h
  simp only [Bph, phaseMap, if_neg (show (2 : ℕ) ≠ 0 by decide),
    if_neg (show (2 : ℕ) ≠ 1 by decide), if_true]
  congr 2
  simp [finProdFinEquiv_symm_apply, Fin.coe_divNat, Fin.coe_modNat]
theorem S3lo (i : ℤ) (hi : i < 0) :
    stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f) i = ⊥ := by
  unfold stepFourTapeKeys
  rw [dif_neg (by omega), if_pos hi]
theorem S3hi (hq : M / s * s = M) (i : ℤ) (hi : ((s * M : ℕ) : ℤ) ≤ i) :
    stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f) i = ⊤ := by
  have hsz : s * (M / s) * (s * 1) = s * M := by rw [mul_one, mul_assoc, hq]
  unfold stepFourTapeKeys
  rw [dif_neg (by rw [hsz]; omega), if_neg (by omega)]
end pipe
theorem bo_zero (B n : ℕ) : blockOrigin B 0 (n : ℤ) = ((n / B * B : ℕ) : ℤ) := by
  simp [blockOrigin]
theorem bslot_zero (B n : ℕ) (hB : 0 < B) : (blockSlot B hB 0 (n : ℤ) : ℕ) = n % B := by
  simp only [blockSlot, bo_zero]
  have := Nat.div_add_mod' n B
  omega
theorem bo_neg (B H n : ℕ) :
    blockOrigin B (-(H : ℤ)) (n : ℤ) = (((n + H) / B * B : ℕ) : ℤ) - H := by
  simp only [blockOrigin]
  push_cast
  rw [show (n : ℤ) - -(H : ℤ) = ((n + H : ℕ) : ℤ) by push_cast; ring, ← Int.natCast_div]
  push_cast; ring
theorem bslot_neg (B H n : ℕ) (hB : 0 < B) :
    (blockSlot B hB (-(H : ℤ)) (n : ℤ) : ℕ) = (n + H) % B := by
  simp only [blockSlot, bo_neg]
  have := Nat.div_add_mod' (n + H) B
  omega
end CS494S.Net
end

section
set_option autoImplicit false
namespace CS494S.Net
open CSL.Columnsort
section lists
variable {α : Type*} [LinearOrder α]
theorem ins_bot [OrderBot α] (H : ℕ) (L : List α) :
    (List.replicate H ⊥ ++ L).insertionSort (· ≤ ·) = List.replicate H ⊥ ++ L.insertionSort (· ≤ ·) := by
  apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
  · exact (List.perm_insertionSort _ _).trans ((List.perm_insertionSort _ L).symm.append_left _)
  · exact List.sorted_insertionSort _ _
  · refine List.pairwise_append.2 ⟨List.pairwise_replicate.2 (Or.inr le_rfl),
      List.sorted_insertionSort _ _, fun a ha b _ => ?_⟩
    rw [List.eq_of_mem_replicate ha]; exact bot_le
theorem ins_top [OrderTop α] (H : ℕ) (L : List α) :
    (L ++ List.replicate H ⊤).insertionSort (· ≤ ·) = L.insertionSort (· ≤ ·) ++ List.replicate H ⊤ := by
  apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
  · exact (List.perm_insertionSort _ _).trans ((List.perm_insertionSort _ L).symm.append_right _)
  · exact List.sorted_insertionSort _ _
  · refine List.pairwise_append.2 ⟨List.sorted_insertionSort _ _,
      List.pairwise_replicate.2 (Or.inr le_rfl), fun a _ b hb => ?_⟩
    rw [List.eq_of_mem_replicate hb]; exact le_top
end lists
theorem ofFn_split {β : Type*} (H : ℕ) (g : ℕ → β) :
    List.ofFn (fun t : Fin (H + H) => g t) =
      List.ofFn (fun t : Fin H => g t) ++ List.ofFn (fun t : Fin H => g (H + t)) := by
  rw [List.ofFn_add]; simp [Nat.add_comm]
section pipe2
variable {M s : ℕ} (f : ℕ → ℕ)
theorem S4mid (hq : M / s * s = M) (hB : 0 < M) (n : ℕ) (hn : n < s * M) :
    blockSortKeys M hB 0 (stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f)) (n : ℤ) =
      ((bs M (Bph M s f 2) n : ℕ) : WithTop ℕ) := by
  unfold blockSortKeys
  have hfun : (fun j : Fin M => stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f)
      (blockOrigin M 0 (n : ℤ) + ((j : ℕ) : ℤ))) =
      fun j : Fin M => (((fun x => Bph M s f 2 (n / M * M + x)) j : ℕ) : WithTop ℕ) := by
    funext j
    rw [bo_zero, show ((n / M * M : ℕ) : ℤ) + ((j : ℕ) : ℤ) = ((n / M * M + j : ℕ) : ℤ) by
      push_cast; ring]
    apply S3 f hq
    apply lt_mul_of_div _ j.isLt
    rw [Nat.div_lt_iff_lt_mul hB]; exact hn
  rw [hfun]
  refine (sortColumn_coe _ (fun x => Bph M s f 2 (n / M * M + x)) _).trans ?_
  rw [bslot_zero]
  rfl
theorem S4lo (hB : 0 < M) (i : ℤ) (hi : i < 0) :
    blockSortKeys M hB 0 (stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f)) i = ⊥ := by
  unfold blockSortKeys
  apply sortColumn_const _ _ (fun j => ?_)
  apply S3lo
  have hb := blockOrigin_bounds M hB 0 i
  have ho : blockOrigin M 0 i = (i / M) * M := by simp [blockOrigin]
  rw [ho] at hb ⊢
  have hj := j.isLt
  have hM : (0 : ℤ) < M := by exact_mod_cast hB
  rcases lt_or_ge (i / (M : ℤ)) 0 with hk | hk
  · have : i / (M : ℤ) ≤ -1 := by omega
    have : i / (M : ℤ) * M ≤ -M := by nlinarith
    have : ((j : ℕ) : ℤ) < M := by exact_mod_cast hj
    omega
  · have : 0 ≤ i / (M : ℤ) * M := mul_nonneg hk hM.le
    omega
theorem S4hi (hq : M / s * s = M) (hB : 0 < M) (i : ℤ) (hi : ((s * M : ℕ) : ℤ) ≤ i) :
    blockSortKeys M hB 0 (stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f)) i = ⊤ := by
  unfold blockSortKeys
  apply sortColumn_const _ _ (fun j => ?_)
  apply S3hi f hq
  have hb := blockOrigin_bounds M hB 0 i
  have ho : blockOrigin M 0 i = (i / M) * M := by simp [blockOrigin]
  rw [ho] at hb ⊢
  have hM : (0 : ℤ) < M := by exact_mod_cast hB
  push_cast at hi ⊢
  have hk : (s : ℤ) ≤ i / (M : ℤ) := by
    by_contra h
    push Not at h
    have : i / (M : ℤ) ≤ s - 1 := by omega
    have : i / (M : ℤ) * M ≤ (s - 1) * M := by nlinarith
    nlinarith
  have : (s : ℤ) * M ≤ i / (M : ℤ) * M := by nlinarith
  have : (0 : ℤ) ≤ ((j : ℕ) : ℤ) := by positivity
  linarith
end pipe2
end CS494S.Net
end

section
set_option autoImplicit false
namespace CS494S.Net
open CSL.Columnsort
theorem getD_rep_bot (H n : ℕ) (l : List ℕ) (hn : n < l.length) :
    (List.replicate H (⊥ : WithTop ℕ) ++ l.map (fun x : ℕ => (x : WithTop ℕ))).getD (n + H) ⊥ =
      ((l.getD n 0 : ℕ) : WithTop ℕ) := by
  rw [List.getD_eq_getElem _ _ (by simp <;> omega), List.getElem_append_right (by simp <;> omega),
    List.getElem_map, List.getD_eq_getElem _ _ hn]
  simp
theorem getD_rep_top (H n : ℕ) (l : List ℕ) (hn : n < l.length) :
    (l.map (fun x : ℕ => (x : WithTop ℕ)) ++ List.replicate H (⊤ : WithTop ℕ)).getD n ⊤ =
      ((l.getD n 0 : ℕ) : WithTop ℕ) := by
  rw [List.getD_eq_getElem _ _ (by simp <;> omega), List.getElem_append_left (by simp <;> omega),
    List.getElem_map, List.getD_eq_getElem _ _ hn]
theorem bsk_cast (B B' : ℕ) (h : B = B') (hB : 0 < B) (hB' : 0 < B') (off : ℤ) (T : ℤ → WithTop ℕ) :
    blockSortKeys B hB off T = blockSortKeys B' hB' off T := by subst h; rfl
section pipe3
abbrev T2 (M s : ℕ) (f : ℕ → ℕ) (hB : 0 < M) : ℤ → WithTop ℕ :=
  blockSortKeys M hB 0 (stepFourTapeKeys (M / s) s 1 one_pos (Fin_in M s f))
variable {M s : ℕ} (f : ℕ → ℕ)
theorem Omid (hq : M / s * s = M) (hM2 : 2 * (M / 2) = M) (hB : 0 < M) (n : ℕ)
    (h1 : M / 2 ≤ n) (h2 : n + M / 2 < s * M) :
    blockSortKeys M hB (-((M / 2 : ℕ) : ℤ)) (T2 M s f hB) (n : ℤ) =
      ((bs M (Bph M s f 3) (n + M / 2) : ℕ) : WithTop ℕ) := by
  set H := M / 2 with hH
  set b := (n + H) / M with hbdef
  have hb1 : 1 ≤ b := by
    rw [hbdef, Nat.le_div_iff_mul_le hB]; omega
  have hbM : b * M ≤ n + H := Nat.div_mul_le_self _ _
  have hbs : b < s := by
    rw [hbdef, Nat.div_lt_iff_lt_mul hB]; omega
  have hbs' : b * M + M ≤ s * M := by
    have := Nat.mul_le_mul_right M hbs; rw [Nat.succ_mul] at this; exact this
  have hMb : M ≤ b * M := by have := Nat.mul_le_mul_right M hb1; rwa [one_mul] at this
  unfold blockSortKeys
  have hfun : (fun j : Fin M => T2 M s f hB (blockOrigin M (-((H : ℕ) : ℤ)) (n : ℤ) + ((j : ℕ) : ℤ))) =
      fun j : Fin M => (((fun x => Bph M s f 3 (b * M + x)) j : ℕ) : WithTop ℕ) := by
    funext j
    have hj := j.isLt
    rw [bo_neg, ← hbdef, show ((b * M : ℕ) : ℤ) - (H : ℤ) + ((j : ℕ) : ℤ) =
        ((b * M - H + j : ℕ) : ℤ) by rw [Nat.cast_add, Nat.cast_sub (by omega)]]
    rw [T2, S4mid f hq hB _ (by omega)]
    simp only [Bph, phaseMap, if_neg (show (3 : ℕ) ≠ 0 by decide),
      if_neg (show (3 : ℕ) ≠ 1 by decide), if_neg (show (3 : ℕ) ≠ 2 by decide),
      if_neg (show ¬ (b * M + (j : ℕ) < M / 2) by omega), if_neg (show ¬ (b * M + (j : ℕ) < M) by omega)]
    congr 3; omega
  rw [hfun]
  refine (sortColumn_coe _ (fun x => Bph M s f 3 (b * M + x)) _).trans ?_
  rw [bslot_neg]
  rfl
theorem Olo (hq : M / s * s = M) (hM2 : 2 * (M / 2) = M) (hB : 0 < M) (n : ℕ) (h1 : n < M / 2)
    (hs : 0 < s) :
    blockSortKeys M hB (-((M / 2 : ℕ) : ℤ)) (T2 M s f hB) (n : ℤ) =
      ((((List.ofFn (fun j : Fin (M / 2) => bs M (Bph M s f 2) j)).insertionSort (· ≤ ·)).getD n 0 : ℕ)
        : WithTop ℕ) := by
  set H := M / 2 with hH
  have hsM : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  have hb0 : (n + H) / M = 0 := Nat.div_eq_of_lt (by omega)
  unfold blockSortKeys
  set g : ℕ → WithTop ℕ := fun x => if x < H then ⊥ else ((bs M (Bph M s f 2) (x - H) : ℕ) : WithTop ℕ)
    with hg
  have hfun : (fun j : Fin M => T2 M s f hB (blockOrigin M (-((H : ℕ) : ℤ)) (n : ℤ) + ((j : ℕ) : ℤ))) =
      fun j : Fin M => g j := by
    funext j
    have hj := j.isLt
    rw [bo_neg, hb0]
    simp only [hg, Nat.zero_mul, Nat.cast_zero, zero_sub]
    by_cases hjH : (j : ℕ) < H
    · rw [if_pos hjH, T2, S4lo f hB]; omega
    · rw [if_neg hjH, show -(H : ℤ) + ((j : ℕ) : ℤ) = (((j : ℕ) - H : ℕ) : ℤ) by
        rw [Nat.cast_sub (by omega)]; ring]
      rw [T2, S4mid f hq hB _ (by omega)]
  rw [hfun, sortColumn_getD _ _ ⊥, bslot_neg, Nat.mod_eq_of_lt (by omega),
    ofFn_len M (H + H) (by omega) g, ofFn_split H g]
  have e1 : List.ofFn (fun t : Fin H => g t) = List.replicate H ⊥ := by
    rw [← List.ofFn_const]; congr 1; funext t; simp [hg, t.isLt]
  have e2 : List.ofFn (fun t : Fin H => g (H + t)) =
      (List.ofFn (fun j : Fin H => bs M (Bph M s f 2) j)).map (fun x : ℕ => (x : WithTop ℕ)) := by
    rw [List.map_ofFn]; congr 1; funext t; simp [hg]
  rw [e1, e2, ins_bot, insertionSort_map_coe, getD_rep_bot]
  simp; omega
theorem Ohi (hq : M / s * s = M) (hM2 : 2 * (M / 2) = M) (hB : 0 < M) (n : ℕ)
    (h1 : s * M - M / 2 ≤ n) (h2 : n < s * M) (hs : 0 < s) :
    blockSortKeys M hB (-((M / 2 : ℕ) : ℤ)) (T2 M s f hB) (n : ℤ) =
      ((((List.ofFn (fun j : Fin (M / 2) => bs M (Bph M s f 2) (s * M - M / 2 + j))).insertionSort
        (· ≤ ·)).getD (n + M / 2 - s * M) 0 : ℕ) : WithTop ℕ) := by
  set H := M / 2 with hH
  have hsM : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  obtain ⟨N, hN⟩ : ∃ N, s * M = N := ⟨_, rfl⟩
  rw [hN] at h1 h2 hsM
  have hbs : (n + H) / M = s :=
    Nat.div_eq_of_lt_le (by rw [hN]; omega) (by rw [Nat.succ_mul, hN]; omega)
  have hslot : (n + H) % M = n + H - N := by
    have := Nat.mod_add_div (n + H) M
    rw [hbs, mul_comm, hN] at this; omega
  unfold blockSortKeys
  set g : ℕ → WithTop ℕ := fun x => if x < H then ((bs M (Bph M s f 2) (s * M - H + x) : ℕ) : WithTop ℕ)
    else ⊤ with hg
  have hfun : (fun j : Fin M => T2 M s f hB (blockOrigin M (-((H : ℕ) : ℤ)) (n : ℤ) + ((j : ℕ) : ℤ))) =
      fun j : Fin M => g j := by
    funext j
    have hj := j.isLt
    rw [bo_neg, hbs]
    simp only [hg]
    by_cases hjH : (j : ℕ) < H
    · rw [if_pos hjH, show ((s * M : ℕ) : ℤ) - (H : ℤ) + ((j : ℕ) : ℤ) = ((s * M - H + j : ℕ) : ℤ) by
        rw [Nat.cast_add, Nat.cast_sub (by omega)]]
      rw [T2, S4mid f hq hB _ (by omega)]
    · rw [if_neg hjH, T2, S4hi f hq hB]
      push_cast; omega
  rw [hfun, sortColumn_getD _ _ ⊤, bslot_neg, hslot,
    ofFn_len M (H + H) (by omega) g, ofFn_split H g]
  have e1 : List.ofFn (fun t : Fin H => g t) =
      (List.ofFn (fun j : Fin H => bs M (Bph M s f 2) (s * M - H + j))).map
        (fun x : ℕ => (x : WithTop ℕ)) := by
    rw [List.map_ofFn]; congr 1; funext t; simp [hg, t.isLt]
  have e2 : List.ofFn (fun t : Fin H => g (H + t)) = List.replicate H ⊤ := by
    rw [← List.ofFn_const]; congr 1; funext t; simp [hg]
  rw [e1, e2, ins_top, insertionSort_map_coe, getD_rep_top _ _ _ (by simp; omega), hN]
end pipe3
end CS494S.Net
end

section
set_option autoImplicit false
namespace CS494S.Net
open CSL.Columnsort
theorem Zmono (l : List ℕ) (hl : l.Pairwise (· ≤ ·)) (a b : ℕ) (hab : a ≤ b) (hb : b < l.length) :
    l.getD a 0 ≤ l.getD b 0 := by
  rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ hb]
  rcases eq_or_lt_of_le hab with h | h
  · subst h; rfl
  · exact List.pairwise_iff_getElem.1 hl a b (by omega) hb h
theorem list_eq_ofFn (l : List ℕ) (n : ℕ) (hl : l.length = n) :
    l = List.ofFn (fun i : Fin n => l.getD i 0) := by
  apply List.ext_getElem (by simp [hl])
  intro i h1 h2
  simp [List.getElem?_eq_getElem h1]
theorem colsort (M s : ℕ) (hs : 0 < s) (hq : M / s * s = M) (hM2 : 2 * (M / 2) = M)
    (hr : 2 * s * (s + 1) ≤ M) (f : ℕ → ℕ) (p : ℕ) (hp : p < s * M) :
    bs M (Bph M s f 3) (finalMap M s p) =
      ((List.ofFn (fun i : Fin (s * M) => f i)).insertionSort (· ≤ ·)).getD p 0 := by
  set H := M / 2 with hH
  have hB : 0 < M := by nlinarith
  have hH0 : 0 < H := by omega
  have hsM : M ≤ s * M := Nat.le_mul_of_pos_left M hs
  set Z : ℕ → ℕ := fun n => ((List.ofFn (fun i : Fin (s * M) => f i)).insertionSort (· ≤ ·)).getD n 0
    with hZ
  show bs M (Bph M s f 3) (finalMap M s p) = Z p
  have key := groupedColumnsort_eq_sortColumn (α := WithTop ℕ) (M / s) s 1 H hs one_pos hH0
    (by rw [mul_one, hq]; omega) (by rw [hq]; exact hr) (Fin_in M s f)
  have hN : s * (M / s) * (s * 1) = s * M := by rw [mul_one, mul_assoc, hq]
  have hO : ∀ n, n < s * M → blockSortKeys M hB (-((H : ℕ) : ℤ)) (T2 M s f hB) (n : ℤ) =
      ((Z n : ℕ) : WithTop ℕ) := by
    intro n hn
    have h1 := congrFun key ⟨n, by rw [hN]; exact hn⟩
    have hl : groupedColumnsort (M / s) s 1 H one_pos hH0 (Fin_in M s f) ⟨n, by rw [hN]; exact hn⟩ =
        blockSortKeys M hB (-((H : ℕ) : ℤ)) (T2 M s f hB) (n : ℤ) := by
      unfold groupedColumnsort T2
      rw [bsk_cast (2 * H) M hM2 _ hB, bsk_cast (2 * H) M hM2 _ hB]
    have hflat : flattenKeys (M / s) s 1 (Fin_in M s f) =
        fun i : Fin (s * (M / s) * (s * 1)) => (((fun x => f x) i : ℕ) : WithTop ℕ) := by
      funext i
      have e : M / s * s * 1 = M := by rw [mul_one, hq]
      simp only [flattenKeys, inputEquiv, Fin_in, Equiv.trans_apply, finProdFinEquiv_symm_apply,
        Fin.coe_divNat, Fin.coe_modNat, finCongr_apply, Fin.val_cast]
      rw [e, Nat.div_add_mod']
    rw [← hl, h1, hflat]
    refine (sortColumn_coe _ (fun x => f x) _).trans ?_
    rw [ofFn_len _ (s * M) hN (fun x => f x)]
  have hZlen : ((List.ofFn (fun i : Fin (s * M) => f i)).insertionSort (· ≤ ·)).length = s * M := by
    simp
  have hZm : ∀ a b, a ≤ b → b < s * M → Z a ≤ Z b := fun a b hab hb =>
    Zmono _ (List.sorted_insertionSort _ _) a b hab (by rw [hZlen]; exact hb)
  set L0 := List.ofFn (fun j : Fin H => bs M (Bph M s f 2) j) with hL0
  set L1 := List.ofFn (fun j : Fin H => bs M (Bph M s f 2) (s * M - H + j)) with hL1
  have hZL : ∀ n, n < H → Z n = (L0.insertionSort (· ≤ ·)).getD n 0 := by
    intro n hn
    have a := hO n (by omega)
    rw [Olo f hq hM2 hB n hn hs] at a
    exact (WithTop.coe_inj.1 a).symm
  have hZR : ∀ n, n < H → Z (s * M - H + n) = (L1.insertionSort (· ≤ ·)).getD n 0 := by
    intro n hn
    have a := hO (s * M - H + n) (by omega)
    rw [Ohi f hq hM2 hB _ (by omega) (by omega) hs] at a
    rw [show s * M - M / 2 + n + M / 2 - s * M = n by omega] at a
    exact (WithTop.coe_inj.1 a).symm
  have hI0 : L0.insertionSort (· ≤ ·) = List.ofFn (fun i : Fin H => Z i) := by
    rw [list_eq_ofFn (L0.insertionSort (· ≤ ·)) H (by simp [hL0])]
    congr 1; funext i; rw [hZL i i.isLt]
  have hI1 : L1.insertionSort (· ≤ ·) = List.ofFn (fun i : Fin H => Z (s * M - H + i)) := by
    rw [list_eq_ofFn (L1.insertionSort (· ≤ ·)) H (by simp [hL1])]
    congr 1; funext i; rw [hZR i i.isLt]
  set R : ℕ → ℕ := fun i => if i < H then Z i else Z (s * M - H + (i - H)) with hRdef
  have hblock : ∀ x, x < M → bs M (Bph M s f 3) x = R x := by
    intro x hx
    have hb := bs_block M (Bph M s f 3) 0 x hx
    simp only [zero_mul, zero_add] at hb
    rw [hb, ofFn_len M (H + H) (by omega) (fun i => Bph M s f 3 i), ofFn_split H]
    have eA : List.ofFn (fun t : Fin H => Bph M s f 3 t) = L0 := by
      rw [hL0]; congr 1; funext t
      have := t.isLt
      simp only [Bph, phaseMap, if_neg (show (3 : ℕ) ≠ 0 by decide),
        if_neg (show (3 : ℕ) ≠ 1 by decide), if_neg (show (3 : ℕ) ≠ 2 by decide), ← hH,
        if_pos this]
    have eB : List.ofFn (fun t : Fin H => Bph M s f 3 (H + t)) = L1 := by
      rw [hL1]; congr 1; funext t
      have := t.isLt
      simp only [Bph, phaseMap, if_neg (show (3 : ℕ) ≠ 0 by decide),
        if_neg (show (3 : ℕ) ≠ 1 by decide), if_neg (show (3 : ℕ) ≠ 2 by decide), ← hH,
        if_neg (show ¬ (H + (t : ℕ) < H) by omega), if_pos (show H + (t : ℕ) < M by omega)]
      congr 1
      generalize s * M = N at hsM ⊢; omega
    have hsort : (L0 ++ L1).insertionSort (· ≤ ·) = List.ofFn (fun i : Fin (H + H) => R i) := by
      have hRs : List.ofFn (fun i : Fin (H + H) => R i) =
          L0.insertionSort (· ≤ ·) ++ L1.insertionSort (· ≤ ·) := by
        rw [ofFn_split H R, hI0, hI1]
        congr 1
        · congr 1; funext i; simp [hRdef, i.isLt]
        · congr 1; funext i; simp [hRdef]
      apply List.eq_of_perm_of_sorted (r := (· ≤ ·))
      · rw [hRs]
        exact (List.perm_insertionSort _ _).trans
          ((List.perm_insertionSort _ L0).symm.append (List.perm_insertionSort _ L1).symm)
      · exact List.sorted_insertionSort _ _
      · apply Monotone.ofFn_sorted
        intro i j hij
        have hij' : (i : ℕ) ≤ j := hij
        have hj := j.isLt
        simp only [hRdef]
        split_ifs with h1 h2 h2
        · exact hZm _ _ hij' (by omega)
        · exact hZm _ _ (by omega) (by omega)
        · omega
        · exact hZm _ _ (by omega) (by omega)
    rw [eA, eB, hsort, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_ofFn]
  unfold finalMap
  by_cases h1 : p < H
  · rw [if_pos h1, hblock p (by omega)]
    simp [hRdef, h1]
  · rw [if_neg h1]
    by_cases h2 : s * M - H ≤ p
    · rw [if_pos h2, hblock _ (by omega)]
      simp only [hRdef, if_neg (show ¬ (p + M - s * M < H) by omega)]
      congr 1; omega
    · rw [if_neg h2]
      have a := hO p hp
      rw [Omid f hq hM2 hB p (by omega) (by omega)] at a
      exact WithTop.coe_inj.1 a
end CS494S.Net
end

section
set_option autoImplicit false
namespace CS494S.Net
theorem wire_lt (c0 K j r : ℕ) (hc0 : 4 ≤ c0) (hj : j < 4 ^ K) (hr : r < 2 ^ cs c0 K) :
    wire c0 K j r < 2 ^ cs c0 K :=
  wire_lt' c0 K j r hc0 hj hr
theorem fout_lt (c0 K p : ℕ) (hc0 : 4 ≤ c0) (hp : p < 2 ^ cs c0 K) : fout c0 K p < 2 ^ cs c0 K :=
  fout_lt' c0 K p hc0 hp
theorem Aph_eq (c0 k : ℕ) (f : ℕ → ℕ)
    (ih : ∀ (F : ℕ → ℕ) (p : ℕ), p < 2 ^ cs c0 k → netOut c0 k F p =
      ((List.ofFn (fun i : Fin (2 ^ cs c0 k) => F i)).insertionSort (· ≤ ·)).getD p 0)
    (φ : ℕ) : Aph c0 k f φ = Bph (2 ^ cs c0 k) (2 ^ as c0 k) f φ := by
  induction φ with
  | zero => rfl
  | succ φ ihφ =>
    funext x
    simp only [Aph, Bph]
    rw [ih _ _ (Nat.mod_lt _ (by positivity)), ihφ]
    rfl
theorem netOut_eq (c0 K : ℕ) (hc0 : 4 ≤ c0) (f : ℕ → ℕ) (p : ℕ) (hp : p < 2 ^ cs c0 K) :
    netOut c0 K f p =
      ((List.ofFn (fun i : Fin (2 ^ cs c0 K) => f i)).insertionSort (· ≤ ·)).getD p 0 := by
  induction K generalizing f p with
  | zero =>
    simp only [cs] at hp ⊢
    simp [netOut, runNet, wire, fout, gsort, Nat.div_eq_of_lt hp, Nat.mod_eq_of_lt hp]
  | succ k ih =>
    have hM : 0 < 2 ^ cs c0 k := by positivity
    rw [netOut_succ c0 k hc0 f p hp, ih _ _ (Nat.mod_lt _ hM), Aph_eq c0 k f ih 3]
    have hp' : p < 2 ^ as c0 k * 2 ^ cs c0 k := by rw [← pow_cs_succ]; exact hp
    have h := colsort (2 ^ cs c0 k) (2 ^ as c0 k) (by positivity) (q_mul_s c0 k) (M_half c0 k hc0)
      (colsort_cond c0 k hc0) f p hp'
    unfold bs at h
    rw [h, ofFn_len _ _ (pow_cs_succ c0 k).symm (fun i => f i)]
end CS494S.Net
end


