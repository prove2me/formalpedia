-- Prove2me | solution 1 for PerishableInventory.reverse_charge_bound
-- status  : ACCEPTED   (prove)
-- author  : @Ming Hu
-- created : 2026-12-14T04:07:51.999594+00:00
-- url     : https://prove2.me/submissions/8b8fe10e-8101-44e6-99d0-299cf1783b9c

import Mathlib
import Definitions.hex_66.hex_49.Def_perishable_inventory_onhand
import Definitions.hex_52.hex_87.Def_perishable_inventory_stationary
import Definitions.hex_52.hex_03.Def_perishable_inventory_marks
import Theorems.hex_eb.hex_25.Thm_PerishableInventory_packing_recursion
import Theorems.hex_97.hex_3d.Thm_PerishableInventory_stationary_window_expiry
import Theorems.hex_44.hex_c6.Thm_PerishableInventory_fifo_expiry_eq_packing

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
open PerishableInventory

/-! Inequality (6) of "A 1.543 Guarantee for Base-Stock Policies in Perishable Inventory
Systems": `E[(R(s) - (s - Y_0)⁺)⁺] ≤ V`.
Step 1. On a block of `L` dates the reversed store's expiries `R_t` satisfy the pathwise bound
`∑ (R_t - (s - Y_t)⁺)⁺ ≤ ∑ E_t` (the middle sum of (B.2) with `r = s`).
Step 2. The cycle-based expiry from date `t` equals the block `R_t` when a clearing demand occurs
in the block at or after `t`; otherwise both lie in `[0, s]`.
Step 3. No clearing demand in the `L - t` dates from `t` has probability `q^(L - t)` with
`q = P(D < z*) < 1`, and stationarity gives every date's cycle term the mean of date `0`, so
`L · LHS ≤ L V + s / (1 - q)` for every `L`.
Independence. `R(s)` is a measurable function of the demands from date `0` on, whose σ-algebra
is independent of `𝓕 0`, and `Y_0` is `𝓕 0`-measurable.
Stationary law. On any demand environment, the expiry on date `t` is `P_{t+1}(s) - P_t(s)`,
which by packing reversal is the first-date reversed expiry on `d_t, ..., d_0`; this reversed
block has the law of `d_0, ..., d_t`. Once a clearing demand occurs among the first `t + 1`
demands, the block value equals the cycle value `R(s)`, and no clearing demand there has
probability `q^(t+1) → 0`. The demand sequences of the environment and of the stationary
policy both have law `μ^ℕ`. -/

/-! ## Packing recursion (copied from the verified `marks_procedure_excess` proof) -/

/-- Packing over the periods `a, ..., a + n - 1` at the constant target `σ`. -/
noncomputable def e6_Q (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) : ℝ :=
  packing m n (fun i => d (a + i)) (fun _ => σ)

/-- Surplus of the window that starts at `a`. -/
noncomputable def e6_W (m : ℕ) (d : ℕ → ℝ) (σ : ℝ) (a : ℕ) : ℝ :=
  σ - ∑ j ∈ Finset.range m, d (a + j)

theorem e6_Q_zero (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : n < m) :
    e6_Q m d σ a n = 0 :=
  (packing_recursion m hm _).1 _ n hn

theorem e6_Q_last (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (a n : ℕ) (hn : m ≤ n) :
    e6_Q m d σ a n =
      max (e6_Q m d σ a (n - 1)) (e6_Q m d σ a (n - m) + e6_W m d σ (a + (n - m))) := by
  unfold e6_Q
  rw [(packing_recursion m hm _).2.1 _ n hn]
  congr 2
  unfold windowSurplus e6_W
  congr 1
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [add_assoc]

theorem e6_max_id (A B C D x y : ℝ) :
    max (max A (B + x)) (max C (D + x) + y) = max (max A (C + y)) (max B (D + y) + x) := by
  have h1 : max C (D + x) + y = max (C + y) (D + y + x) := by
    rw [← max_add_add_right, add_right_comm]
  have h2 : max B (D + y) + x = max (B + x) (D + y + x) := by
    rw [← max_add_add_right]
  rw [h1, h2, max_max_max_comm]

/-- First-window recursion: either the first window is skipped or it is taken. -/
theorem e6_Q_first (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) :
    ∀ n a, m ≤ n → e6_Q m d σ a n =
      max (e6_Q m d σ (a + 1) (n - 1)) (e6_Q m d σ (a + m) (n - m) + e6_W m d σ a) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a hn
  have hz := e6_Q_zero m hm d σ
  have hl := e6_Q_last m hm d σ
  rw [hl a n hn]
  rcases Nat.lt_or_ge (n - 1) m with h1 | h1
  · have e : n - m = 0 := by omega
    rw [e, hz a (n - 1) h1, hz a 0 (by omega), hz (a + 1) (n - 1) h1, hz (a + m) 0 (by omega),
      add_zero]
  · rcases Nat.lt_or_ge (n - m) m with h2 | h2
    · rw [ih (n - 1) (by omega) a h1, hz a (n - m) h2, hz (a + m) (n - m) h2,
        hz (a + m) (n - 1 - m) (by omega), hl (a + 1) (n - 1) h1,
        hz (a + 1) (n - 1 - m) (by omega)]
      have e : a + 1 + (n - 1 - m) = a + (n - m) := by omega
      rw [e]
      simp only [zero_add]
      rw [max_right_comm]
    · rw [ih (n - 1) (by omega) a h1, ih (n - m) (by omega) a h2, hl (a + 1) (n - 1) h1,
        hl (a + m) (n - m) h2]
      have e1 : n - 1 - m = n - m - 1 := by omega
      have e2 : a + 1 + (n - 1 - m) = a + (n - m) := by omega
      have e3 : a + m + (n - m - m) = a + (n - m) := by omega
      rw [e2, e3, e1]
      exact e6_max_id _ _ _ _ _ _

theorem e6_telescope (f : ℕ → ℝ) (a k : ℕ) :
    ∑ j ∈ Finset.Ico a (a + k), (f j - f (j + 1)) = f a - f (a + k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← add_assoc, Finset.sum_Ico_succ_top (by omega), ih]
    ring

/-- `R_t(σ) = P_t(σ) - P_{t+1}(σ)` with `P_t` the packing over the periods `t, ..., L - 1`. -/
noncomputable def e6_R (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) : ℝ :=
  e6_Q m d σ t (L - t) - e6_Q m d σ (t + 1) (L - (t + 1))

theorem e6_R_out (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : L < t + m) (σ : ℝ) :
    e6_R m L d t σ = 0 := by
  unfold e6_R
  rw [e6_Q_zero m hm d σ t (L - t) (by omega), e6_Q_zero m hm d σ (t + 1) _ (by omega),
    sub_zero]

theorem e6_R_in (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (ht : t + m ≤ L) (σ : ℝ) :
    e6_R m L d t σ = max 0 (σ - ∑ j ∈ Finset.range m, d (t + j) -
      ∑ j ∈ Finset.Ico (t + 1) (t + m), e6_R m L d j σ) := by
  have hT := e6_telescope (fun j => e6_Q m d σ j (L - j)) (t + 1) (m - 1)
  have e1 : t + 1 + (m - 1) = t + m := by omega
  rw [e1] at hT
  unfold e6_R
  rw [hT, e6_Q_first m hm d σ (L - t) t (by omega)]
  have e2 : L - t - 1 = L - (t + 1) := by omega
  have e3 : L - t - m = L - (t + m) := by omega
  rw [e2, e3, ← max_sub_sub_right, sub_self]
  unfold e6_W
  congr 1
  ring

theorem e6_R_eq (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) = e6_R m L d t := by
  funext σ
  unfold reversedFirstExpiry e6_R e6_Q
  have e : L - t - 1 = L - (t + 1) := by omega
  have e2 : (fun i => d (t + (i + 1))) = (fun i => d (t + 1 + i)) := by
    funext i; congr 1; omega
  rw [e, e2]

theorem e6_R_eq' (m L : ℕ) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    reversedFirstExpiry m (L - t) (fun i => d (t + i)) σ = e6_R m L d t σ := by
  rw [e6_R_eq]

theorem e6_R_all_nonneg (m L : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (t : ℕ) (σ : ℝ) :
    0 ≤ e6_R m L d t σ := by
  rcases Nat.lt_or_ge L (t + m) with ht | ht
  · rw [e6_R_out m L hm d t ht σ]
  · rw [e6_R_in m L hm d t ht σ]; exact le_max_left _ _

theorem e6_R_le (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (σ : ℝ)
    (hσ : 0 ≤ σ) : reversedFirstExpiry m n d σ ≤ σ := by
  have h := e6_R_eq m n d 0
  simp only [Nat.sub_zero, zero_add] at h
  rw [show reversedFirstExpiry m n d = e6_R m n d 0 from h]
  rcases Nat.lt_or_ge n (0 + m) with ht | ht
  · rw [e6_R_out m n hm d 0 ht σ]; exact hσ
  · rw [e6_R_in m n hm d 0 ht σ]
    have h1 : 0 ≤ ∑ j ∈ Finset.range m, d (0 + j) := Finset.sum_nonneg (fun j _ => hd _)
    have h2 : 0 ≤ ∑ j ∈ Finset.Ico (0 + 1) (0 + m), e6_R m n d j σ :=
      Finset.sum_nonneg (fun j _ => e6_R_all_nonneg m n hm d j σ)
    exact max_le hσ (by linarith)

/-- Dropping leading periods lowers the packing value. -/
theorem e6_Q_start_mono (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (σ : ℝ) (b : ℕ) :
    ∀ j a, e6_Q m d σ (a + j) (b - (a + j)) ≤ e6_Q m d σ a (b - a) := by
  intro j
  induction j with
  | zero => intro a; simp
  | succ j ih =>
    intro a
    have h1 : e6_Q m d σ (a + (j + 1)) (b - (a + (j + 1))) ≤
        e6_Q m d σ (a + 1) (b - (a + 1)) := by
      have := ih (a + 1)
      rwa [show a + 1 + j = a + (j + 1) by omega] at this
    refine h1.trans ?_
    rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [e6_Q_zero m hm d σ a _ hb, e6_Q_zero m hm d σ (a + 1) _ (by omega)]
    · rw [e6_Q_first m hm d σ (b - a) a hb, show b - a - 1 = b - (a + 1) by omega]
      exact le_max_left _ _

/-- A demand `d τ ≥ σ` splits the packing value: no window with positive surplus contains `τ`. -/
theorem e6_split (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (σ : ℝ) (τ b : ℕ)
    (hτ : σ ≤ d τ) (hτb : τ < b) :
    ∀ r a, a + r = τ + 1 → e6_Q m d σ a (b - a) =
      e6_Q m d σ a (τ - a) + e6_Q m d σ (τ + 1) (b - (τ + 1)) := by
  intro r
  induction r using Nat.strong_induction_on with
  | _ r ih =>
  intro a har
  rcases Nat.eq_zero_or_pos r with hr | hr
  · have ha : a = τ + 1 := by omega
    subst ha
    rw [show τ - (τ + 1) = 0 by omega, e6_Q_zero m hm d σ _ 0 (by omega), zero_add]
  · rcases Nat.lt_or_ge (b - a) m with hb | hb
    · rw [e6_Q_zero m hm d σ a _ hb, e6_Q_zero m hm d σ a (τ - a) (by omega),
        e6_Q_zero m hm d σ (τ + 1) _ (by omega), add_zero]
    · have IH1 := ih (r - 1) (by omega) (a + 1) (by omega)
      rw [e6_Q_first m hm d σ (b - a) a hb, show b - a - 1 = b - (a + 1) by omega, IH1]
      rcases Nat.lt_or_ge τ (a + m) with ham | ham
      · have hW : e6_W m d σ a ≤ 0 := by
          unfold e6_W
          have hmem : τ - a ∈ Finset.range m := Finset.mem_range.2 (by omega)
          have h1 : d (a + (τ - a)) ≤ ∑ j ∈ Finset.range m, d (a + j) :=
            Finset.single_le_sum (fun j _ => hd (a + j)) hmem
          rw [show a + (τ - a) = τ by omega] at h1
          linarith
        have hQ : e6_Q m d σ (a + m) (b - a - m) ≤ e6_Q m d σ (τ + 1) (b - (τ + 1)) := by
          have := e6_Q_start_mono m hm d σ b (a + m - (τ + 1)) (τ + 1)
          rw [show τ + 1 + (a + m - (τ + 1)) = a + m by omega] at this
          rwa [show b - a - m = b - (a + m) by omega]
        rw [e6_Q_zero m hm d σ (a + 1) (τ - (a + 1)) (by omega),
          e6_Q_zero m hm d σ a (τ - a) (by omega)]
        simp only [zero_add]
        exact max_eq_left (by linarith)
      · have IH2 := ih (r - m) (by omega) (a + m) (by omega)
        rw [show b - a - m = b - (a + m) by omega, IH2, e6_Q_first m hm d σ (τ - a) a (by omega),
          show τ - a - 1 = τ - (a + 1) by omega, show τ - a - m = τ - (a + m) by omega,
          ← max_add_add_right]
        congr 1
        ring

/-- Below a clearing demand, the block reversed store from `t` and the cycle reversed store
from `t` have the same expiry on the first date. -/
theorem e6_cycle_R (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (σ : ℝ) (t N n : ℕ)
    (hN : 1 ≤ N) (hNn : t + N ≤ n) (hτ : σ ≤ d (t + N - 1)) :
    reversedFirstExpiry m (n - t) (fun i => d (t + i)) σ =
      reversedFirstExpiry m N (fun i => d (t + i)) σ := by
  have e1 := congrFun (e6_R_eq m n d t) σ
  have e2 := congrFun (e6_R_eq m (t + N) d t) σ
  rw [show t + N - t = N by omega] at e2
  rw [e1, e2]
  unfold e6_R
  have s1 := e6_split m hm d hd σ (t + N - 1) n hτ (by omega) (t + N - t) t (by omega)
  have s2 := e6_split m hm d hd σ (t + N - 1) n hτ (by omega) (t + N - (t + 1)) (t + 1)
    (by omega)
  have s3 := e6_split m hm d hd σ (t + N - 1) (t + N) hτ (by omega) (t + N - t) t (by omega)
  have s4 := e6_split m hm d hd σ (t + N - 1) (t + N) hτ (by omega) (t + N - (t + 1)) (t + 1)
    (by omega)
  rw [s1, s2, s3, s4]
  ring

/-! ## Clearing lengths (copied from the verified `marks_procedure_excess` proof) -/

/-- A clearing cycle has length `0` exactly when no draw from `k` on reaches `z`. -/
theorem e6_CL_eq_zero_iff (ξ : ℕ → ℝ) (z : ℝ) (k : ℕ) :
    clearingLength ξ z k = 0 ↔ ∀ i, ξ (k + i) < z := by
  unfold clearingLength
  rw [Nat.sInf_eq_zero]
  constructor
  · rintro (h | h)
    · exact absurd h.1 (by norm_num)
    · intro i
      by_contra hc
      have hmem : i + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} :=
        ⟨by omega, by rw [show k + (i + 1) - 1 = k + i by omega]; exact not_lt.1 hc⟩
      rw [h] at hmem
      exact hmem
  · intro h
    right
    ext N
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and, not_le]
    intro hN
    have := h (N - 1)
    rwa [show k + (N - 1) = k + N - 1 by omega] at this

/-- A clearing cycle has length `M + 1` exactly when draw `k + M` is the first one from `k` on
that reaches `z`. -/
theorem e6_CL_eq_succ_iff (ξ : ℕ → ℝ) (z : ℝ) (k M : ℕ) :
    clearingLength ξ z k = M + 1 ↔ z ≤ ξ (k + M) ∧ ∀ i < M, ξ (k + i) < z := by
  unfold clearingLength
  constructor
  · intro h
    have hne : {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)}.Nonempty := by
      by_contra hne
      rw [Set.not_nonempty_iff_eq_empty] at hne
      rw [hne, Nat.sInf_empty] at h
      omega
    have hmem := Nat.sInf_mem hne
    rw [h] at hmem
    refine ⟨by simpa using hmem.2, fun i hi => ?_⟩
    have hnot : i + 1 ∉ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} :=
      Nat.notMem_of_lt_sInf (by omega)
    by_contra hc
    exact hnot ⟨by omega, by rw [show k + (i + 1) - 1 = k + i by omega]; exact not_lt.1 hc⟩
  · rintro ⟨h1, h2⟩
    have hmem : M + 1 ∈ {N : ℕ | 1 ≤ N ∧ z ≤ ξ (k + N - 1)} := ⟨by omega, by simpa using h1⟩
    apply le_antisymm (Nat.sInf_le hmem)
    apply le_csInf ⟨_, hmem⟩
    intro N hN
    by_contra hc
    have hN1 : 1 ≤ N := hN.1
    have h3 := hN.2
    rw [show k + N - 1 = k + (N - 1) by omega] at h3
    have := h2 (N - 1) (by omega)
    linarith

/-! ## Step 1: the pathwise bound for `r = s` -/

/-- The deduction scheme of (B.2) with `r = s`: `∑ (R_t - (s - Y_t)⁺)⁺ ≤ ∑ E_t` from date `i`
on. A positive term at `i` selects the window `i, ..., i + m - 1`, whose reversed expiries sum
to `s - Z_i`; then the window's terms total at most `Y_i - Z_i`. -/
theorem e6_select_sum (m L : ℕ) (hm : 1 ≤ m) (R Y E Z : ℕ → ℝ) (s : ℝ)
    (hE : ∀ t, 0 ≤ E t) (hR : ∀ t, 0 ≤ R t)
    (hout : ∀ t, L < t + m → R t = 0)
    (hid : ∀ t, t + m ≤ L → 0 < R t → ∑ j ∈ Finset.Ico t (t + m), R j = s - Z t)
    (hwin : ∀ i, i + m ≤ L → Y i - Z i ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∀ n i, L - i = n → ∑ t ∈ Finset.Ico i L, max 0 (R t - max 0 (s - Y t))
      ≤ ∑ t ∈ Finset.Ico i L, E t := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro i hi
  rcases Nat.lt_or_ge i L with hiL | hiL
  · have ha : ∀ t, max 0 (R t - max 0 (s - Y t)) ≤ R t := by
      intro t
      exact max_le (hR t) (by linarith [le_max_left 0 (s - Y t)])
    by_cases hpos : 0 < max 0 (R i - max 0 (s - Y i))
    · have hpos' : 0 < R i - max 0 (s - Y i) := by
        by_contra hc
        push Not at hc
        rw [max_eq_left hc] at hpos
        exact lt_irrefl 0 hpos
      have hRi : 0 < R i := by linarith [le_max_left 0 (s - Y i)]
      have hiw : i + m ≤ L := by
        by_contra hc
        push Not at hc
        rw [hout i hc] at hRi
        exact lt_irrefl 0 hRi
      have hwin_a : ∑ t ∈ Finset.Ico i (i + m), max 0 (R t - max 0 (s - Y t))
          ≤ ∑ t ∈ Finset.Ico i (i + m), E t := by
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega), max_eq_right hpos'.le]
        have h1 : ∑ t ∈ Finset.Ico (i + 1) (i + m), max 0 (R t - max 0 (s - Y t))
            ≤ ∑ t ∈ Finset.Ico (i + 1) (i + m), R t :=
          Finset.sum_le_sum (fun t _ => ha t)
        have h2 := hid i hiw hRi
        rw [Finset.sum_eq_sum_Ico_succ_bot (by omega)] at h2
        have h3 := hwin i hiw
        have h4 := le_max_right 0 (s - Y i)
        linarith
      have hrest := ih (L - (i + m)) (by omega) (i + m) rfl
      rw [← Finset.sum_Ico_consecutive _ (Nat.le_add_right i m) hiw,
        ← Finset.sum_Ico_consecutive E (Nat.le_add_right i m) hiw]
      exact add_le_add hwin_a hrest
    · push Not at hpos
      have hrest := ih (L - (i + 1)) (by omega) (i + 1) rfl
      rw [Finset.sum_eq_sum_Ico_succ_bot hiL, Finset.sum_eq_sum_Ico_succ_bot hiL]
      exact add_le_add (hpos.trans (hE i)) hrest
  · rw [Finset.Ico_eq_empty_of_le hiL, Finset.sum_empty, Finset.sum_empty]

/-- Pathwise bound (middle sum of (B.2), `r = s`) for the block reversed store. -/
theorem e6_path_sum (m L : ℕ) (hm : 1 ≤ m) (d Y E : ℕ → ℝ) (s : ℝ) (hE : ∀ t, 0 ≤ E t)
    (hwin : ∀ i, i + m ≤ L →
      Y i - ∑ j ∈ Finset.range m, d (i + j) ≤ ∑ j ∈ Finset.Ico i (i + m), E j) :
    ∑ t ∈ Finset.range L,
        max 0 (reversedFirstExpiry m (L - t) (fun i => d (t + i)) s - max 0 (s - Y t))
      ≤ ∑ t ∈ Finset.range L, E t := by
  have hid : ∀ t, t + m ≤ L → 0 < e6_R m L d t s →
      ∑ j ∈ Finset.Ico t (t + m), e6_R m L d j s = s - ∑ j ∈ Finset.range m, d (t + j) := by
    intro t ht hpos
    have hR := e6_R_in m L hm d t ht s
    have hg : 0 ≤ s - ∑ j ∈ Finset.range m, d (t + j) -
        ∑ j ∈ Finset.Ico (t + 1) (t + m), e6_R m L d j s := by
      by_contra hc
      push Not at hc
      rw [hR, max_eq_left hc.le] at hpos
      exact lt_irrefl 0 hpos
    rw [max_eq_right hg] at hR
    rw [Finset.sum_eq_sum_Ico_succ_bot (by omega : t < t + m), hR]
    ring
  have h := e6_select_sum m L hm (fun t => e6_R m L d t s) Y E
    (fun t => ∑ j ∈ Finset.range m, d (t + j)) s hE
    (fun t => e6_R_all_nonneg m L hm d t s) (fun t ht => e6_R_out m L hm d t ht s) hid hwin
    (L - 0) 0 rfl
  rw [← Finset.range_eq_Ico] at h
  refine le_trans (le_of_eq (Finset.sum_congr rfl (fun t _ => ?_))) h
  rw [e6_R_eq']

/-! ## Step 2: block versus cycle -/

/-- With a clearing demand at date `t + i` inside the block, the cycle-based expiry from `t`
equals the block expiry. -/
theorem e6_cycle_eq (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z s : ℝ)
    (hsz : s ≤ z) (t L i : ℕ) (hi : i < L - t) (hzi : z ≤ d (t + i)) :
    reversedFirstExpiry m (clearingLength (fun i => d (t + i)) z 0) (fun i => d (t + i)) s =
      reversedFirstExpiry m (L - t) (fun i => d (t + i)) s := by
  have hN0 : clearingLength (fun i => d (t + i)) z 0 ≠ 0 := by
    intro h0
    have := (e6_CL_eq_zero_iff (fun i => d (t + i)) z 0).1 h0 i
    simp only [zero_add] at this
    linarith
  obtain ⟨M, hM⟩ : ∃ M, clearingLength (fun i => d (t + i)) z 0 = M + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_ne_zero hN0).symm⟩
  have hMc := (e6_CL_eq_succ_iff (fun i => d (t + i)) z 0 M).1 hM
  simp only [zero_add] at hMc
  have hMi : M ≤ i := by
    by_contra hc
    push Not at hc
    have := hMc.2 i hc
    linarith
  rw [hM]
  refine (e6_cycle_R m hm d hd s t (M + 1) L (by omega) (by omega) ?_).symm
  rw [show t + (M + 1) - 1 = t + M by omega]
  linarith [hMc.1]

/-- Comparison of the cycle term and the block term at one date: the cycle term is at most the
block term plus `c`, where `c ≥ s` whenever no clearing demand occurs in the block from `t`. -/
theorem e6_term (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ i, 0 ≤ d i) (z s Y c : ℝ)
    (hs : 0 ≤ s) (hsz : s ≤ z) (t L : ℕ)
    (hc : (∀ i < L - t, d (t + i) < z) → s ≤ c) (hc0 : 0 ≤ c) :
    max 0 (reversedFirstExpiry m (clearingLength (fun i => d (t + i)) z 0) (fun i => d (t + i)) s
        - max 0 (s - Y)) ≤
      max 0 (reversedFirstExpiry m (L - t) (fun i => d (t + i)) s - max 0 (s - Y)) + c := by
  by_cases hB : ∀ i < L - t, d (t + i) < z
  · have hR := e6_R_le m hm (clearingLength (fun i => d (t + i)) z 0) (fun i => d (t + i))
      (fun i => hd _) s hs
    have h1 : max 0 (reversedFirstExpiry m (clearingLength (fun i => d (t + i)) z 0)
        (fun i => d (t + i)) s - max 0 (s - Y)) ≤ s :=
      max_le hs (by linarith [le_max_left 0 (s - Y)])
    linarith [hc hB,
      le_max_left 0 (reversedFirstExpiry m (L - t) (fun i => d (t + i)) s - max 0 (s - Y))]
  · push Not at hB
    obtain ⟨i, hi, hzi⟩ := hB
    rw [e6_cycle_eq m hm d hd z s hsz t L i hi hzi]
    linarith [hc0]

/-! ## Facts about stationary policies (copied from the verified Lemma 2 proof) -/

/-- Every bucket of the pre-order stock of a stationary policy is nonnegative. -/
lemma e6_x_nonneg_aux {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    ∀ n k : ℕ, m ≤ k + 1 + n → ∀ t ω, 0 ≤ π.x t ω k := by
  intro n
  induction n with
  | zero =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    rw [if_neg (by omega)]
  | succ n ih =>
    intro k hk t ω
    have hd := π.dyn (t - 1) ω
    rw [sub_add_cancel] at hd
    rw [hd]
    simp only [ageStock]
    split_ifs with hk1
    · unfold leftover
      refine le_min ?_ (le_max_left _ _)
      unfold postOrder
      split_ifs
      · exact add_nonneg (ih (k + 1) (by omega) _ _) (le_max_left _ _)
      · exact ih (k + 1) (by omega) _ _
    · exact le_rfl

lemma e6_postOrder_nonneg {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ)
    (ω : π.Ω) (k : ℕ) : 0 ≤ postOrder m (π.x t ω) (π.y t ω) k := by
  have hx : ∀ j, 0 ≤ π.x t ω j := fun j => e6_x_nonneg_aux π m j (by omega) t ω
  unfold postOrder
  split_ifs
  · exact add_nonneg (hx k) (le_max_left _ _)
  · exact hx k

/-- `0 ≤ E_t ≤ Y_t` on every path. -/
lemma e6_expiryAt_bounds {μ : Measure ℝ} {m : ℕ} (hm : 1 ≤ m) (π : StationaryPolicy μ m)
    (t : ℤ) (ω : π.Ω) : 0 ≤ π.expiryAt t ω ∧ π.expiryAt t ω ≤ π.stock t ω := by
  have hv := e6_postOrder_nonneg π t ω
  unfold StationaryPolicy.expiryAt StationaryPolicy.stock leftover
  constructor
  · exact le_min (hv 0) (le_max_left _ _)
  · refine (min_le_left _ _).trans ?_
    exact Finset.single_le_sum (f := fun j => postOrder m (π.x t ω) (π.y t ω) j)
      (fun j _ => hv j) (Finset.mem_range.2 (by omega))

lemma e6_measurable_postOrder (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => postOrder m z.1 z.2.1 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.fst.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

lemma e6_measurable_expFun (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ × ℝ => leftover (postOrder m z.1 z.2.1) z.2.2 0) := by
  unfold leftover
  exact (e6_measurable_postOrder m 0).min (measurable_const.max
    ((Finset.measurable_sum _ (fun j _ => e6_measurable_postOrder m j)).sub
      measurable_snd.snd))

lemma e6_measurable_expiryAt {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable (π.expiryAt t) := by
  have hx : Measurable (π.x t) := (π.meas_x t).mono (π.𝓕.le t) le_rfl
  have hy : Measurable (π.y t) := (π.meas_y t).mono (π.𝓕.le t) le_rfl
  have hD : Measurable (π.D t) := (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl
  exact (e6_measurable_expFun m).comp (hx.prodMk (hy.prodMk hD))

/-- Stationarity for measurable functionals of the whole process. -/
theorem e6_stat {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m)
    (Ψ : (ℤ → (ℕ → ℝ) × ℝ × ℝ) → ℝ) (hΨ : Measurable Ψ) (t : ℤ) :
    ∫ ω, Ψ (fun t' => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω)) ∂π.P =
      ∫ ω, Ψ (fun t' => (π.x t' ω, π.y t' ω, π.D t' ω)) ∂π.P := by
  have hx : ∀ s, Measurable (π.x s) := fun s => (π.meas_x s).mono (π.𝓕.le s) le_rfl
  have hy : ∀ s, Measurable (π.y s) := fun s => (π.meas_y s).mono (π.𝓕.le s) le_rfl
  have hD : ∀ s, Measurable (π.D s) := fun s => (π.meas_D s).mono (π.𝓕.le (s + 1)) le_rfl
  have hΦ : Measurable (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have hΦ0 : Measurable (fun ω (t' : ℤ) => (π.x t' ω, π.y t' ω, π.D t' ω)) :=
    measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _)))
  have h1 : ∫ ω, Ψ (fun t' => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω)) ∂π.P =
      ∫ w, Ψ w ∂(π.P.map
        (fun ω (t' : ℤ) => (π.x (t' + t) ω, π.y (t' + t) ω, π.D (t' + t) ω))) := by
    rw [integral_map hΦ.aemeasurable hΨ.aestronglyMeasurable]
  rw [h1, π.stationary t, integral_map hΦ0.aemeasurable hΨ.aestronglyMeasurable]

/-- `E E_t = V` for every period `t`. -/
lemma e6_integral_expiryAt {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    ∫ ω, π.expiryAt t ω ∂π.P = π.meanExpiry := by
  have hΨ : Measurable (fun z : ℤ → (ℕ → ℝ) × ℝ × ℝ =>
      leftover (postOrder m (z 0).1 (z 0).2.1) (z 0).2.2 0) :=
    (e6_measurable_expFun m).comp (measurable_pi_apply 0)
  have h := e6_stat π _ hΨ t
  simp only [zero_add] at h
  exact h

/-- Demands are nonnegative almost surely in every period. -/
lemma e6_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) {m : ℕ}
    (π : StationaryPolicy μ m) : ∀ᵐ ω ∂π.P, ∀ t : ℤ, 0 ≤ π.D t ω := by
  rw [ae_all_iff]
  intro t
  have hDm : Measurable (π.D t) := (π.meas_D t).mono (π.𝓕.le (t + 1)) le_rfl
  have h1 : π.P (π.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := π.P) hDm (measurableSet_Iio (a := (0 : ℝ)))
    rw [π.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ π.D t ω} = π.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-! ## Step 3: probabilities and the cycle functional -/

/-- `μ(D < z*) ≤ p / (p + h)` (copied from the verified `marks_procedure_excess` proof). -/
lemma e6_Iio_le (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (h p : ℝ) (hh : 0 < h) (hp : 0 < p) :
    (μ (Set.Iio (nvTarget μ h p))).toReal ≤ p / (p + h) := by
  have hlow : ∀ y, y < nvTarget μ h p → μ (Set.Iic y) ≤ ENNReal.ofReal (p / (p + h)) := by
    intro y hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · calc μ (Set.Iic y) ≤ μ (Set.Iio 0) := measure_mono (Set.Iic_subset_Iio.2 hy0)
        _ = 0 := hμ
        _ ≤ _ := zero_le
    · rw [← ENNReal.ofReal_toReal (measure_ne_top μ (Set.Iic y))]
      apply ENNReal.ofReal_le_ofReal
      by_contra hcon
      have hmem : y ∈ {y : ℝ | 0 ≤ y ∧ p / (p + h) ≤ (μ (Set.Iic y)).toReal} :=
        ⟨hy0, (not_le.1 hcon).le⟩
      have hzy : nvTarget μ h p ≤ y := csInf_le ⟨0, fun a ha => ha.1⟩ hmem
      linarith
  have hIio : μ (Set.Iio (nvTarget μ h p)) ≤ ENNReal.ofReal (p / (p + h)) := by
    have hpos : ∀ n : ℕ, 0 < 1 / ((n : ℝ) + 1) := fun n => by positivity
    have hU : Set.Iio (nvTarget μ h p)
        = ⋃ n : ℕ, Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1)) := by
      ext y
      simp only [Set.mem_Iio, Set.mem_iUnion, Set.mem_Iic]
      constructor
      · intro hy
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hy)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        linarith [hpos n]
    have hmono : Monotone (fun n : ℕ => Set.Iic (nvTarget μ h p - 1 / ((n : ℝ) + 1))) := by
      intro a b hab
      apply Set.Iic_subset_Iic.2
      have hab' : (a : ℝ) + 1 ≤ (b : ℝ) + 1 := by
        have : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast hab
        linarith
      have : 1 / ((b : ℝ) + 1) ≤ 1 / ((a : ℝ) + 1) :=
        one_div_le_one_div_of_le (by positivity) hab'
      linarith
    rw [hU, hmono.measure_iUnion]
    exact iSup_le fun n => hlow _ (by linarith [hpos n])
  exact ENNReal.toReal_le_of_le_ofReal (div_nonneg hp.le (by linarith)) hIio

/-- No clearing demand among the `n` dates from `t`: the event is known at `t + n` and has
probability `P(D < z)^n`. -/
theorem e6_noclear {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (z : ℝ) (t : ℕ) :
    ∀ n : ℕ, MeasurableSet[π.𝓕 ((t + n : ℕ) : ℤ)] {ω | ∀ i < n, π.D ((t + i : ℕ) : ℤ) ω < z} ∧
      π.P {ω | ∀ i < n, π.D ((t + i : ℕ) : ℤ) ω < z} = (μ (Set.Iio z)) ^ n := by
  intro n
  induction n with
  | zero =>
    have e : {ω | ∀ i < 0, π.D ((t + i : ℕ) : ℤ) ω < z} = Set.univ := by
      ext ω; simp
    rw [e]; exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have e : {ω | ∀ i < n + 1, π.D ((t + i : ℕ) : ℤ) ω < z} =
        {ω | π.D ((t + n : ℕ) : ℤ) ω < z} ∩ {ω | ∀ i < n, π.D ((t + i : ℕ) : ℤ) ω < z} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
      constructor
      · intro hω; exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_or_ge i n with hi' | hi'
        · exact h2 i hi'
        · have : i = n := by omega
          subst this; exact h1
    rw [e]
    have hDn : Measurable[π.𝓕 ((t + (n + 1) : ℕ) : ℤ)] (π.D ((t + n : ℕ) : ℤ)) :=
      (π.meas_D ((t + n : ℕ) : ℤ)).mono
        (π.𝓕.mono (show ((t + n : ℕ) : ℤ) + 1 ≤ ((t + (n + 1) : ℕ) : ℤ) by push_cast; omega))
        le_rfl
    have hA : MeasurableSet[π.𝓕 ((t + (n + 1) : ℕ) : ℤ)]
        {ω | ∀ i < n, π.D ((t + i : ℕ) : ℤ) ω < z} :=
      π.𝓕.mono (show ((t + n : ℕ) : ℤ) ≤ ((t + (n + 1) : ℕ) : ℤ) by push_cast; omega) _ ih.1
    refine ⟨(measurableSet_lt hDn measurable_const).inter hA, ?_⟩
    have hB : MeasurableSet[MeasurableSpace.comap (π.D ((t + n : ℕ) : ℤ)) inferInstance]
        {ω | π.D ((t + n : ℕ) : ℤ) ω < z} := ⟨Set.Iio z, measurableSet_Iio, rfl⟩
    have hind := (Indep_iff _ _ _).1 (π.indep ((t + n : ℕ) : ℤ)) _ _ hB ih.1
    rw [hind, ih.2]
    have hDm : Measurable (π.D ((t + n : ℕ) : ℤ)) := (π.meas_D _).mono (π.𝓕.le _) le_rfl
    have hlaw : π.P {ω | π.D ((t + n : ℕ) : ℤ) ω < z} = μ (Set.Iio z) := by
      have := Measure.map_apply (μ := π.P) hDm (measurableSet_Iio (a := z))
      rw [π.law _] at this
      exact this.symm
    rw [hlaw, pow_succ, mul_comm]

/-- `∑_{t < L} q^(L - t) ≤ 1 / (1 - q)` for `0 ≤ q < 1`. -/
theorem e6_geom (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q < 1) (L : ℕ) :
    ∑ t ∈ Finset.range L, q ^ (L - t) ≤ 1 / (1 - q) := by
  have h1 : ∑ t ∈ Finset.range L, q ^ (L - t) = ∑ j ∈ Finset.range L, q ^ (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => q ^ (j + 1)) L]
    refine Finset.sum_congr rfl (fun t ht => ?_)
    rw [Finset.mem_range] at ht
    congr 1
    omega
  rw [h1]
  have h2 : (∑ j ∈ Finset.range L, q ^ j) * (1 - q) = 1 - q ^ L := geom_sum_mul_neg q L
  have h3 : ∑ j ∈ Finset.range L, q ^ (j + 1) = q * ∑ j ∈ Finset.range L, q ^ j := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun j _ => by ring)
  rw [h3, le_div_iff₀ (by linarith)]
  have h4 : 0 ≤ q ^ L := pow_nonneg hq0 L
  calc q * (∑ j ∈ Finset.range L, q ^ j) * (1 - q)
      = q * ((∑ j ∈ Finset.range L, q ^ j) * (1 - q)) := by ring
    _ = q * (1 - q ^ L) := by rw [h2]
    _ ≤ 1 := by nlinarith

theorem e6_RFE_meas_pkg {Ω : Type*} [MeasurableSpace Ω] (m : ℕ) (hm : 1 ≤ m)
    (D : ℕ → Ω → ℝ) (S : Ω → ℝ) (hS : Measurable S) (n : ℕ) (hD : ∀ k < n, Measurable (D k)) :
    Measurable (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases lt_or_ge n m with hn | hn
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun _ => 0 := by
        funext ω; exact (packing_recursion m hm _).1 _ n hn
      rw [e]; exact measurable_const
    · have e : (fun ω => packing m n (fun k => D k ω) (fun _ => S ω)) = fun ω =>
          max (packing m (n - 1) (fun k => D k ω) (fun _ => S ω))
            (packing m (n - m) (fun k => D k ω) (fun _ => S ω) +
              (S ω - ∑ j ∈ Finset.range m, D (n - m + j) ω)) := by
        funext ω; rw [(packing_recursion m hm _).2.1 _ n hn]; rfl
      rw [e]
      refine (ih _ (by omega) (fun k hk => hD k (by omega))).max
        ((ih _ (by omega) (fun k hk => hD k (by omega))).add
          (hS.sub (Finset.measurable_sum _ (fun j hj => hD _ ?_))))
      rw [Finset.mem_range] at hj
      omega

theorem e6_RFE_meas (m : ℕ) (hm : 1 ≤ m) (n : ℕ) :
    Measurable (fun q : (ℕ → ℝ) × ℝ => reversedFirstExpiry m n q.1 q.2) := by
  have h1 : Measurable (fun q : (ℕ → ℝ) × ℝ => packing m n (fun k => q.1 k) (fun _ => q.2)) :=
    e6_RFE_meas_pkg m hm (fun k (q : (ℕ → ℝ) × ℝ) => q.1 k) (fun q => q.2) measurable_snd n
      (fun k _ => (measurable_pi_apply k).comp measurable_fst)
  have h2 : Measurable (fun q : (ℕ → ℝ) × ℝ =>
      packing m (n - 1) (fun k => q.1 (k + 1)) (fun _ => q.2)) :=
    e6_RFE_meas_pkg m hm (fun k (q : (ℕ → ℝ) × ℝ) => q.1 (k + 1)) (fun q => q.2)
      measurable_snd (n - 1) (fun k _ => (measurable_pi_apply (k + 1)).comp measurable_fst)
  exact h1.sub h2

/-- The length of the clearing cycle at the start of a sequence is measurable. -/
theorem e6_N_meas (z : ℝ) : Measurable (fun x : ℕ → ℝ => clearingLength x z 0) := by
  refine measurable_to_countable' (fun N => ?_)
  cases N with
  | zero =>
    have hset : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {0} =
        ⋂ i, {x : ℕ → ℝ | x i < z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
      rw [e6_CL_eq_zero_iff]
      simp
    rw [hset]
    exact MeasurableSet.iInter (fun i => measurableSet_lt (measurable_pi_apply i) measurable_const)
  | succ M =>
    have hset : (fun x : ℕ → ℝ => clearingLength x z 0) ⁻¹' {M + 1} =
        {x : ℕ → ℝ | z ≤ x M} ∩ ⋂ i ∈ Finset.range M, {x : ℕ → ℝ | x i < z} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, Finset.mem_range]
      rw [e6_CL_eq_succ_iff]
      simp
    rw [hset]
    exact (measurableSet_le measurable_const (measurable_pi_apply M)).inter
      (Finset.measurableSet_biInter _
        (fun i _ => measurableSet_lt (measurable_pi_apply i) measurable_const))

/-- The integrand of inequality (6) as a functional of the whole process `(x, y, D)`. -/
noncomputable def e6_Phi (m : ℕ) (z s : ℝ) (w : ℤ → (ℕ → ℝ) × ℝ × ℝ) : ℝ :=
  max 0 (reversedFirstExpiry m (clearingLength (fun k : ℕ => (w k).2.2) z 0)
      (fun k : ℕ => (w k).2.2) s -
    max 0 (s - ∑ j ∈ Finset.range m, postOrder m (w 0).1 (w 0).2.1 j))

theorem e6_Phi_meas (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) : Measurable (e6_Phi m z s) := by
  have h1 : Measurable (fun r : ℕ × ((ℕ → ℝ) × ℝ) => reversedFirstExpiry m r.1 r.2.1 r.2.2) :=
    measurable_from_prod_countable_right (fun n => e6_RFE_meas m hm n)
  have hseq : Measurable (fun w : ℤ → (ℕ → ℝ) × ℝ × ℝ => fun k : ℕ => (w (k : ℤ)).2.2) :=
    measurable_pi_lambda _ (fun k => (measurable_pi_apply (k : ℤ)).snd.snd)
  have hR : Measurable (fun w : ℤ → (ℕ → ℝ) × ℝ × ℝ =>
      reversedFirstExpiry m (clearingLength (fun k : ℕ => (w k).2.2) z 0)
        (fun k : ℕ => (w k).2.2) s) :=
    h1.comp (((e6_N_meas z).comp hseq).prodMk (hseq.prodMk measurable_const))
  have hY : Measurable (fun w : ℤ → (ℕ → ℝ) × ℝ × ℝ =>
      ∑ j ∈ Finset.range m, postOrder m (w 0).1 (w 0).2.1 j) :=
    Finset.measurable_sum _ (fun j _ => (e6_measurable_postOrder m j).comp (measurable_pi_apply 0))
  unfold e6_Phi
  exact measurable_const.max (hR.sub (measurable_const.max (measurable_const.sub hY)))

/-- The functional at the process shifted by `t` is the cycle term of date `t`. -/
theorem e6_Phi_shift {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (z s : ℝ) (t : ℕ)
    (ω : π.Ω) :
    e6_Phi m z s (fun t' => (π.x (t' + (t : ℤ)) ω, π.y (t' + (t : ℤ)) ω, π.D (t' + (t : ℤ)) ω)) =
      max 0 (reversedFirstExpiry m (clearingLength (fun i => π.D ((t + i : ℕ) : ℤ) ω) z 0)
        (fun i => π.D ((t + i : ℕ) : ℤ) ω) s - max 0 (s - π.stock (t : ℤ) ω)) := by
  have e1 : (fun k : ℕ => π.D ((k : ℤ) + (t : ℤ)) ω) = fun i => π.D ((t + i : ℕ) : ℤ) ω := by
    funext i; congr 1; push_cast; ring
  unfold e6_Phi StationaryPolicy.stock
  simp only [zero_add]
  rw [e1]

/-! ## Main result -/

theorem e6x_part1 (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ) (hh : 0 < h) (hp : 0 < p)
    (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (s : ℝ) (hs : 0 ≤ s) (hsz : s ≤ nvTarget μ h p) :
    ∫ ω, max 0 (reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) (nvTarget μ h p) 0)
        (fun k : ℕ => π.D k ω) s - max 0 (s - π.stock 0 ω)) ∂π.P ≤ π.meanExpiry := by
  set z := nvTarget μ h p with hzdef
  have hx : ∀ s, Measurable (π.x s) := fun s => (π.meas_x s).mono (π.𝓕.le s) le_rfl
  have hy : ∀ s, Measurable (π.y s) := fun s => (π.meas_y s).mono (π.𝓕.le s) le_rfl
  have hD : ∀ s, Measurable (π.D s) := fun s => (π.meas_D s).mono (π.𝓕.le (s + 1)) le_rfl
  have hnn := e6_demand_nonneg hμ π
  -- the left side is the mean of the functional at the unshifted process
  set A := ∫ ω, e6_Phi m z s (fun t' => (π.x t' ω, π.y t' ω, π.D t' ω)) ∂π.P with hAdef
  have hLHS : ∫ ω, max 0 (reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) z 0)
      (fun k : ℕ => π.D k ω) s - max 0 (s - π.stock 0 ω)) ∂π.P = A := rfl
  rw [hLHS]
  -- the cycle term of date `t`
  set ac : ℕ → π.Ω → ℝ := fun t ω =>
    e6_Phi m z s (fun t' => (π.x (t' + (t : ℤ)) ω, π.y (t' + (t : ℤ)) ω, π.D (t' + (t : ℤ)) ω))
    with hacdef
  have hac_int_eq : ∀ t : ℕ, ∫ ω, ac t ω ∂π.P = A := fun t =>
    e6_stat π (e6_Phi m z s) (e6_Phi_meas m hm z s) (t : ℤ)
  have hacm : ∀ t : ℕ, Measurable (ac t) := fun t =>
    (e6_Phi_meas m hm z s).comp
      (measurable_pi_lambda _ (fun t' => (hx _).prodMk ((hy _).prodMk (hD _))))
  have hacb : ∀ t : ℕ, ∀ᵐ ω ∂π.P, 0 ≤ ac t ω ∧ ac t ω ≤ s := by
    intro t
    filter_upwards [hnn] with ω hω
    have e := e6_Phi_shift π z s t ω
    have hR := e6_R_le m hm (clearingLength (fun i => π.D ((t + i : ℕ) : ℤ) ω) z 0)
      (fun i => π.D ((t + i : ℕ) : ℤ) ω) (fun i => hω _) s hs
    refine ⟨?_, ?_⟩
    · show 0 ≤ e6_Phi m z s _
      rw [e]; exact le_max_left _ _
    · show e6_Phi m z s _ ≤ s
      rw [e]
      exact max_le hs (by linarith [le_max_left 0 (s - π.stock (t : ℤ) ω)])
  have hacint : ∀ t : ℕ, Integrable (ac t) π.P := by
    intro t
    refine Integrable.of_bound (hacm t).aestronglyMeasurable s ((hacb t).mono (fun ω hω => ?_))
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [hω.1, hω.2]
  -- expiries
  have hEint : ∀ t : ℤ, Integrable (π.expiryAt t) π.P := by
    intro t
    refine Integrable.of_bound (e6_measurable_expiryAt π t).aestronglyMeasurable
      z (Eventually.of_forall (fun ω => ?_))
    have hb := e6_expiryAt_bounds hm π t ω
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [(hY t ω).2]
  -- no clearing demand in the block from `t`
  set B : ℕ → ℕ → Set π.Ω := fun L t => {ω | ∀ i < L - t, π.D ((t + i : ℕ) : ℤ) ω < z}
    with hBdef
  have hBm : ∀ L t, MeasurableSet (B L t) := fun L t =>
    π.𝓕.le _ _ (e6_noclear π z t (L - t)).1
  have hBP : ∀ L t, (π.P (B L t)).toReal = (μ (Set.Iio z)).toReal ^ (L - t) := by
    intro L t
    show (π.P {ω | ∀ i < L - t, π.D ((t + i : ℕ) : ℤ) ω < z}).toReal = _
    rw [(e6_noclear π z t (L - t)).2, ENNReal.toReal_pow]
  have hindint : ∀ L t, Integrable ((B L t).indicator (fun _ => s)) π.P := fun L t =>
    (integrable_const s).indicator (hBm L t)
  -- the pathwise bound
  have hpath : ∀ L : ℕ, ∀ᵐ ω ∂π.P, ∑ t ∈ Finset.range L, ac t ω ≤
      ∑ t ∈ Finset.range L, π.expiryAt (t : ℤ) ω +
        ∑ t ∈ Finset.range L, (B L t).indicator (fun _ => s) ω := by
    intro L
    filter_upwards [hnn] with ω hω
    have hterm : ∀ t ∈ Finset.range L, ac t ω ≤
        max 0 (reversedFirstExpiry m (L - t) (fun i => π.D ((t + i : ℕ) : ℤ) ω) s -
          max 0 (s - π.stock (t : ℤ) ω)) + (B L t).indicator (fun _ => s) ω := by
      intro t _
      show e6_Phi m z s _ ≤ _
      rw [e6_Phi_shift π z s t ω]
      refine e6_term m hm (fun k : ℕ => π.D (k : ℤ) ω) (fun k => hω _) z s _ _ hs hsz t L
        (fun hB => ?_) (Set.indicator_nonneg (fun _ _ => hs) _)
      rw [Set.indicator_of_mem (show ω ∈ B L t from hB)]
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_add_distrib] at hsum
    have hwin : ∀ i, i + m ≤ L → π.stock (i : ℤ) ω -
        ∑ j ∈ Finset.range m, π.D ((i + j : ℕ) : ℤ) ω ≤
          ∑ j ∈ Finset.Ico i (i + m), π.expiryAt (j : ℤ) ω := by
      intro i _
      have h2 := (stationary_window_expiry μ m hm π (i : ℤ) ω (fun j _ => hω _)).2
      simp only [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left, Nat.cast_add]
      exact h2
    have hpw : ∑ t ∈ Finset.range L,
        max 0 (reversedFirstExpiry m (L - t) (fun i => π.D ((t + i : ℕ) : ℤ) ω) s -
          max 0 (s - π.stock (t : ℤ) ω)) ≤ ∑ t ∈ Finset.range L, π.expiryAt (t : ℤ) ω :=
      e6_path_sum m L hm (fun k : ℕ => π.D (k : ℤ) ω) (fun t => π.stock (t : ℤ) ω)
        (fun t => π.expiryAt (t : ℤ) ω) s (fun t => (e6_expiryAt_bounds hm π t ω).1) hwin
    linarith
  -- q = P(D < z) < 1
  set q := (μ (Set.Iio z)).toReal with hqdef
  have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
  have hq1 : q < 1 := by
    have h1 := e6_Iio_le μ hμ h p hh hp
    have h2 : p / (p + h) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    exact lt_of_le_of_lt h1 h2
  -- L A ≤ L V + s / (1 - q)
  have key : ∀ L : ℕ, (L : ℝ) * A ≤ L * π.meanExpiry + s * (1 / (1 - q)) := by
    intro L
    have hE1 : Integrable (fun ω => ∑ t ∈ Finset.range L, π.expiryAt (t : ℤ) ω) π.P :=
      integrable_finsetSum (Finset.range L) (fun (t : ℕ) _ => hEint (t : ℤ))
    have hI1 : Integrable (fun ω => ∑ t ∈ Finset.range L, (B L t).indicator (fun _ => s) ω)
        π.P :=
      integrable_finsetSum (Finset.range L) (fun (t : ℕ) _ => hindint L t)
    have hgint : Integrable (fun ω => ∑ t ∈ Finset.range L, π.expiryAt (t : ℤ) ω +
        ∑ t ∈ Finset.range L, (B L t).indicator (fun _ => s) ω) π.P := hE1.add hI1
    have hle := integral_mono_ae (integrable_finsetSum (Finset.range L) (fun (t : ℕ) _ => hacint t))
      hgint (hpath L)
    rw [integral_finsetSum (Finset.range L) (fun (t : ℕ) _ => hacint t),
      integral_add hE1 hI1,
      integral_finsetSum (Finset.range L) (fun (t : ℕ) _ => hEint (t : ℤ)),
      integral_finsetSum (Finset.range L) (fun (t : ℕ) _ => hindint L t)] at hle
    have h3 : ∀ t ∈ Finset.range L, ∫ ω, (B L t).indicator (fun _ => s) ω ∂π.P =
        q ^ (L - t) * s := by
      intro t _
      rw [integral_indicator_const s (hBm L t), smul_eq_mul, measureReal_def, hBP L t]
    rw [Finset.sum_congr rfl (fun t _ => hac_int_eq t),
      Finset.sum_congr rfl (fun (t : ℕ) _ => e6_integral_expiryAt π (t : ℤ)),
      Finset.sum_congr rfl h3] at hle
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hle
    rw [← Finset.sum_mul] at hle
    have hg := e6_geom q hq0 hq1 L
    nlinarith
  -- conclude by letting `L` grow
  by_contra hcon
  have hVA : π.meanExpiry < A := not_le.1 hcon
  have hAV : 0 < A - π.meanExpiry := sub_pos.2 hVA
  obtain ⟨L, hL⟩ := exists_nat_gt (s * (1 / (1 - q)) / (A - π.meanExpiry))
  rw [div_lt_iff₀ hAV] at hL
  have := key L
  nlinarith


/-! ## Packing only depends on the first `n` demands; packing reversal
(copied from the verified `packing_reversal` proof) -/

theorem e6x_packing_congr (m n : ℕ) (d d' y : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) :
    packing m n d y = packing m n d' y := by
  have hW : ∀ J ∈ windowCollections m n,
      ∑ i ∈ J, windowSurplus m d y i = ∑ i ∈ J, windowSurplus m d' y i := by
    intro J hJ
    refine Finset.sum_congr rfl (fun i hi => ?_)
    unfold windowSurplus
    congr 1
    refine Finset.sum_congr rfl (fun j hj => hd _ ?_)
    have h1 := hJ.1 i hi
    have h2 := Finset.mem_range.1 hj
    omega
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, hW J hJ⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J, hJ, (hW J hJ).symm⟩

lemma e6x_ws_rev (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (i : ℕ) (hi : i + m ≤ n) :
    windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i =
      windowSurplus m d (fun _ => s) (n - m - i) := by
  unfold windowSurplus
  congr 1
  rw [← Finset.sum_range_reflect (fun j => d (n - m - i + j)) m]
  refine Finset.sum_congr rfl (fun j hj => ?_)
  rw [Finset.mem_range] at hj
  show d (n - 1 - (i + j)) = d (n - m - i + (m - 1 - j))
  congr 1
  omega

lemma e6x_wc_image (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) :
    J.image (fun i => n - m - i) ∈ windowCollections m n := by
  obtain ⟨h1, h2⟩ := hJ
  refine ⟨fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [Finset.mem_image] at hi
    obtain ⟨a, ha, rfl⟩ := hi
    have := h1 a ha
    omega
  · rw [Finset.mem_image] at hi hj
    obtain ⟨a, ha, rfl⟩ := hi
    obtain ⟨b, hb, rfl⟩ := hj
    have ha' := h1 a ha
    have hb' := h1 b hb
    have hba : b < a := by omega
    have := h2 b hb a ha hba
    omega

lemma e6x_inj (m n : ℕ) (J : Finset ℕ) (hJ : J ∈ windowCollections m n) :
    Set.InjOn (fun i => n - m - i) (J : Set ℕ) := by
  intro a ha b hb hab
  have ha' := hJ.1 a ha
  have hb' := hJ.1 b hb
  simp only at hab
  omega

lemma e6x_sum_image (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (J : Finset ℕ)
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m d (fun _ => s) i := by
  rw [Finset.sum_image (e6x_inj m n J hJ)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := hJ.1 i hi
  rw [e6x_ws_rev m n d s (n - m - i) (by omega)]
  congr 1
  omega

lemma e6x_sum_image' (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) (J : Finset ℕ)
    (hJ : J ∈ windowCollections m n) :
    ∑ i ∈ J.image (fun i => n - m - i), windowSurplus m d (fun _ => s) i =
      ∑ i ∈ J, windowSurplus m (fun k => d (n - 1 - k)) (fun _ => s) i := by
  rw [Finset.sum_image (e6x_inj m n J hJ)]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' := hJ.1 i hi
  rw [e6x_ws_rev m n d s i hi']

/-- Reversing the first `n` demands does not change the packing value. -/
lemma e6x_packing_rev (m n : ℕ) (d : ℕ → ℝ) (s : ℝ) :
    packing m n d (fun _ => s) = packing m n (fun k => d (n - 1 - k)) (fun _ => s) := by
  unfold packing
  congr 1
  ext x
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.image (fun i => n - m - i), e6x_wc_image m n J hJ,
      (e6x_sum_image m n d s J hJ).symm⟩
  · rintro ⟨J, hJ, rfl⟩
    exact ⟨J.image (fun i => n - m - i), e6x_wc_image m n J hJ,
      (e6x_sum_image' m n d s J hJ).symm⟩

theorem e6x_rfe_congr (m n : ℕ) (d d' : ℕ → ℝ) (hd : ∀ k < n, d k = d' k) (σ : ℝ) :
    reversedFirstExpiry m n d σ = reversedFirstExpiry m n d' σ := by
  unfold reversedFirstExpiry
  rw [e6x_packing_congr m n d d' _ hd,
    e6x_packing_congr m (n - 1) (fun i => d (i + 1)) (fun i => d' (i + 1)) _
      (fun k hk => hd _ (by omega))]

/-- The expiry on date `t` of the store that starts empty is the first-date expiry of the
reversed store on the demands `d t, d (t - 1), ..., d 0`. -/
theorem e6x_expiry_rev (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (s : ℝ)
    (hs : 0 ≤ s) (t : ℕ) :
    expiry m d (fun _ => s) t = reversedFirstExpiry m (t + 1) (fun k => d (t - k)) s := by
  have h1 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) (t + 1)
  have h0 := fifo_expiry_eq_packing m hm d (fun _ => s) hd (fun _ => hs) t
  rw [Finset.sum_range_succ] at h1
  have e1 : expiry m d (fun _ => s) t =
      packing m (t + 1) d (fun _ => s) - packing m t d (fun _ => s) := by linarith
  rw [e1]
  unfold reversedFirstExpiry
  have a1 : packing m (t + 1) d (fun _ => s) =
      packing m (t + 1) (fun k => d (t - k)) (fun _ => s) := by
    rw [e6x_packing_rev m (t + 1) d s]
    apply e6x_packing_congr
    intro k hk; congr 1
  have a2 : packing m t d (fun _ => s) =
      packing m (t + 1 - 1) (fun i => d (t - (i + 1))) (fun _ => s) := by
    rw [e6x_packing_rev m t d s, show t + 1 - 1 = t by omega]
    apply e6x_packing_congr
    intro k hk; congr 1; omega
  rw [a1, a2]

/-! ## Laws of demand blocks and sequences (adapted from the verified Lemma 3 proof) -/

/-- Boxes of consecutive demands: measurability and product formula. -/
theorem e6x_box {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (A : ℕ → Set ℝ) (hA : ∀ i, MeasurableSet (A i)) (n : ℕ) :
    MeasurableSet[F n] {ω | ∀ i < n, D i ω ∈ A i} ∧
      P {ω | ∀ i < n, D i ω ∈ A i} = ∏ i ∈ Finset.range n, μ (A i) := by
  induction n with
  | zero =>
    have e : {ω : Ω | ∀ i < 0, D i ω ∈ A i} = Set.univ := by
      ext ω; simp
    rw [e]
    exact ⟨MeasurableSet.univ, by simp⟩
  | succ n ih =>
    have hset : {ω | ∀ i < n + 1, D i ω ∈ A i} = D n ⁻¹' A n ∩ {ω | ∀ i < n, D i ω ∈ A i} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage]
      constructor
      · intro hω
        exact ⟨hω n (by omega), fun i hi => hω i (by omega)⟩
      · rintro ⟨h1, h2⟩ i hi
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
        · exact h2 i hi
        · exact h1
    rw [hset]
    refine ⟨(hDF n (hA n)).inter (hFmono (Nat.le_succ n) _ ih.1), ?_⟩
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    have hc : MeasurableSet[MeasurableSpace.comap (D n) inferInstance] (D n ⁻¹' A n) :=
      ⟨A n, hA n, rfl⟩
    rw [(Indep_iff _ _ _).1 (hind n) _ _ hc ih.1, ih.2, Finset.prod_range_succ,
      ← Measure.map_apply hDm (hA n), hlaw n, mul_comm]

/-- The whole demand sequence has the law `μ^ℕ`. -/
theorem e6x_law_seq {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) :
    P.map (fun ω i => D i ω) = Measure.infinitePi (fun _ : ℕ => μ) := by
  apply Measure.eq_infinitePi
  intro s t ht
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hX : Measurable (fun ω i => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  rw [Measure.map_apply hX (MeasurableSet.pi s.countable_toSet (fun i _ => ht i))]
  set L := s.sup id + 1 with hL
  have hsL : ∀ i ∈ s, i < L := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  set A : ℕ → Set ℝ := fun i => if i ∈ s then t i else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]; split_ifs
    · exact ht i
    · exact MeasurableSet.univ
  have hpre : (fun ω i => D i ω) ⁻¹' Set.pi (↑s) t = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i _
      split_ifs with his
      · exact hω i his
      · trivial
    · intro hω i his
      have := hω i (hsL i his)
      rwa [if_pos his] at this
  rw [hpre, (e6x_box P μ F hFmono D hDF hFle hind hlaw A hA L).2]
  have e : ∀ i ∈ Finset.range L, μ (A i) = if i ∈ s then μ (t i) else 1 := by
    intro i _
    simp only [hA_def]
    split_ifs <;> simp
  rw [Finset.prod_congr rfl e, Finset.prod_ite_mem, Finset.inter_eq_right.2]
  intro i hi
  exact Finset.mem_range.2 (hsL i hi)

/-- The first `L` demands have law `μ^L`. -/
theorem e6x_law_pi {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D i ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D i ω) := measurable_pi_lambda _ (fun i => hDm i)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun i => if h : i < L then s ⟨i, h⟩ else Set.univ with hA_def
  have hA : ∀ i, MeasurableSet (A i) := fun i => by
    simp only [hA_def]
    split_ifs with h
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D i ω) ⁻¹' Set.univ.pi s = {ω | ∀ i < L, D i ω ∈ A i} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω i hi
      rw [dif_pos hi]
      exact hω ⟨i, hi⟩
    · intro hω i
      have := hω i i.isLt
      rwa [dif_pos i.isLt] at this
  rw [hpre, (e6x_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun i => μ (A i)) L]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  simp only [hA_def, dif_pos i.isLt]

/-- The first `L` demands taken in reverse order also have law `μ^L`. -/
theorem e6x_law_rev {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [IsProbabilityMeasure μ] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P)
    (hlaw : ∀ n, P.map (D n) = μ) (L : ℕ) :
    P.map (fun ω (i : Fin L) => D (L - 1 - i) ω) = Measure.pi (fun _ : Fin L => μ) := by
  have hDm : ∀ n, Measurable (D n) := fun n => (hDF n).mono (hFle (n + 1)) le_rfl
  have hV : Measurable (fun ω (i : Fin L) => D (L - 1 - i) ω) :=
    measurable_pi_lambda _ (fun i => hDm _)
  refine (Measure.pi_eq (fun s hs => ?_)).symm
  rw [Measure.map_apply hV (MeasurableSet.univ_pi hs)]
  set A : ℕ → Set ℝ := fun j => if hj : j < L then s ⟨L - 1 - j, by omega⟩ else Set.univ
    with hA_def
  have hA : ∀ j, MeasurableSet (A j) := fun j => by
    simp only [hA_def]
    split_ifs with hj
    · exact hs _
    · exact MeasurableSet.univ
  have hpre : (fun ω (i : Fin L) => D (L - 1 - i) ω) ⁻¹' Set.univ.pi s =
      {ω | ∀ j < L, D j ω ∈ A j} := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_univ_pi, Set.mem_ofPred_eq, hA_def]
    constructor
    · intro hω j hj
      rw [dif_pos hj]
      have := hω ⟨L - 1 - j, by omega⟩
      simp only at this
      rwa [show L - 1 - (L - 1 - j) = j by omega] at this
    · intro hω i
      have := hω (L - 1 - i) (by omega)
      rw [dif_pos (by omega)] at this
      have e : (⟨L - 1 - (L - 1 - (i : ℕ)), by omega⟩ : Fin L) = i := Fin.ext (by simp; omega)
      rwa [e] at this
  rw [hpre, (e6x_box P μ F hFmono D hDF hFle hind hlaw A hA L).2,
    ← Fin.prod_univ_eq_prod_range (fun j => μ (A j)) L]
  refine Fintype.prod_equiv Fin.revPerm _ _ (fun i => ?_)
  simp only [hA_def, dif_pos i.isLt, Fin.revPerm_apply]
  congr 2
  ext
  simp [Fin.val_rev]
  omega

/-! ## Independence of the demand sequence from the initial information -/

/-- If `A ⊥ B` and `C ⊥ (A ⊔ B)`, then `(C ⊔ A) ⊥ B`. -/
theorem e6x_indep_sup {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] (A B C : MeasurableSpace Ω) (hA : A ≤ mΩ) (hB : B ≤ mΩ)
    (hC : C ≤ mΩ) (hAB : Indep A B P) (hCAB : Indep C (A ⊔ B) P) : Indep (C ⊔ A) B P := by
  set p1 : Set (Set Ω) :=
    {u | ∃ a c, MeasurableSet[A] a ∧ MeasurableSet[C] c ∧ u = a ∩ c} with hp1_def
  have hp1 : IsPiSystem p1 := by
    rintro _ ⟨a1, c1, ha1, hc1, rfl⟩ _ ⟨a2, c2, ha2, hc2, rfl⟩ _
    refine ⟨a1 ∩ a2, c1 ∩ c2, ha1.inter ha2, hc1.inter hc2, ?_⟩
    ext x; simp only [Set.mem_inter_iff]; tauto
  have hgen : C ⊔ A = MeasurableSpace.generateFrom p1 := by
    apply le_antisymm
    · refine sup_le (fun c hc => ?_) (fun a ha => ?_)
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨Set.univ, c, MeasurableSet.univ, hc, (Set.univ_inter c).symm⟩
      · exact MeasurableSpace.measurableSet_generateFrom
          ⟨a, Set.univ, ha, MeasurableSet.univ, (Set.inter_univ a).symm⟩
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨a, c, ha, hc, rfl⟩
      exact MeasurableSet.inter ((le_sup_right : A ≤ C ⊔ A) a ha)
        ((le_sup_left : C ≤ C ⊔ A) c hc)
  refine IndepSets.indep (sup_le hC hA) hB hp1 (@MeasurableSpace.isPiSystem_measurableSet Ω B)
    hgen (@MeasurableSpace.generateFrom_measurableSet Ω B).symm ?_
  rw [IndepSets_iff]
  rintro _ b ⟨a, c, ha, hc, rfl⟩ hb
  have hab : MeasurableSet[A ⊔ B] (a ∩ b) :=
    MeasurableSet.inter ((le_sup_left : A ≤ A ⊔ B) a ha) ((le_sup_right : B ≤ A ⊔ B) b hb)
  have h1 := (Indep_iff _ _ _).1 hCAB c (a ∩ b) hc hab
  have h2 := (Indep_iff _ _ _).1 hCAB c a hc ((le_sup_left : A ≤ A ⊔ B) a ha)
  have h3 := (Indep_iff _ _ _).1 hAB a b ha hb
  calc P (a ∩ c ∩ b) = P (c ∩ (a ∩ b)) := by
        congr 1; ext x; simp only [Set.mem_inter_iff]; tauto
    _ = P c * P (a ∩ b) := h1
    _ = P c * (P a * P b) := by rw [h3]
    _ = P (c ∩ a) * P b := by rw [h2, mul_assoc]
    _ = P (a ∩ c) * P b := by rw [Set.inter_comm]

/-- The σ-algebra of the demands `D_0, ..., D_{n-1}`. -/
@[instance_reducible]
noncomputable def e6xSig {Ω : Type*} (D : ℕ → Ω → ℝ) (n : ℕ) : MeasurableSpace Ω :=
  ⨆ i ∈ Finset.range n, MeasurableSpace.comap (D i) inferInstance

lemma e6xSig_meas {Ω : Type*} (D : ℕ → Ω → ℝ) (n i : ℕ) (hi : i < n) :
    Measurable[e6xSig D n] (D i) :=
  Measurable.of_comap_le (le_iSup₂ (f := fun j (_ : j ∈ Finset.range n) =>
    MeasurableSpace.comap (D j) inferInstance) i (Finset.mem_range.2 hi))

lemma e6xSig_le_F {Ω : Type*} (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (n : ℕ) :
    e6xSig D n ≤ F n := by
  refine iSup₂_le (fun i hi => ?_)
  rw [Finset.mem_range] at hi
  exact (hDF i).comap_le.trans (hFmono (by omega))

/-- The demands `D_0, ..., D_{n-1}` are independent of `F 0`. -/
lemma e6xSig_indep {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P) (n : ℕ) :
    Indep (e6xSig D n) (F 0) P := by
  induction n with
  | zero =>
    have e : e6xSig D 0 = ⊥ := by simp [e6xSig]
    rw [e]; exact indep_bot_left _
  | succ n ih =>
    have e : e6xSig D (n + 1) = MeasurableSpace.comap (D n) inferInstance ⊔ e6xSig D n := by
      simp only [e6xSig, Finset.range_add_one, Finset.iSup_insert]
    rw [e]
    have hDm : Measurable (D n) := (hDF n).mono (hFle (n + 1)) le_rfl
    refine e6x_indep_sup _ _ _ ((e6xSig_le_F F hFmono D hDF n).trans (hFle n)) (hFle 0)
      hDm.comap_le ih ?_
    exact indep_of_indep_of_le_right (hind n)
      (sup_le (e6xSig_le_F F hFmono D hDF n) (hFmono (Nat.zero_le n)))

/-- The whole demand sequence is independent of `F 0`. -/
theorem e6x_indep_future {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω)
    [IsProbabilityMeasure P] (F : ℕ → MeasurableSpace Ω) (hFmono : Monotone F)
    (D : ℕ → Ω → ℝ) (hDF : ∀ n, Measurable[F (n + 1)] (D n)) (hFle : ∀ n, F n ≤ mΩ)
    (hind : ∀ n, Indep (MeasurableSpace.comap (D n) inferInstance) (F n) P) :
    Indep (MeasurableSpace.comap (fun ω i => D i ω) MeasurableSpace.pi) (F 0) P := by
  have hmono : Monotone (fun n => e6xSig D n) := by
    intro a b hab
    refine iSup₂_le (fun i hi => ?_)
    exact (e6xSig_meas D b i (by rw [Finset.mem_range] at hi; omega)).comap_le
  have hsup : Indep (⨆ n, e6xSig D n) (F 0) P :=
    indep_iSup_of_directed_le (fun n => e6xSig_indep P F hFmono D hDF hFle hind n)
      (fun n => (e6xSig_le_F F hFmono D hDF n).trans (hFle n)) (hFle 0) hmono.directed_le
  refine indep_of_indep_of_le_left hsup ?_
  simp only [MeasurableSpace.pi, MeasurableSpace.comap_iSup, MeasurableSpace.comap_comp]
  refine iSup_le (fun i => ?_)
  exact ((e6xSig_meas D (i + 1) i (by omega)).comap_le).trans
    (le_iSup (fun n => e6xSig D n) (i + 1))



/-! ## Demand environments -/

lemma e6x_D_meas {μ : Measure ℝ} (S : DemandEnv μ) (t : ℕ) : Measurable (S.D t) :=
  (S.meas t).mono (S.𝓕.le (t + 1)) le_rfl

/-- The demands of an environment are almost surely nonnegative. -/
lemma e6x_demand_nonneg {μ : Measure ℝ} (hμ : μ (Set.Iio 0) = 0) (S : DemandEnv μ) :
    ∀ᵐ ω ∂S.P, ∀ t, 0 ≤ S.D t ω := by
  rw [ae_all_iff]
  intro t
  have h1 : S.P (S.D t ⁻¹' Set.Iio 0) = 0 := by
    have := Measure.map_apply (μ := S.P) (e6x_D_meas S t) (measurableSet_Iio (a := (0 : ℝ)))
    rw [S.law t, hμ] at this
    exact this.symm
  rw [ae_iff]
  have hset : {ω | ¬ 0 ≤ S.D t ω} = S.D t ⁻¹' Set.Iio 0 := by
    ext ω; simp
  rw [hset]; exact h1

/-- `P(D_0, ..., D_{r-1} < z) = μ(D < z)^r`. -/
lemma e6x_box_low {μ : Measure ℝ} [IsProbabilityMeasure μ] (S : DemandEnv μ) (r : ℕ) (z : ℝ) :
    S.P {ω | ∀ j < r, S.D j ω < z} = μ (Set.Iio z) ^ r := by
  have := (e6x_box S.P μ (fun n => S.𝓕 n) (fun a b hab => S.𝓕.mono hab) S.D S.meas
    (fun n => S.𝓕.le n) S.indep S.law (fun _ => Set.Iio z) (fun _ => measurableSet_Iio) r).2
  simpa [Finset.prod_const, Finset.card_range] using this

/-! ## Forward expiry versus the reversed block -/

/-- Extension of a finite block by zeros. -/
noncomputable def e6x_ext (n : ℕ) (v : Fin n → ℝ) (k : ℕ) : ℝ :=
  if hk : k < n then v ⟨k, hk⟩ else 0

theorem e6x_ext_meas (n k : ℕ) : Measurable (fun v : Fin n → ℝ => e6x_ext n v k) := by
  unfold e6x_ext
  by_cases hk : k < n
  · simp only [hk, dite_true]; exact measurable_pi_apply _
  · simp only [hk, dite_false]; exact measurable_const

theorem e6x_ext_meas' (n : ℕ) : Measurable (fun v : Fin n → ℝ => e6x_ext n v) :=
  measurable_pi_lambda _ (fun k => e6x_ext_meas n k)

/-- First-date reversed expiry of a finite block. -/
noncomputable def e6x_Phi (m n : ℕ) (s : ℝ) (v : Fin n → ℝ) : ℝ :=
  reversedFirstExpiry m n (e6x_ext n v) s

theorem e6x_Phi_meas (m : ℕ) (hm : 1 ≤ m) (n : ℕ) (s : ℝ) : Measurable (e6x_Phi m n s) := by
  have h := (e6_RFE_meas m hm n).comp ((e6x_ext_meas' n).prodMk (measurable_const (a := s)))
  exact h

/-- The expiry on date `t` has the law of the first-date reversed expiry on the first `t + 1`
demands. -/
theorem e6x_Pexp {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (s : ℝ) (hs : 0 ≤ s) (t : ℕ) (B : Set ℝ)
    (hB : MeasurableSet B) :
    S.P {ω | expiry m (fun k => S.D k ω) (fun _ => s) t ∈ B} =
      S.P {ω | reversedFirstExpiry m (t + 1) (fun k => S.D k ω) s ∈ B} := by
  have h1 : S.P {ω | expiry m (fun k => S.D k ω) (fun _ => s) t ∈ B} =
      S.P {ω | reversedFirstExpiry m (t + 1) (fun k => S.D (t - k) ω) s ∈ B} := by
    refine measure_congr ?_
    filter_upwards [e6x_demand_nonneg hμ S] with ω hω
    simp only [eq_iff_iff]
    show expiry m (fun k => S.D k ω) (fun _ => s) t ∈ B ↔
      reversedFirstExpiry m (t + 1) (fun k => S.D (t - k) ω) s ∈ B
    rw [e6x_expiry_rev m hm _ hω s hs t]
  rw [h1]
  have hset : MeasurableSet {v : Fin (t + 1) → ℝ | e6x_Phi m (t + 1) s v ∈ B} :=
    e6x_Phi_meas m hm (t + 1) s hB
  have hVr : Measurable (fun ω (i : Fin (t + 1)) => S.D (t + 1 - 1 - i) ω) :=
    measurable_pi_lambda _ (fun i => e6x_D_meas S _)
  have hV : Measurable (fun ω (i : Fin (t + 1)) => S.D i ω) :=
    measurable_pi_lambda _ (fun i => e6x_D_meas S _)
  have e1 : {ω | reversedFirstExpiry m (t + 1) (fun k => S.D (t - k) ω) s ∈ B} =
      (fun ω (i : Fin (t + 1)) => S.D (t + 1 - 1 - i) ω) ⁻¹'
        {v | e6x_Phi m (t + 1) s v ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, e6x_Phi]
    rw [e6x_rfe_congr m (t + 1) (fun k => S.D (t - k) ω)
      (e6x_ext (t + 1) (fun i : Fin (t + 1) => S.D (t + 1 - 1 - i) ω))
      (fun k hk => by simp only [e6x_ext, dif_pos hk]; congr 1)]
  have e2 : {ω | reversedFirstExpiry m (t + 1) (fun k => S.D k ω) s ∈ B} =
      (fun ω (i : Fin (t + 1)) => S.D i ω) ⁻¹' {v | e6x_Phi m (t + 1) s v ∈ B} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, e6x_Phi]
    rw [e6x_rfe_congr m (t + 1) (fun k => S.D k ω)
      (e6x_ext (t + 1) (fun i : Fin (t + 1) => S.D i ω))
      (fun k hk => by simp only [e6x_ext, dif_pos hk])]
  rw [e1, e2, ← Measure.map_apply hVr hset, ← Measure.map_apply hV hset,
    e6x_law_rev S.P μ (fun n => S.𝓕 n) (fun a b hab => S.𝓕.mono hab) S.D S.meas
      (fun n => S.𝓕.le n) S.indep S.law (t + 1),
    e6x_law_pi S.P μ (fun n => S.𝓕 n) (fun a b hab => S.𝓕.mono hab) S.D S.meas
      (fun n => S.𝓕.le n) S.indep S.law (t + 1)]

/-! ## Block versus cycle -/

/-- First-date reversed expiry over the clearing cycle at the start of `x`. -/
noncomputable def e6x_Rc (m : ℕ) (z s : ℝ) (x : ℕ → ℝ) : ℝ :=
  reversedFirstExpiry m (clearingLength x z 0) x s

theorem e6x_Rc_meas (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) : Measurable (fun x => e6x_Rc m z s x) := by
  have h1 : Measurable (fun r : ℕ × ((ℕ → ℝ) × ℝ) => reversedFirstExpiry m r.1 r.2.1 r.2.2) :=
    measurable_from_prod_countable_right (fun n => e6_RFE_meas m hm n)
  have h2 : Measurable (fun x : ℕ → ℝ => (clearingLength x z 0, (x, s))) :=
    (e6_N_meas z).prodMk (measurable_id.prodMk measurable_const)
  have h3 := h1.comp h2
  unfold e6x_Rc
  exact h3

/-- With a clearing demand among the first `n`, the block and cycle reversed stores have the
same first-date expiry. -/
theorem e6x_block_cycle (m : ℕ) (hm : 1 ≤ m) (d : ℕ → ℝ) (hd : ∀ k, 0 ≤ d k) (z s : ℝ)
    (hsz : s ≤ z) (n : ℕ) (hex : ∃ j < n, z ≤ d j) :
    reversedFirstExpiry m n d s = e6x_Rc m z s d := by
  obtain ⟨j, hjn, hj⟩ := hex
  have h := e6_cycle_eq m hm d hd z s hsz 0 n j (by omega) (by rw [zero_add]; exact hj)
  simp only [zero_add, Nat.sub_zero] at h
  unfold e6x_Rc
  exact h.symm

theorem e6x_Pblock {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (S : DemandEnv μ) (m : ℕ) (hm : 1 ≤ m) (z s : ℝ) (hsz : s ≤ z) (n : ℕ) (B : Set ℝ) :
    S.P {ω | reversedFirstExpiry m n (fun k => S.D k ω) s ∈ B} ≤
        S.P {ω | e6x_Rc m z s (fun k => S.D k ω) ∈ B} + μ (Set.Iio z) ^ n ∧
      S.P {ω | e6x_Rc m z s (fun k => S.D k ω) ∈ B} ≤
        S.P {ω | reversedFirstExpiry m n (fun k => S.D k ω) s ∈ B} + μ (Set.Iio z) ^ n := by
  have hC := e6x_box_low S n z
  set C := {ω | ∀ j < n, S.D j ω < z} with hCdef
  constructor
  · calc S.P {ω | reversedFirstExpiry m n (fun k => S.D k ω) s ∈ B}
        ≤ S.P ({ω | e6x_Rc m z s (fun k => S.D k ω) ∈ B} ∪ C) := by
          refine measure_mono_ae ?_
          filter_upwards [e6x_demand_nonneg hμ S] with ω hω
          intro hA
          show ω ∈ {ω | e6x_Rc m z s (fun k => S.D k ω) ∈ B} ∪ C
          by_cases hc : ∀ j < n, S.D j ω < z
          · exact Or.inr hc
          · left
            push Not at hc
            obtain ⟨j, hj, hzj⟩ := hc
            have e := e6x_block_cycle m hm (fun k => S.D k ω) hω z s hsz n ⟨j, hj, hzj⟩
            show e6x_Rc m z s (fun k => S.D k ω) ∈ B
            rw [← e]; exact hA
      _ ≤ _ := by rw [← hC]; exact measure_union_le _ _
  · calc S.P {ω | e6x_Rc m z s (fun k => S.D k ω) ∈ B}
        ≤ S.P ({ω | reversedFirstExpiry m n (fun k => S.D k ω) s ∈ B} ∪ C) := by
          refine measure_mono_ae ?_
          filter_upwards [e6x_demand_nonneg hμ S] with ω hω
          intro hA
          show ω ∈ {ω | reversedFirstExpiry m n (fun k => S.D k ω) s ∈ B} ∪ C
          by_cases hc : ∀ j < n, S.D j ω < z
          · exact Or.inr hc
          · left
            push Not at hc
            obtain ⟨j, hj, hzj⟩ := hc
            have e := e6x_block_cycle m hm (fun k => S.D k ω) hω z s hsz n ⟨j, hj, hzj⟩
            show reversedFirstExpiry m n (fun k => S.D k ω) s ∈ B
            rw [e]; exact hA
      _ ≤ _ := by rw [← hC]; exact measure_union_le _ _

/-- A sequence within `q^(t+1)` of `β` on both sides converges to `β` when `q < 1`. -/
theorem e6x_tendsto (a : ℕ → ℝ≥0∞) (β q : ℝ≥0∞) (hq : q < 1) (hβ : β ≠ ⊤)
    (h1 : ∀ t, a t ≤ β + q ^ (t + 1)) (h2 : ∀ t, β ≤ a t + q ^ (t + 1)) :
    Tendsto a atTop (𝓝 β) := by
  have hq0 : Tendsto (fun t : ℕ => q ^ (t + 1)) atTop (𝓝 0) :=
    (ENNReal.tendsto_pow_atTop_nhds_zero_iff.2 hq).comp (tendsto_add_atTop_nat 1)
  have hc : Tendsto (fun _ : ℕ => β) atTop (𝓝 β) := tendsto_const_nhds
  have hup : Tendsto (fun t : ℕ => β + q ^ (t + 1)) atTop (𝓝 β) := by
    simpa using hc.add hq0
  have hlow : Tendsto (fun t : ℕ => β - q ^ (t + 1)) atTop (𝓝 β) := by
    simpa using ENNReal.Tendsto.sub hc hq0 (Or.inl hβ)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow hup
    (fun t => tsub_le_iff_right.2 (h2 t)) h1

/-! ## Stationary policies: the demand sequence from date `0` -/

lemma e6x_piDF {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (n : ℕ) :
    Measurable[π.𝓕 ((n + 1 : ℕ) : ℤ)] (π.D (n : ℤ)) := by
  have h := π.meas_D (n : ℤ)
  rwa [show ((n : ℤ) + 1) = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at h

lemma e6x_piMono {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) :
    Monotone (fun n : ℕ => π.𝓕 (n : ℤ)) :=
  fun a b hab => π.𝓕.mono (by exact_mod_cast hab)

/-- The demands of a stationary policy from date `0` on form an i.i.d. sequence with law `μ`. -/
theorem e6x_pi_law {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} (π : StationaryPolicy μ m) :
    π.P.map (fun ω (i : ℕ) => π.D (i : ℤ) ω) = Measure.infinitePi (fun _ : ℕ => μ) :=
  e6x_law_seq π.P μ (fun n : ℕ => π.𝓕 (n : ℤ)) (e6x_piMono π) (fun n : ℕ => π.D (n : ℤ))
    (e6x_piDF π) (fun _ => π.𝓕.le _) (fun _ => π.indep _) (fun _ => π.law _)

theorem e6x_postOrder_meas (m k : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => postOrder m z.1 z.2 k) := by
  unfold postOrder
  by_cases hk : k = m - 1
  · simp only [if_pos hk]
    exact ((measurable_pi_apply k).comp measurable_fst).add (measurable_const.max
      (measurable_snd.sub (Finset.measurable_sum _
        (fun j _ => (measurable_pi_apply j).comp measurable_fst))))
  · simp only [if_neg hk]
    exact (measurable_pi_apply k).comp measurable_fst

theorem e6x_stockFun_meas (m : ℕ) :
    Measurable (fun z : (ℕ → ℝ) × ℝ => ∑ k ∈ Finset.range m, postOrder m z.1 z.2 k) :=
  Finset.measurable_sum _ (fun k _ => e6x_postOrder_meas m k)

theorem e6x_stock_meas {μ : Measure ℝ} {m : ℕ} (π : StationaryPolicy μ m) (t : ℤ) :
    Measurable[π.𝓕 t] (π.stock t) :=
  (e6x_stockFun_meas m).comp ((π.meas_x t).prodMk (π.meas_y t))

/-! ## The two new claims -/

/-- The cycle quantity `R(s)` depends only on the demands from date `0` on, which are
independent of `𝓕 0`, while `Y_0` is `𝓕 0`-measurable. -/
theorem e6x_indep {μ : Measure ℝ} [IsProbabilityMeasure μ] {m : ℕ} (hm : 1 ≤ m)
    (π : StationaryPolicy μ m) (z s : ℝ) :
    IndepFun (fun ω => reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) z 0)
        (fun k : ℕ => π.D k ω) s) (π.stock 0) π.P := by
  have hfut := e6x_indep_future π.P (fun n : ℕ => π.𝓕 (n : ℤ)) (e6x_piMono π)
    (fun n : ℕ => π.D (n : ℤ)) (e6x_piDF π) (fun n => π.𝓕.le _) (fun n => π.indep _)
  have hX : Measurable[MeasurableSpace.comap (fun ω (i : ℕ) => π.D (i : ℤ) ω)
      MeasurableSpace.pi] (fun ω (i : ℕ) => π.D (i : ℤ) ω) := Measurable.of_comap_le le_rfl
  have hR : Measurable[MeasurableSpace.comap (fun ω (i : ℕ) => π.D (i : ℤ) ω)
      MeasurableSpace.pi] (fun ω => e6x_Rc m z s (fun k : ℕ => π.D k ω)) :=
    (e6x_Rc_meas m hm z s).comp hX
  have hY0 : Measurable[π.𝓕 ((0 : ℕ) : ℤ)] (π.stock 0) := e6x_stock_meas π 0
  rw [IndepFun_iff_Indep]
  exact indep_of_indep_of_le_left (indep_of_indep_of_le_right hfut hY0.comap_le) hR.comap_le

/-- The probability that the expiry on date `t` lies in `B` tends to the probability that the
cycle quantity `R(s)` lies in `B`. -/
theorem e6x_limit {μ : Measure ℝ} [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    {m : ℕ} (hm : 1 ≤ m) (π : StationaryPolicy μ m) (z s : ℝ) (hq : μ (Set.Iio z) < 1)
    (hs : 0 ≤ s) (hsz : s ≤ z) (S : DemandEnv μ) (B : Set ℝ) (hB : MeasurableSet B) :
    Tendsto (fun t : ℕ => S.P {ω | expiry m (fun k => S.D k ω) (fun _ => s) t ∈ B}) atTop
      (𝓝 (π.P {ω | reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) z 0)
        (fun k : ℕ => π.D k ω) s ∈ B})) := by
  have hset : MeasurableSet {x : ℕ → ℝ | e6x_Rc m z s x ∈ B} := e6x_Rc_meas m hm z s hB
  have hXS : Measurable (fun ω (i : ℕ) => S.D i ω) :=
    measurable_pi_lambda _ (fun i => e6x_D_meas S i)
  have hXπ : Measurable (fun ω (i : ℕ) => π.D (i : ℤ) ω) :=
    measurable_pi_lambda _ (fun i => (π.meas_D _).mono (π.𝓕.le _) le_rfl)
  have hlawS : S.P.map (fun ω (i : ℕ) => S.D i ω) = Measure.infinitePi (fun _ : ℕ => μ) :=
    e6x_law_seq S.P μ (fun n => S.𝓕 n) (fun a b hab => S.𝓕.mono hab) S.D S.meas
      (fun n => S.𝓕.le n) S.indep S.law
  have hβ : π.P {ω | reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) z 0)
      (fun k : ℕ => π.D k ω) s ∈ B} = S.P {ω | e6x_Rc m z s (fun k => S.D k ω) ∈ B} := by
    have e1 : π.P {ω | reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) z 0)
        (fun k : ℕ => π.D k ω) s ∈ B} =
        (π.P.map (fun ω (i : ℕ) => π.D (i : ℤ) ω)) {x | e6x_Rc m z s x ∈ B} := by
      rw [Measure.map_apply hXπ hset]; rfl
    have e2 : S.P {ω | e6x_Rc m z s (fun k => S.D k ω) ∈ B} =
        (S.P.map (fun ω (i : ℕ) => S.D i ω)) {x | e6x_Rc m z s x ∈ B} := by
      rw [Measure.map_apply hXS hset]; rfl
    rw [e1, e2, e6x_pi_law π, hlawS]
  rw [hβ]
  refine e6x_tendsto _ _ (μ (Set.Iio z)) hq (measure_ne_top _ _) (fun t => ?_) (fun t => ?_)
  · rw [e6x_Pexp hμ S m hm s hs t B hB]; exact (e6x_Pblock hμ S m hm z s hsz (t + 1) B).1
  · rw [e6x_Pexp hμ S m hm s hs t B hB]; exact (e6x_Pblock hμ S m hm z s hsz (t + 1) B).2

/-! ## Main result -/

theorem solution (μ : Measure ℝ) [IsProbabilityMeasure μ] (hμ : μ (Set.Iio 0) = 0)
    (hint : Integrable id μ) (m : ℕ) (hm : 1 ≤ m) (h p : ℝ) (hh : 0 < h) (hp : 0 < p)
    (π : StationaryPolicy μ m)
    (hY : ∀ t ω, 0 ≤ π.stock t ω ∧ π.stock t ω ≤ nvTarget μ h p)
    (s : ℝ) (hs : 0 ≤ s) (hsz : s ≤ nvTarget μ h p) :
    ∫ ω, max 0 (reversedFirstExpiry m (clearingLength (fun k : ℕ => π.D k ω) (nvTarget μ h p) 0)
        (fun k : ℕ => π.D k ω) s - max 0 (s - π.stock 0 ω)) ∂π.P ≤ π.meanExpiry ∧
    IndepFun (fun ω => reversedFirstExpiry m
        (clearingLength (fun k : ℕ => π.D k ω) (nvTarget μ h p) 0) (fun k : ℕ => π.D k ω) s)
      (π.stock 0) π.P ∧
    ∀ (S : DemandEnv μ) (B : Set ℝ), MeasurableSet B →
      Tendsto (fun t : ℕ => S.P {ω | expiry m (fun k => S.D k ω) (fun _ => s) t ∈ B}) atTop
        (𝓝 (π.P {ω | reversedFirstExpiry m
          (clearingLength (fun k : ℕ => π.D k ω) (nvTarget μ h p) 0) (fun k : ℕ => π.D k ω) s ∈ B})) := by
  -- `μ(D < z*) < 1`
  have hq : μ (Set.Iio (nvTarget μ h p)) < 1 := by
    have h1 := e6_Iio_le μ hμ h p hh hp
    have h2 : p / (p + h) < 1 := (div_lt_one (by linarith)).2 (by linarith)
    have h3 : (μ (Set.Iio (nvTarget μ h p))).toReal < 1 := lt_of_le_of_lt h1 h2
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.lt_ofReal_iff_toReal_lt (measure_ne_top _ _)).2 h3
  exact ⟨e6x_part1 μ hμ hint m hm h p hh hp π hY s hs hsz, e6x_indep hm π _ s,
    fun S B hB => e6x_limit hμ hm π _ s hq hs hsz S B hB⟩
