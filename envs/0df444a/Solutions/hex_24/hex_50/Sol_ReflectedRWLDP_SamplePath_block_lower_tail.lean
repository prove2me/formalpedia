-- Prove2me | solution 1 for ReflectedRWLDP.SamplePath.block_lower_tail
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T16:21:39.298681+00:00
-- url     : https://prove2.me/submissions/ac678377-3fbe-4e49-a52e-2ec5be7d2d41

import Mathlib
import Definitions.hex_d3.hex_5b.Def_BellWilliams2001_ThresholdPolicy_LargeDeviation
import Definitions.hex_8f.hex_cc.Def_MFGLimit_LDP_LDP
import Definitions.hex_21.hex_1a.Def_ReflectedRWLDP_SamplePath_PathSpace
import Definitions.hex_d1.hex_c6.Def_ReflectedRWLDP_SamplePath_LDP
import Definitions.hex_90.hex_0c.Def_ReflectedRWLDP_SamplePath_Model
import Definitions.hex_fd.hex_1c.Def_ReflectedRWLDP_SamplePath_RateFunction

open MeasureTheory Filter Topology Set
open scoped ENNReal


section Sec_Renewal

open Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable (x : ℕ → ℝ)

lemma retTime_succ_le_iff (j k : ℕ) :
    retTime x (j + 1) ≤ (k : ℕ∞) ↔ ∃ m : ℕ, m ≤ k ∧ retTime x j < (m : ℕ∞) ∧ x m = 0 := by
  have hk : (k : ℕ∞) ≠ ⊤ := ENat.coe_ne_top k
  rw [← ENat.lt_add_one_iff hk]
  show (⨅ (m : ℕ) (_ : retTime x j < (m : ℕ∞)) (_ : x m = 0), (m : ℕ∞)) < (k : ℕ∞) + 1 ↔ _
  simp only [iInf_lt_iff]
  constructor
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, ?_, h1, h2⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast h3
    exact_mod_cast Nat.lt_succ_iff.mp (by exact_mod_cast this)
  · rintro ⟨m, h1, h2, h3⟩
    refine ⟨m, h2, h3, ?_⟩
    have : (m : ℕ∞) < ((k + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_of_le h1
    exact_mod_cast this

lemma retTime_succ_le_of_zero {j m : ℕ} (hjm : retTime x j < (m : ℕ∞)) (hm : x m = 0) :
    retTime x (j + 1) ≤ (m : ℕ∞) :=
  (retTime_succ_le_iff x j m).mpr ⟨m, le_rfl, hjm, hm⟩

lemma le_of_retTime_le : ∀ (j k : ℕ), retTime x j ≤ (k : ℕ∞) → j ≤ k
  | 0, _, _ => Nat.zero_le _
  | j + 1, k, h => by
    obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
    have hm1 : 1 ≤ m := by
      rcases Nat.eq_zero_or_pos m with h0 | h0
      · subst h0; simp at hjm
      · exact h0
    have hj : retTime x j ≤ ((m - 1 : ℕ) : ℕ∞) := by
      have : retTime x j < ((m - 1 + 1 : ℕ) : ℕ∞) := by rwa [Nat.sub_add_cancel hm1]
      exact (ENat.lt_add_one_iff (ENat.coe_ne_top _)).mp (by exact_mod_cast this)
    have := le_of_retTime_le j (m - 1) hj
    omega

lemma retTime_lt_of_succ_le {j k : ℕ} (h : retTime x (j + 1) ≤ (k : ℕ∞)) :
    retTime x j < (k : ℕ∞) := by
  obtain ⟨m, hmk, hjm, -⟩ := (retTime_succ_le_iff x j k).mp h
  exact lt_of_lt_of_le hjm (by exact_mod_cast hmk)

lemma Nset_bdd (k : ℕ) : BddAbove {j : ℕ | retTime x j ≤ (k : ℕ∞)} :=
  ⟨k, fun j hj => le_of_retTime_le x j k hj⟩

lemma Ncount_mem (k : ℕ) : retTime x (NcountNat x k) ≤ (k : ℕ∞) :=
  Nat.sSup_mem ⟨0, by simp [retTime]⟩ (Nset_bdd x k)

lemma Ncount_succ_not (k : ℕ) : ¬ retTime x (NcountNat x k + 1) ≤ (k : ℕ∞) := by
  intro h
  have := le_csSup (Nset_bdd x k) h
  unfold NcountNat at this
  omega

/-- The last return time up to `k`, as a natural number. -/
noncomputable def lastZero (k : ℕ) : ℕ := (retTime x (NcountNat x k)).toNat

lemma retTime_N_eq (k : ℕ) : retTime x (NcountNat x k) = (lastZero x k : ℕ∞) := by
  unfold lastZero
  rw [ENat.coe_toNat]
  exact ne_top_of_le_ne_top (ENat.coe_ne_top k) (Ncount_mem x k)

lemma lastZero_le (k : ℕ) : lastZero x k ≤ k := by
  have := Ncount_mem x k
  rw [retTime_N_eq] at this
  exact_mod_cast this

/-- A finite return time is a zero of the path (or `0`). -/
lemma zero_of_retTime (hx0 : x 0 = 0) : ∀ (j r : ℕ), retTime x j = (r : ℕ∞) → x r = 0
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    rw [this, hx0]
  | j + 1, r, h => by
    obtain ⟨m, hmr, hjm, hm⟩ := (retTime_succ_le_iff x j r).mp (le_of_eq h)
    have h2 := retTime_succ_le_of_zero x hjm hm
    rw [h] at h2
    have : r = m := le_antisymm (by exact_mod_cast h2) hmr
    rw [this]; exact hm

lemma lastZero_zero (hx0 : x 0 = 0) (k : ℕ) : x (lastZero x k) = 0 :=
  zero_of_retTime x hx0 _ _ (retTime_N_eq x k)

lemma no_zero_after_lastZero (k : ℕ) {m : ℕ} (h1 : lastZero x k < m) (h2 : m ≤ k) : x m ≠ 0 := by
  intro hm
  apply Ncount_succ_not x k
  have := retTime_succ_le_of_zero x (j := NcountNat x k) (m := m)
    (by rw [retTime_N_eq]; exact_mod_cast h1) hm
  exact le_trans this (by exact_mod_cast h2)

lemma lastZero_eq_of_zero (hx0 : x 0 = 0) {k : ℕ} (hk : x k = 0) : lastZero x k = k := by
  rcases lt_or_eq_of_le (lastZero_le x k) with h | h
  · exact absurd hk (no_zero_after_lastZero x k h le_rfl)
  · exact h

lemma lastZero_mono (hx0 : x 0 = 0) {k k' : ℕ} (hkk : k ≤ k') : lastZero x k ≤ lastZero x k' := by
  by_contra hc
  push Not at hc
  exact no_zero_after_lastZero x k' hc (le_trans (lastZero_le x k) hkk) (lastZero_zero x hx0 k)

/-- Sum of the busy-period areas up to the `J`-th return. -/
lemma sum_W_eq (p : ℝ) : ∀ (J r : ℕ), retTime x J = (r : ℕ∞) →
    ∑ j ∈ Finset.Icc 1 J, W x p j = ∑ i ∈ Finset.Icc 1 r, ENNReal.ofReal (x i ^ p)
  | 0, r, h => by
    have : r = 0 := by simp [retTime] at h; exact_mod_cast h.symm
    subst this; simp
  | J + 1, r, h => by
    have hlt := retTime_lt_of_succ_le x (le_of_eq h)
    obtain ⟨r0, hr0⟩ : ∃ r0 : ℕ, retTime x J = (r0 : ℕ∞) :=
      ⟨(retTime x J).toNat, (ENat.coe_toNat (ne_top_of_lt hlt)).symm⟩
    have hr0r : r0 < r := by rw [hr0] at hlt; exact_mod_cast hlt
    rw [Finset.sum_Icc_succ_top (by omega), sum_W_eq p J r0 hr0]
    have hW : W x p (J + 1) = ∑ i ∈ Finset.Ioc r0 r, ENNReal.ofReal (x i ^ p) := by
      unfold W
      rw [show J + 1 - 1 = J by omega, hr0, h]
      rw [tsum_eq_sum (s := Finset.Ioc r0 r)]
      · apply Finset.sum_congr rfl
        intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_mem]
        simp only [mem_setOf_eq]
        exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
      · intro i hi
        rw [Finset.mem_Ioc] at hi
        rw [indicator_of_notMem]
        simp only [mem_setOf_eq, not_and]
        intro h1 h2
        exact hi ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩
    rw [hW]
    have : Finset.Icc 1 r = Finset.Icc 1 r0 ∪ Finset.Ioc r0 r := by
      ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
    omega

lemma sum_W_N (p : ℝ) (k : ℕ) :
    ∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), ENNReal.ofReal (x i ^ p) :=
  sum_W_eq x p _ _ (retTime_N_eq x k)

lemma sum_W_N_toReal (p : ℝ) (hx : ∀ i, 0 ≤ x i) (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal =
      ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
  rw [sum_W_N, ENNReal.toReal_sum (fun i _ => ENNReal.ofReal_ne_top)]
  exact Finset.sum_congr rfl fun i _ => ENNReal.toReal_ofReal (Real.rpow_nonneg (hx i) p)

lemma V_eq (p : ℝ) (n : ℕ) :
    V x p n = ∑ i ∈ Finset.Ioc (lastZero x n) n, x i ^ p := by
  classical
  unfold V
  apply Finset.sum_congr
  · ext i
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc, retTime_N_eq x n, Nat.cast_lt]
    omega
  · intro _ _; rfl

end ReflectedRWLDP.SamplePath

end Sec_Renewal

section Sec_RegenA

open Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### The Lindley chain of a deterministic sequence, zero counts, and return times -/

/-- The reflected walk from `0` driven by a deterministic increment sequence. -/
noncomputable def lch (u : ℕ → ℝ) : ℕ → ℝ
  | 0 => 0
  | k + 1 => max (lch u k + u k) 0

lemma chain_eq_lch {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) : chain U ω = lch (fun i => U i ω) := by
  funext k
  induction k with
  | zero => rfl
  | succ k ih =>
    show max (lindley 0 U k ω + U k ω) 0 = max (lch (fun i => U i ω) k + U k ω) 0
    rw [← ih]; rfl

/-- Number of zeros of `x` at the times `1, …, n`. -/
noncomputable def zc (x : ℕ → ℝ) (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range n, if x (k + 1) = 0 then 1 else 0

lemma zc_zero (x : ℕ → ℝ) : zc x 0 = 0 := rfl

lemma zc_succ (x : ℕ → ℝ) (n : ℕ) : zc x (n + 1) = zc x n + if x (n + 1) = 0 then 1 else 0 := by
  unfold zc; rw [Finset.sum_range_succ]

lemma zc_mono (x : ℕ → ℝ) {a b : ℕ} (hab : a ≤ b) : zc x a ≤ zc x b := by
  induction b with
  | zero => rw [Nat.le_zero.mp hab]
  | succ b ih =>
    rcases Nat.lt_or_ge a (b + 1) with h | h
    · rw [zc_succ]; exact le_trans (ih (Nat.lt_succ_iff.mp h)) (Nat.le_add_right _ _)
    · rw [le_antisymm hab h]

lemma zc_succ_le (x : ℕ → ℝ) (n : ℕ) : zc x (n + 1) ≤ zc x n + 1 := by
  rw [zc_succ]; split_ifs <;> omega

/-- `T_j ≤ n` iff at least `j` zeros occur in `1, …, n`. -/
lemma retTime_le_iff (x : ℕ → ℝ) : ∀ (j n : ℕ), retTime x j ≤ (n : ℕ∞) ↔ j ≤ zc x n := by
  intro j
  induction j with
  | zero => intro n; simp [retTime]
  | succ j ih =>
    intro n
    rw [retTime_succ_le_iff]
    constructor
    · rintro ⟨m, hmn, hlt, hm0⟩
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := by
        rcases m with _ | m'
        · exact absurd hlt (by simp)
        · exact ⟨m', rfl⟩
      have h1 : retTime x j ≤ (m' : ℕ∞) := by
        have : retTime x j < ((m' + 1 : ℕ) : ℕ∞) := hlt
        rw [Nat.cast_add, Nat.cast_one] at this
        exact Order.le_of_lt_add_one this
      have h2 := (ih m').mp h1
      have h3 : zc x (m' + 1) = zc x m' + 1 := by rw [zc_succ, if_pos hm0]
      have h4 := zc_mono x hmn
      omega
    · intro hle
      have hex : ∃ m, j + 1 ≤ zc x m := ⟨n, hle⟩
      set m := Nat.find hex
      have hm : j + 1 ≤ zc x m := Nat.find_spec hex
      have hmn : m ≤ n := Nat.find_min' hex hle
      obtain ⟨m', hm'⟩ : ∃ m', m = m' + 1 := by
        rcases hm0 : m with _ | m'
        · rw [hm0, zc_zero] at hm; omega
        · exact ⟨m', rfl⟩
      have hlt : ¬ j + 1 ≤ zc x m' := Nat.find_min hex (by omega)
      rw [hm', zc_succ] at hm
      have hz : x (m' + 1) = 0 := by
        by_contra hc; rw [if_neg hc] at hm; omega
      refine ⟨m' + 1, by omega, ?_, hz⟩
      have : retTime x j ≤ (m' : ℕ∞) := (ih m').mpr (by rw [if_pos hz] at hm; omega)
      calc retTime x j ≤ (m' : ℕ∞) := this
        _ < ((m' + 1 : ℕ) : ℕ∞) := by exact_mod_cast Nat.lt_succ_self m'

/-- Two elements of `ℕ∞` with the same lower sets of naturals are equal. -/
lemma enat_eq_of_le_iff {a b : ℕ∞} (h : ∀ n : ℕ, a ≤ (n : ℕ∞) ↔ b ≤ (n : ℕ∞)) : a = b := by
  induction a using ENat.recTopCoe with
  | top =>
    induction b using ENat.recTopCoe with
    | top => rfl
    | coe b => exact absurd ((h b).mpr le_rfl) (by simp)
  | coe a =>
    have h1 := (h a).mp le_rfl
    induction b using ENat.recTopCoe with
    | top => simp at h1
    | coe b =>
      have h2 := (h b).mpr le_rfl
      exact_mod_cast le_antisymm (by exact_mod_cast h2) (by exact_mod_cast h1)

lemma retTime_mono (x : ℕ → ℝ) {i j : ℕ} (hij : i ≤ j) : retTime x i ≤ retTime x j := by
  induction h : retTime x j using ENat.recTopCoe with
  | top => exact le_top
  | coe n =>
    have := (retTime_le_iff x j n).mp (le_of_eq h)
    exact (retTime_le_iff x i n).mpr (le_trans hij this)

/-! ### Agreement: the first cycles depend only on the path up to their end -/

lemma lch_agree {u u' : ℕ → ℝ} {m : ℕ} (h : ∀ i < m, u i = u' i) : ∀ i ≤ m, lch u i = lch u' i := by
  intro i hi
  induction i with
  | zero => rfl
  | succ i ih =>
    show max (lch u i + u i) 0 = max (lch u' i + u' i) 0
    rw [ih (by omega), h i (by omega)]

lemma zc_agree {x x' : ℕ → ℝ} {m : ℕ} (h : ∀ i ≤ m, x i = x' i) : ∀ n ≤ m, zc x n = zc x' n := by
  intro n hn
  unfold zc
  refine Finset.sum_congr rfl fun k hk => ?_
  rw [h (k + 1) (by simp at hk; omega)]

lemma retTime_agree {x x' : ℕ → ℝ} {m J : ℕ} (h : ∀ i ≤ m, x i = x' i)
    (hJ : retTime x J ≤ (m : ℕ∞)) : ∀ j ≤ J, retTime x' j = retTime x j := by
  intro j hj
  have hJz := (retTime_le_iff x J m).mp hJ
  apply enat_eq_of_le_iff
  intro n
  rw [retTime_le_iff, retTime_le_iff]
  rcases le_total n m with hn | hn
  · rw [zc_agree h n hn]
  · have e1 := zc_mono x hn
    have e2 := zc_mono x' hn
    rw [← zc_agree h m le_rfl] at e2
    constructor <;> intro _ <;> omega

lemma W_agree {x x' : ℕ → ℝ} {m J : ℕ} (h : ∀ i ≤ m, x i = x' i)
    (hJ : retTime x J ≤ (m : ℕ∞)) (p : ℝ) : ∀ j ≤ J, W x' p j = W x p j := by
  intro j hj
  unfold W
  rw [retTime_agree h hJ j hj, retTime_agree h hJ (j - 1) (by omega)]
  refine tsum_congr fun i => ?_
  simp only [Set.indicator_apply, mem_setOf_eq]
  split_ifs with hi
  · have : (i : ℕ∞) ≤ (m : ℕ∞) := le_trans hi.2 (le_trans (retTime_mono x hj) hJ)
    rw [h i (by exact_mod_cast this)]
  · rfl

/-! ### Shifting at a zero -/

lemma lch_shift {u : ℕ → ℝ} {m : ℕ} (hm : lch u m = 0) :
    ∀ j, lch u (m + j) = lch (fun i => u (m + i)) j := by
  intro j
  induction j with
  | zero => rw [add_zero]; exact hm
  | succ j ih =>
    show max (lch u (m + j) + u (m + j)) 0 = max (lch (fun i => u (m + i)) j + u (m + j)) 0
    rw [ih]

lemma zc_shift {x y : ℕ → ℝ} {m : ℕ} (h : ∀ j, x (m + j) = y j) :
    ∀ n, zc x (m + n) = zc x m + zc y n := by
  intro n
  induction n with
  | zero => simp [zc_zero]
  | succ n ih =>
    rw [← add_assoc, zc_succ, ih, zc_succ, show m + n + 1 = m + (n + 1) by ring, h (n + 1)]
    ring

lemma zc_retTime {x : ℕ → ℝ} {J m : ℕ} (hJ : retTime x J = (m : ℕ∞)) : zc x m = J := by
  have h1 := (retTime_le_iff x J m).mp (le_of_eq hJ)
  by_contra hne
  have h2 : J + 1 ≤ zc x m := by omega
  have h3 := (retTime_le_iff x (J + 1) m).mpr h2
  have h4 := retTime_lt_of_succ_le x h3
  rw [hJ] at h4
  exact lt_irrefl _ h4

lemma retTime_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) : ∀ i, retTime x (J + i) = (m : ℕ∞) + retTime y i := by
  intro i
  have hzm := zc_retTime hJ
  apply enat_eq_of_le_iff
  intro n
  rw [retTime_le_iff]
  rcases le_or_gt m n with hn | hn
  · obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [zc_shift h n', hzm, Nat.cast_add,
      ENat.add_le_add_iff_left (ENat.natCast_ne_top m), retTime_le_iff]
    omega
  · constructor
    · intro hle
      exfalso
      have : J ≤ zc x n := by omega
      have h5 := (retTime_le_iff x J n).mpr this
      rw [hJ] at h5
      exact absurd (by exact_mod_cast h5 : m ≤ n) (not_le.mpr hn)
    · intro hle
      exfalso
      have : (m : ℕ∞) ≤ (n : ℕ∞) := le_trans le_self_add hle
      exact absurd (by exact_mod_cast this : m ≤ n) (not_le.mpr hn)

lemma W_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) (p : ℝ) {i : ℕ} (hi : 1 ≤ i) : W x p (J + i) = W y p i := by
  unfold W
  have e1 : J + i - 1 = J + (i - 1) := by omega
  rw [e1, retTime_shift h hJ, retTime_shift h hJ]
  set f : ℕ → ℝ≥0∞ := fun k => indicator {k : ℕ | (m : ℕ∞) + retTime y (i - 1) < (k : ℕ∞) ∧
      (k : ℕ∞) ≤ (m : ℕ∞) + retTime y i} (fun k : ℕ => ENNReal.ofReal (x k ^ p)) k
  have hsplit := (ENNReal.summable (f := fun n => f (n + m))).sum_add_tsum_nat_add'
  rw [← hsplit]
  have hzero : ∑ k ∈ Finset.range m, f k = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    simp only [f]
    apply indicator_of_notMem
    rintro ⟨h1, _⟩
    have : (k : ℕ∞) < (m : ℕ∞) := by exact_mod_cast Finset.mem_range.mp hk
    exact absurd (lt_of_le_of_lt le_self_add h1) (not_lt.mpr this.le)
  rw [hzero, zero_add]
  refine tsum_congr fun k => ?_
  simp only [f]
  have hc : ((k + m : ℕ) : ℕ∞) = (m : ℕ∞) + (k : ℕ∞) := by push_cast; ring
  by_cases hk : retTime y (i - 1) < (k : ℕ∞) ∧ (k : ℕ∞) ≤ retTime y i
  · rw [indicator_of_mem (s := {k : ℕ | retTime y (i - 1) < (k : ℕ∞) ∧ (k : ℕ∞) ≤ retTime y i}) hk,
      indicator_of_mem]
    · rw [show k + m = m + k by ring, h k]
    · simp only [mem_setOf_eq, hc]
      exact ⟨(ENat.add_lt_add_iff_left (ENat.natCast_ne_top m)).mpr hk.1,
        (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mpr hk.2⟩
  · rw [indicator_of_notMem (s := {k : ℕ | retTime y (i - 1) < (k : ℕ∞) ∧ (k : ℕ∞) ≤ retTime y i}) hk,
      indicator_of_notMem]
    simp only [mem_setOf_eq, hc]
    intro hc2
    apply hk
    exact ⟨(ENat.add_lt_add_iff_left (ENat.natCast_ne_top m)).mp hc2.1,
      (ENat.add_le_add_iff_left (ENat.natCast_ne_top m)).mp hc2.2⟩

lemma blocksum_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) (p : ℝ) (L : ℕ) :
    ∑ j ∈ Finset.Ioc J (J + L), W x p j = ∑ j ∈ Finset.Ioc 0 L, W y p j := by
  have hI : Finset.Ioc J (J + L) = (Finset.Ioc 0 L).map (addLeftEmbedding J) := by
    rw [Finset.map_add_left_Ioc, add_zero]
  rw [hI, Finset.sum_map]
  refine Finset.sum_congr rfl fun j hj => ?_
  exact W_shift h hJ p (Finset.mem_Ioc.mp hj).1

end ReflectedRWLDP.SamplePath

end Sec_RegenA

section Sec_RegenB

open MeasureTheory Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Measurability of the cycle functionals on the sequence space -/

lemma measurable_lch (k : ℕ) : Measurable (fun u : ℕ → ℝ => lch u k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    show Measurable (fun u : ℕ → ℝ => max (lch u k + u k) 0)
    exact (ih.add (measurable_pi_apply k)).max measurable_const

lemma measurable_zc (n : ℕ) : Measurable (fun u : ℕ → ℝ => zc (lch u) n) := by
  apply measurable_to_countable'
  intro v
  unfold zc
  have : ∀ k, Measurable (fun u : ℕ → ℝ => if lch u (k + 1) = 0 then (1 : ℕ) else 0) := fun k =>
    Measurable.ite (measurableSet_eq_fun (measurable_lch (k + 1)) measurable_const)
      measurable_const measurable_const
  exact (Finset.measurable_sum (Finset.range n) fun k _ => this k) (MeasurableSet.of_discrete)

lemma measurableSet_retTime_le (j n : ℕ) :
    MeasurableSet {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)} := by
  have : {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)} =
      (fun u => zc (lch u) n) ⁻¹' Ici j := by
    ext u; simp [retTime_le_iff]
  rw [this]
  exact measurable_zc n MeasurableSet.of_discrete

lemma measurable_retTime (j : ℕ) : Measurable (fun u : ℕ → ℝ => retTime (lch u) j) := by
  apply measurable_to_countable'
  intro v
  induction v using ENat.recTopCoe with
  | top =>
    have : (fun u : ℕ → ℝ => retTime (lch u) j) ⁻¹' {⊤} =
        ⋂ n : ℕ, {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)}ᶜ := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_iInter, mem_compl_iff, mem_setOf_eq]
      constructor
      · intro hu n hn; rw [hu] at hn; simp at hn
      · intro hu
        induction hv : retTime (lch u) j using ENat.recTopCoe with
        | top => rfl
        | coe a => exact absurd (le_of_eq hv) (hu a)
    rw [this]
    exact MeasurableSet.iInter fun n => (measurableSet_retTime_le j n).compl
  | coe n =>
    have : (fun u : ℕ → ℝ => retTime (lch u) j) ⁻¹' {(n : ℕ∞)} =
        {u : ℕ → ℝ | retTime (lch u) j ≤ (n : ℕ∞)} ∩
          ⋂ k ∈ Finset.range n, {u : ℕ → ℝ | retTime (lch u) j ≤ (k : ℕ∞)}ᶜ := by
      ext u
      simp only [mem_preimage, mem_singleton_iff, mem_inter_iff, mem_iInter, mem_compl_iff,
        mem_setOf_eq, Finset.mem_range]
      constructor
      · intro hu
        refine ⟨le_of_eq hu, fun k hk hle => ?_⟩
        rw [hu] at hle
        exact absurd (by exact_mod_cast hle : n ≤ k) (not_le.mpr hk)
      · rintro ⟨h1, h2⟩
        obtain ⟨a, ha, han⟩ := ENat.le_natCast_iff.mp h1
        rcases lt_or_eq_of_le han with hlt | heq
        · exact absurd (le_of_eq ha) (h2 a hlt)
        · rw [ha, heq]
    rw [this]
    exact (measurableSet_retTime_le j n).inter
      (Finset.measurableSet_biInter _ fun k _ => (measurableSet_retTime_le j k).compl)

lemma measurable_W (p : ℝ) (j : ℕ) : Measurable (fun u : ℕ → ℝ => W (lch u) p j) := by
  unfold W
  refine Measurable.ennreal_tsum fun i => ?_
  simp only [Set.indicator_apply, mem_setOf_eq]
  have hs : MeasurableSet {u : ℕ → ℝ | retTime (lch u) (j - 1) < (i : ℕ∞) ∧
      (i : ℕ∞) ≤ retTime (lch u) j} :=
    (measurable_retTime (j - 1) (MeasurableSet.of_discrete (s := Iio (i : ℕ∞)))).inter
      (measurable_retTime j (MeasurableSet.of_discrete (s := Ici (i : ℕ∞))))
  exact Measurable.ite hs ((measurable_lch i).pow_const p).ennreal_ofReal measurable_const

lemma measurable_blocksum (p : ℝ) (a b : ℕ) :
    Measurable (fun u : ℕ → ℝ => ∑ j ∈ Finset.Ioc a b, W (lch u) p j) :=
  Finset.measurable_sum _ fun j _ => measurable_W p j

end ReflectedRWLDP.SamplePath

end Sec_RegenB

section Sec_ChainProb

open MeasureTheory ProbabilityTheory Filter Topology Set Real
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma integrable_exp_of_expMoment {P : Measure Ω} {V : Ω → ℝ} (hV : Measurable V) {θ : ℝ}
    (h : expMoment P V θ < ⊤) : Integrable (fun ω => Real.exp (θ * V ω)) P := by
  refine ⟨(measurable_exp.comp (hV.const_mul θ)).aestronglyMeasurable, ?_⟩
  unfold HasFiniteIntegral
  have : ∀ ω, ‖Real.exp (θ * V ω)‖ₑ = ENNReal.ofReal (Real.exp (θ * V ω)) := fun ω =>
    Real.enorm_of_nonneg (Real.exp_pos _).le
  simp_rw [this]
  exact h

/-- Under the standing assumptions there is `θ > 0` with `E e^{θ U} < 1`. -/
lemma exists_mgf_lt_one {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ θ > 0, Integrable (fun ω => Real.exp (θ * U 0 ω)) P ∧ mgf (U 0) P θ < 1 := by
  haveI := h.isProbability
  obtain ⟨hm, hp⟩ := h.assumption_2_1
  -- a positive exponent with finite moment
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : ℝ, 0 < θ0 ∧ expMoment P (U 0) θ0 < ⊤ := by
    unfold thetaPlus at hp
    obtain ⟨θ, hθ⟩ := lt_iSup_iff.mp hp
    obtain ⟨hfin, hθ'⟩ := lt_iSup_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  obtain ⟨θ1, hθ1⟩ : ∃ θ1 : ℝ, θ1 < 0 ∧ expMoment P (U 0) θ1 < ⊤ := by
    unfold thetaMinus at hm
    obtain ⟨θ, hθ⟩ := iInf_lt_iff.mp hm
    obtain ⟨hfin, hθ'⟩ := iInf_lt_iff.mp hθ
    exact ⟨θ, by exact_mod_cast hθ', hfin⟩
  have hU := h.measurable 0
  have hi0 := integrable_exp_of_expMoment hU hθ0.2
  have hi1 := integrable_exp_of_expMoment hU hθ1.2
  have hsub : Icc θ1 θ0 ⊆ integrableExpSet (U 0) P := by
    intro t ht
    exact (convex_integrableExpSet (X := U 0) (μ := P)).segment_subset hi1 hi0
      (by rw [segment_eq_Icc (by linarith [hθ0.1, hθ1.1])]; exact ht)
  have hint : (0:ℝ) ∈ interior (integrableExpSet (U 0) P) :=
    mem_interior.mpr ⟨Ioo θ1 θ0, fun t ht => hsub (Ioo_subset_Icc_self ht), isOpen_Ioo,
      ⟨hθ1.1, hθ0.1⟩⟩
  have hd : HasDerivAt (mgf (U 0) P) (∫ ω, U 0 ω ∂P) 0 := by
    have := hasDerivAt_mgf hint
    simpa using this
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hev : ∀ᶠ θ in 𝓝[>] (0:ℝ), slope (mgf (U 0) P) 0 θ < 0 ∧ θ ∈ Ioo 0 θ0 := by
    refine ((hd.mono_left (nhdsWithin_mono _ (fun x hx => ne_of_gt hx))).eventually
      (gt_mem_nhds h.mean_neg)).and (Ioo_mem_nhdsGT hθ0.1)
  obtain ⟨θ, hs, hθ⟩ := hev.exists
  refine ⟨θ, hθ.1, hsub ⟨by linarith [hθ1.1, hθ.1], hθ.2.le⟩, ?_⟩
  rw [slope_def_field, sub_zero, mgf_zero] at hs
  have := (div_neg_iff.mp hs)
  rcases this with ⟨_, h2⟩ | ⟨h1, _⟩
  · linarith [hθ.1]
  · linarith

/-- Chernoff bound for a block of `m` consecutive increments. -/
lemma exists_rho {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ a m : ℕ,
      P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω} ≤ ENNReal.ofReal (ρ ^ m) := by
  haveI := h.isProbability
  obtain ⟨θ, hθ, hint, hlt⟩ := exists_mgf_lt_one h
  refine ⟨mgf (U 0) P θ, mgf_pos hint, hlt, fun a m => ?_⟩
  set s : Finset ℕ := (Finset.range m).map ⟨(a + ·), add_right_injective a⟩
  have hsum : ∀ ω, ∑ i ∈ Finset.range m, U (a + i) ω = (∑ j ∈ s, U j) ω := by
    intro ω
    simp [s, Finset.sum_apply, Finset.sum_map]
  have hintU : ∀ i, Integrable (fun ω => Real.exp (θ * U i ω)) P := by
    intro i
    have hid := h.identDistrib i
    have hcomp := hid.comp (measurable_exp.comp (measurable_const_mul θ))
    exact (hcomp.integrable_iff).mpr hint
  have hmgf : ∀ i, mgf (U i) P θ = mgf (U 0) P θ := fun i =>
    by rw [mgf_congr_identDistrib (h.identDistrib i)]
  calc P {ω | 0 < ∑ i ∈ Finset.range m, U (a + i) ω}
      ≤ P {ω | 0 ≤ (∑ j ∈ s, U j) ω} := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq] at hω ⊢
        rw [← hsum]; exact hω.le
    _ = ENNReal.ofReal (P.real {ω | 0 ≤ (∑ j ∈ s, U j) ω}) := by
        rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    _ ≤ ENNReal.ofReal (Real.exp (-θ * 0) * mgf (∑ j ∈ s, U j) P θ) := by
        apply ENNReal.ofReal_le_ofReal
        exact measure_ge_le_exp_mul_mgf 0 hθ.le
          (h.indep.integrable_exp_mul_sum h.measurable (fun i _ => hintU i))
    _ = ENNReal.ofReal (mgf (U 0) P θ ^ m) := by
        rw [mul_zero, Real.exp_zero, one_mul, h.indep.mgf_sum h.measurable s]
        simp only [s, Finset.prod_map, hmgf, Finset.prod_const, Finset.card_map, Finset.card_range]

/-- The chain started at `0` is nonnegative. -/
lemma chain_nonneg (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma chain_succ (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) :
    chain U ω (k + 1) = max (chain U ω k + U k ω) 0 := rfl

/-- After a zero, as long as the chain stays positive it equals the partial sums. -/
lemma chain_run (U : ℕ → Ω → ℝ) (ω : Ω) {a : ℕ} (ha : chain U ω a = 0) :
    ∀ m : ℕ, (∀ j, 1 ≤ j → j ≤ m → 0 < chain U ω (a + j)) →
      chain U ω (a + m) = ∑ i ∈ Finset.range m, U (a + i) ω := by
  intro m
  induction m with
  | zero => intro _; simp [ha]
  | succ m ih =>
    intro hpos
    have ih' := ih (fun j h1 h2 => hpos j h1 (by omega))
    have hp := hpos (m + 1) (by omega) le_rfl
    rw [show a + (m + 1) = (a + m) + 1 by ring, chain_succ] at hp ⊢
    rw [Finset.sum_range_succ, ← ih']
    rcases le_total (chain U ω (a + m) + U (a + m) ω) 0 with hle | hle
    · rw [max_eq_right hle] at hp; exact absurd hp (lt_irrefl 0)
    · rw [max_eq_left hle]

end ReflectedRWLDP.SamplePath

end Sec_ChainProb

section Sec_RegenC

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The increment sequence as a random element of `ℕ → ℝ`. -/
def useq (U : ℕ → Ω → ℝ) (ω : Ω) : ℕ → ℝ := fun i => U i ω
/-- The increments before time `m` (padded with zeros). -/
noncomputable def tseq (U : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℕ → ℝ :=
  fun i => if i < m then U i ω else 0
/-- The increments from time `m` on. -/
def sseq (U : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) : ℕ → ℝ := fun i => U (m + i) ω

lemma measurable_useq {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) : Measurable (useq U) :=
  measurable_pi_lambda _ hU

lemma measurable_sseq {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (m : ℕ) :
    Measurable (sseq U m) :=
  measurable_pi_lambda _ fun i => hU (m + i)

lemma measurable_tseq {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (m : ℕ) :
    Measurable (tseq U m) :=
  measurable_pi_lambda _ fun i => by
    by_cases hi : i < m
    · simp only [tseq, if_pos hi]; exact hU i
    · simp only [tseq, if_neg hi]; exact measurable_const

/-- The shifted increment sequence has the same law as the original one. -/
lemma map_sseq_eq {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (m : ℕ) : P.map (sseq U m) = P.map (useq U) := by
  have h1 : P.map (useq U) = Measure.infinitePi fun i => P.map (U i) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map hU).mp hind
  have hind' : iIndepFun (fun i => U (m + i)) P := hind.precomp (add_right_injective m)
  have h2 : P.map (sseq U m) = Measure.infinitePi fun i => P.map (U (m + i)) :=
    (iIndepFun_iff_map_fun_eq_infinitePi_map (fun i => hU (m + i))).mp hind'
  rw [h1, h2]
  congr 1
  funext i
  rw [(hid (m + i)).map_eq, (hid i).map_eq]

lemma prob_sseq {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (m : ℕ) {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P (sseq U m ⁻¹' B) = P (useq U ⁻¹' B) := by
  rw [← Measure.map_apply (measurable_sseq hU m) hB, ← Measure.map_apply (measurable_useq hU) hB,
    map_sseq_eq hU hind hid m]

/-- The increments before `m` are independent of the increments from `m` on. -/
lemma prob_tseq_sseq {P : Measure Ω} {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i))
    (hind : iIndepFun U P) (m : ℕ) {S B : Set (ℕ → ℝ)} (hS : MeasurableSet S)
    (hB : MeasurableSet B) :
    P (tseq U m ⁻¹' S ∩ sseq U m ⁻¹' B) = P (tseq U m ⁻¹' S) * P (sseq U m ⁻¹' B) := by
  set mU : ℕ → MeasurableSpace Ω := fun i => MeasurableSpace.comap (U i) inferInstance
  have hI : iIndep mU P := (iIndepFun_iff_iIndep _ _ _).mp hind
  have hle : ∀ i, mU i ≤ ‹MeasurableSpace Ω› := fun i => (hU i).comap_le
  have hInd := indep_iSup_of_disjoint hle hI (S := Iio m) (T := Ici m)
    (Set.disjoint_left.mpr fun i h1 h2 => absurd (mem_Iio.mp h1) (not_lt.mpr (mem_Ici.mp h2)))
  have ht : Measurable[⨆ i ∈ Iio m, mU i] (tseq U m) := by
    refine @measurable_pi_lambda Ω ℕ (fun _ => ℝ) (⨆ i ∈ Iio m, mU i) _ _ fun i => ?_
    by_cases hi : i < m
    · have : (fun c => tseq U m c i) = U i := by funext c; simp [tseq, hi]
      rw [this]
      exact (comap_measurable (U i)).mono (le_iSup₂ (f := fun i _ => mU i) i hi) le_rfl
    · have : (fun c => tseq U m c i) = fun _ => 0 := by funext c; simp [tseq, hi]
      rw [this]; exact @measurable_const _ _ _ (⨆ i ∈ Iio m, mU i) _
  have hs : Measurable[⨆ i ∈ Ici m, mU i] (sseq U m) := by
    refine @measurable_pi_lambda Ω ℕ (fun _ => ℝ) (⨆ i ∈ Ici m, mU i) _ _ fun i => ?_
    exact (comap_measurable (U (m + i))).mono
      (le_iSup₂ (f := fun i _ => mU i) (m + i) (mem_Ici.mpr (Nat.le_add_right m i))) le_rfl
  exact (Indep_iff _ _ P).mp hInd _ _ (ht hS) (hs hB)

/-- Before time `m` the chain of the truncated sequence equals the chain. -/
lemma lch_tseq (U : ℕ → Ω → ℝ) (m : ℕ) (ω : Ω) :
    ∀ i ≤ m, lch (tseq U m ω) i = lch (useq U ω) i :=
  lch_agree fun i hi => by simp [tseq, useq, hi]

/-- After a zero at time `m`, the chain is the chain of the shifted sequence. -/
lemma lch_sseq (U : ℕ → Ω → ℝ) {m : ℕ} {ω : Ω} (hm : lch (useq U ω) m = 0) :
    ∀ j, lch (useq U ω) (m + j) = lch (sseq U m ω) j :=
  lch_shift hm

/-- **One regeneration step.** Conditionally on the first `J` cycles (an event `G` determined by the
path up to `T_J`), the increments after `T_J` are a fresh copy of the increment sequence. -/
lemma regen_step {P : Measure Ω} [IsProbabilityMeasure P] {U : ℕ → Ω → ℝ}
    (hU : ∀ i, Measurable (U i)) (hind : iIndepFun U P) (hid : ∀ i, IdentDistrib (U i) (U 0) P P)
    (J : ℕ) (G : (ℕ → ℝ) → Prop) (hGm : MeasurableSet {u : ℕ → ℝ | G (lch u)})
    (hG : ∀ (x x' : ℕ → ℝ) (m : ℕ), retTime x J = (m : ℕ∞) → (∀ i ≤ m, x i = x' i) →
      (G x ↔ G x'))
    {B : Set (ℕ → ℝ)} (hB : MeasurableSet B) :
    P {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω)) ∧
        sseq U m ω ∈ B} =
      P {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} * P (useq U ⁻¹' B) := by
  set S : ℕ → Set (ℕ → ℝ) := fun m => {u | retTime (lch u) J = (m : ℕ∞) ∧ G (lch u)}
  have hSm : ∀ m, MeasurableSet (S m) := fun m =>
    (measurable_retTime J (MeasurableSet.of_discrete (s := {(m : ℕ∞)}))).inter hGm
  -- the event `{T_J = m} ∩ G` only depends on the increments before `m`
  have hE : ∀ m : ℕ, {ω | retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω))} =
      tseq U m ⁻¹' S m := by
    intro m
    ext ω
    simp only [mem_setOf_eq, mem_preimage, S]
    have hag := lch_tseq U m ω
    constructor
    · rintro ⟨h1, h2⟩
      have hr := retTime_agree (fun i hi => (hag i hi).symm) (le_of_eq h1) J le_rfl
      refine ⟨hr.trans h1, (hG _ _ m h1 (fun i hi => (hag i hi).symm)).mp h2⟩
    · rintro ⟨h1, h2⟩
      have hr := retTime_agree hag (le_of_eq h1) J le_rfl
      refine ⟨hr.trans h1, (hG _ _ m h1 hag).mp h2⟩
  have hunion : {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω)) ∧
      sseq U m ω ∈ B} = ⋃ m, (tseq U m ⁻¹' S m ∩ sseq U m ⁻¹' B) := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨m, h1, h2, h3⟩
      refine ⟨m, ?_, h3⟩
      have : ω ∈ {ω | retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ G (lch (useq U ω))} := ⟨h1, h2⟩
      rw [hE m] at this; exact this
    · rintro ⟨m, h1, h3⟩
      have : ω ∈ tseq U m ⁻¹' S m := h1
      rw [← hE m] at this
      exact ⟨m, this.1, this.2, h3⟩
  have hunion2 : {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} =
      ⋃ m, tseq U m ⁻¹' S m := by
    ext ω
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨h1, h2⟩
      obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h1
      refine ⟨m, ?_⟩
      rw [← hE m]; exact ⟨hm.symm, h2⟩
    · rintro ⟨m, hm⟩
      rw [← hE m] at hm
      exact ⟨by rw [hm.1]; exact ENat.natCast_ne_top m, hm.2⟩
  have hdisj : Pairwise (Function.onFun Disjoint fun m => tseq U m ⁻¹' S m) := by
    intro a b hab
    rw [Function.onFun, ← hE a, ← hE b]
    refine Set.disjoint_left.mpr fun ω h1 h2 => hab ?_
    have := h1.1.symm.trans h2.1
    exact_mod_cast this
  rw [hunion, hunion2, measure_iUnion, measure_iUnion hdisj, ← ENNReal.tsum_mul_right]
  · refine tsum_congr fun m => ?_
    rw [prob_tseq_sseq hU hind m (hSm m) hB, prob_sseq hU hind hid m hB]
  · exact fun m => (measurable_tseq hU m) (hSm m)
  · intro a b hab
    exact (hdisj hab).mono inter_subset_left inter_subset_left
  · exact fun m => ((measurable_tseq hU m) (hSm m)).inter ((measurable_sseq hU m) hB)

end ReflectedRWLDP.SamplePath

end Sec_RegenC

section Sec_RegenD

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma lch_nonneg (u : ℕ → ℝ) (k : ℕ) : 0 ≤ lch u k := by
  cases k with
  | zero => exact le_rfl
  | succ k => exact le_max_right _ _

lemma lch_zero (u : ℕ → ℝ) : lch u 0 = 0 := rfl

lemma chain_eq_lch_useq (U : ℕ → Ω → ℝ) (ω : Ω) : chain U ω = lch (useq U ω) :=
  chain_eq_lch U ω

lemma measurableSet_retTime_eq_top (J : ℕ) :
    MeasurableSet {u : ℕ → ℝ | retTime (lch u) J = ⊤} :=
  measurable_retTime J (MeasurableSet.of_discrete (s := {⊤}))

/-- The chain returns to `0` almost surely. -/
lemma retTime_one_ne_top_ae {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    P {ω | retTime (lch (useq U ω)) 1 = ⊤} = 0 := by
  haveI := h.isProbability
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
  have hsub : ∀ m : ℕ, {ω | retTime (lch (useq U ω)) 1 = ⊤} ⊆
      {ω | 0 < ∑ i ∈ Finset.range (m + 1), U (0 + i) ω} := by
    intro m ω hω
    simp only [mem_setOf_eq] at hω ⊢
    have hno : ∀ n, zc (lch (useq U ω)) n = 0 := by
      intro n
      by_contra hne
      have := (retTime_le_iff (lch (useq U ω)) 1 n).mpr (by omega)
      rw [hω] at this; simp at this
    have hpos : ∀ j, 1 ≤ j → 0 < chain U ω (0 + j) := by
      intro j hj
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      have h1 := hno (j' + 1)
      rw [zc_succ] at h1
      have hz : lch (useq U ω) (j' + 1) ≠ 0 := by
        intro hz; rw [if_pos hz] at h1; omega
      rw [zero_add, chain_eq_lch_useq]
      exact lt_of_le_of_ne (lch_nonneg _ _) (Ne.symm hz)
    have hrun := chain_run U ω (a := 0) (by rw [chain_eq_lch_useq]; rfl) (m + 1)
      (fun j h1 _ => hpos j h1)
    rw [← hrun]
    exact hpos (m + 1) (by omega)
  have hle : ∀ m : ℕ, P {ω | retTime (lch (useq U ω)) 1 = ⊤} ≤ ENNReal.ofReal (ρ ^ (m + 1)) :=
    fun m => le_trans (measure_mono (hsub m)) (hρ 0 (m + 1))
  have hlim : Tendsto (fun m : ℕ => ENNReal.ofReal (ρ ^ (m + 1))) atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    apply ENNReal.tendsto_ofReal
    exact (tendsto_pow_atTop_nhds_zero_of_lt_one hρ0.le hρ1).comp (tendsto_add_atTop_nat 1)
  exact le_antisymm (ge_of_tendsto' hlim hle) bot_le

/-- All regeneration times are finite almost surely. -/
lemma retTime_ne_top_ae {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∀ J, P {ω | retTime (lch (useq U ω)) J = ⊤} = 0 := by
  haveI := h.isProbability
  have hU := h.measurable
  intro J
  induction J with
  | zero => simp [retTime]
  | succ J ih =>
    set B : Set (ℕ → ℝ) := {u | retTime (lch u) 1 ≠ ⊤}
    have hB : MeasurableSet B := (measurableSet_retTime_eq_top 1).compl
    have hstep := regen_step hU h.indep h.identDistrib J (fun _ => True) MeasurableSet.univ
      (fun _ _ _ _ _ => Iff.rfl) hB
    have hP1 : P (useq U ⁻¹' B) = 1 := by
      have : useq U ⁻¹' B = {ω | retTime (lch (useq U ω)) 1 = ⊤}ᶜ := by ext ω; simp [B]
      have hm1 : MeasurableSet {ω | retTime (lch (useq U ω)) 1 = ⊤} :=
        (measurable_useq hU) (measurableSet_retTime_eq_top 1)
      rw [this, prob_compl_eq_one_sub hm1, retTime_one_ne_top_ae h, tsub_zero]
    have hP2 : P {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ True} = 1 := by
      have : {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ True} =
          {ω | retTime (lch (useq U ω)) J = ⊤}ᶜ := by ext ω; simp
      have hm1 : MeasurableSet {ω | retTime (lch (useq U ω)) J = ⊤} :=
        (measurable_useq hU) (measurableSet_retTime_eq_top J)
      rw [this, prob_compl_eq_one_sub hm1, ih, tsub_zero]
    rw [hP1, hP2, one_mul] at hstep
    have hsub : {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧ True ∧ sseq U m ω ∈ B} ⊆
        {ω | retTime (lch (useq U ω)) (J + 1) = ⊤}ᶜ := by
      rintro ω ⟨m, hm, -, hB'⟩
      simp only [mem_compl_iff, mem_setOf_eq]
      have hz : lch (useq U ω) m = 0 := zero_of_retTime _ (lch_zero _) J m hm
      rw [retTime_shift (lch_sseq U hz) hm 1]
      exact WithTop.add_ne_top.mpr ⟨ENat.natCast_ne_top m, hB'⟩
    have hmeas : MeasurableSet {ω | retTime (lch (useq U ω)) (J + 1) = ⊤} :=
      (measurable_useq hU) (measurableSet_retTime_eq_top (J + 1))
    have h1 : 1 ≤ 1 - P {ω | retTime (lch (useq U ω)) (J + 1) = ⊤} := by
      rw [← prob_compl_eq_one_sub hmeas]; exact le_trans hstep.symm.le (measure_mono hsub)
    by_contra hc
    have hpos : 0 < P {ω | retTime (lch (useq U ω)) (J + 1) = ⊤} := pos_iff_ne_zero.mpr hc
    exact absurd h1 (not_le.mpr (ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hpos.ne'))

/-- **Independence of block sums of cycle areas** (ℕ-indexed form). -/
lemma blocks_indep_nat {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (i : ℕ → ℕ) (hmono : Monotone i) (c : ℕ → ℝ≥0∞) : ∀ K : ℕ,
    P {ω | ∀ l < K, c l ≤ ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W (lch (useq U ω)) p j} =
      ∏ l ∈ Finset.range K,
        P {ω | c l ≤ ∑ j ∈ Finset.Ioc 0 (i (l + 1) - i l), W (lch (useq U ω)) p j} := by
  haveI := h.isProbability
  have hU := h.measurable
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set J := i K
    set L := i (K + 1) - i K
    have hJL : J + L = i (K + 1) := by simp only [J, L]; have := hmono (Nat.le_add_right K 1); omega
    set G : (ℕ → ℝ) → Prop := fun x =>
      ∀ l < K, c l ≤ ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W x p j
    set B : Set (ℕ → ℝ) := {u | c K ≤ ∑ j ∈ Finset.Ioc 0 L, W (lch u) p j}
    have hB : MeasurableSet B := measurableSet_le measurable_const (measurable_blocksum p 0 L)
    have hGm : MeasurableSet {u : ℕ → ℝ | G (lch u)} := by
      simp only [G, setOf_forall]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        measurableSet_le measurable_const (measurable_blocksum p _ _)
    have hG : ∀ (x x' : ℕ → ℝ) (m : ℕ), retTime x J = (m : ℕ∞) → (∀ i ≤ m, x i = x' i) →
        (G x ↔ G x') := by
      intro x x' m hm hag
      have hW := W_agree hag (le_of_eq hm) p
      simp only [G]
      refine forall₂_congr fun l hl => ?_
      have hsum : ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W x p j =
          ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W x' p j :=
        Finset.sum_congr rfl fun j hj =>
          (hW j (le_trans (Finset.mem_Ioc.mp hj).2 (hmono (by omega)))).symm
      rw [hsum]
    have hstep := regen_step hU h.indep h.identDistrib J G hGm hG hB
    -- identify the events up to the null set `{T_J = ∞}`
    set E := {ω | ∀ l < K + 1, c l ≤ ∑ j ∈ Finset.Ioc (i l) (i (l + 1)), W (lch (useq U ω)) p j}
    set Z := {ω | retTime (lch (useq U ω)) J = ⊤}
    have hZ : P Z = 0 := retTime_ne_top_ae h J
    have hmemE : ∀ ω (m : ℕ), retTime (lch (useq U ω)) J = (m : ℕ∞) →
        (ω ∈ E ↔ G (lch (useq U ω)) ∧ sseq U m ω ∈ B) := by
      intro ω m hm
      have hz : lch (useq U ω) m = 0 := zero_of_retTime _ (lch_zero _) J m hm
      have hbs : ∑ j ∈ Finset.Ioc (i K) (i (K + 1)), W (lch (useq U ω)) p j =
          ∑ j ∈ Finset.Ioc 0 L, W (lch (sseq U m ω)) p j := by
        have := blocksum_shift (lch_sseq U hz) hm p L
        rwa [hJL] at this
      simp only [E, B, G, mem_setOf_eq, Nat.forall_lt_succ_right]
      rw [hbs]
    have h1 : P E = P {ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧
        G (lch (useq U ω)) ∧ sseq U m ω ∈ B} := by
      apply le_antisymm
      · calc P E ≤ P ({ω | ∃ m : ℕ, retTime (lch (useq U ω)) J = (m : ℕ∞) ∧
              G (lch (useq U ω)) ∧ sseq U m ω ∈ B} ∪ Z) := by
              apply measure_mono
              intro ω hω
              by_cases hT : retTime (lch (useq U ω)) J = ⊤
              · exact Or.inr hT
              · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hT
                exact Or.inl ⟨m, hm.symm, (hmemE ω m hm.symm).mp hω⟩
          _ ≤ _ + P Z := measure_union_le _ _
          _ = _ := by rw [hZ, add_zero]
      · apply measure_mono
        rintro ω ⟨m, hm, hGω, hBω⟩
        exact (hmemE ω m hm).mpr ⟨hGω, hBω⟩
    have h2 : P {ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} =
        P {ω | G (lch (useq U ω))} := by
      apply le_antisymm (measure_mono fun ω hω => hω.2)
      calc P {ω | G (lch (useq U ω))}
          ≤ P ({ω | retTime (lch (useq U ω)) J ≠ ⊤ ∧ G (lch (useq U ω))} ∪ Z) := by
            apply measure_mono
            intro ω hω
            by_cases hT : retTime (lch (useq U ω)) J = ⊤
            · exact Or.inr hT
            · exact Or.inl ⟨hT, hω⟩
        _ ≤ _ + P Z := measure_union_le _ _
        _ = _ := by rw [hZ, add_zero]
    rw [h1, hstep, h2, Finset.prod_range_succ]
    congr 1

/-- **Regeneration: block sums of cycle areas over disjoint consecutive index ranges are independent,
and a block of `L` consecutive cycles has the law of the first `L` cycles.** -/
theorem cycle_blocks_indep_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (k : ℕ) (i : Fin (k + 1) → ℕ) (hi : Monotone i) (c : Fin k → ℝ≥0∞) :
    P {ω | ∀ l : Fin k, c l ≤ ∑ j ∈ Finset.Ioc (i l.castSucc) (i l.succ), W (chain U ω) p j} =
      ∏ l : Fin k,
        P {ω | c l ≤ ∑ j ∈ Finset.Ioc 0 (i l.succ - i l.castSucc), W (chain U ω) p j} := by
  set i' : ℕ → ℕ := fun n => i ⟨min n k, by omega⟩
  have hi' : Monotone i' := fun a b hab => hi (Fin.mk_le_mk.mpr (min_le_min_right k hab))
  set c' : ℕ → ℝ≥0∞ := fun n => if hn : n < k then c ⟨n, hn⟩ else 0
  have hcast : ∀ l : Fin k, i l.castSucc = i' l ∧ i l.succ = i' (l + 1) := by
    intro l
    constructor
    · simp only [i']; congr 1; ext; simp [min_eq_left l.2.le]
    · simp only [i']; congr 1; ext; simp [min_eq_left (Nat.succ_le_of_lt l.2)]
  have hE : {ω | ∀ l : Fin k, c l ≤ ∑ j ∈ Finset.Ioc (i l.castSucc) (i l.succ),
      W (chain U ω) p j} = {ω | ∀ l < k, c' l ≤ ∑ j ∈ Finset.Ioc (i' l) (i' (l + 1)),
      W (lch (useq U ω)) p j} := by
    ext ω
    simp only [mem_setOf_eq, chain_eq_lch_useq]
    constructor
    · intro hω l hl
      have := hω ⟨l, hl⟩
      rw [(hcast ⟨l, hl⟩).1, (hcast ⟨l, hl⟩).2] at this
      simpa [c', hl] using this
    · intro hω l
      have := hω l l.2
      rw [(hcast l).1, (hcast l).2]
      simpa [c', l.2] using this
  rw [hE, blocks_indep_nat h i' hi' c' k, ← Fin.prod_univ_eq_prod_range]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [(hcast l).1, (hcast l).2]
  simp only [c', dif_pos l.2, chain_eq_lch_useq]

end ReflectedRWLDP.SamplePath

end Sec_RegenD

section Sec_RegenE

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The data of the `j`-th cycle: its length `τ_j = T_j − T_{j−1}` and its area `W_j`. -/
noncomputable def cyc (p : ℝ) (j : ℕ) (x : ℕ → ℝ) : ℕ∞ × ℝ≥0∞ :=
  (retTime x j - retTime x (j - 1), W x p j)

lemma measurable_cyc (p : ℝ) (j : ℕ) : Measurable (fun u : ℕ → ℝ => cyc p j (lch u)) := by
  refine Measurable.prodMk ?_ (measurable_W p j)
  exact (measurable_of_countable (fun q : ℕ∞ × ℕ∞ => q.1 - q.2)).comp
    ((measurable_retTime j).prodMk (measurable_retTime (j - 1)))

lemma cyc_agree {x x' : ℕ → ℝ} {m J : ℕ} (h : ∀ i ≤ m, x i = x' i)
    (hJ : retTime x J ≤ (m : ℕ∞)) (p : ℝ) {j : ℕ} (hj : j ≤ J) : cyc p j x' = cyc p j x := by
  unfold cyc
  rw [retTime_agree h hJ j hj, retTime_agree h hJ (j - 1) (by omega), W_agree h hJ p j hj]

lemma enat_add_sub_cancel (m : ℕ) (a : ℕ∞) : (m : ℕ∞) + a - (m : ℕ∞) = a := by
  induction a using ENat.recTopCoe with
  | top => simp
  | coe a => rw [← Nat.cast_add, ← ENat.coe_sub, Nat.add_sub_cancel_left]

lemma cyc_shift {x y : ℕ → ℝ} {m J : ℕ} (h : ∀ j, x (m + j) = y j)
    (hJ : retTime x J = (m : ℕ∞)) (p : ℝ) : cyc p (J + 1) x = cyc p 1 y := by
  unfold cyc
  rw [Nat.add_sub_cancel, retTime_shift h hJ 1, hJ, W_shift h hJ p le_rfl, enat_add_sub_cancel]
  simp [retTime]

/-- Joint law of the first `K` cycles: a product. -/
lemma cycles_prod {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (A : ℕ → Set (ℕ∞ × ℝ≥0∞)) (hA : ∀ l, MeasurableSet (A l)) : ∀ K : ℕ,
    P {ω | ∀ l < K, cyc p (l + 1) (lch (useq U ω)) ∈ A l} =
      ∏ l ∈ Finset.range K, P {ω | cyc p 1 (lch (useq U ω)) ∈ A l} := by
  haveI := h.isProbability
  have hU := h.measurable
  intro K
  induction K with
  | zero => simp
  | succ K ih =>
    set G : (ℕ → ℝ) → Prop := fun x => ∀ l < K, cyc p (l + 1) x ∈ A l
    set B : Set (ℕ → ℝ) := {u | cyc p 1 (lch u) ∈ A K}
    have hB : MeasurableSet B := measurable_cyc p 1 (hA K)
    have hGm : MeasurableSet {u : ℕ → ℝ | G (lch u)} := by
      simp only [G, setOf_forall]
      exact MeasurableSet.iInter fun l => MeasurableSet.iInter fun _ =>
        measurable_cyc p (l + 1) (hA l)
    have hG : ∀ (x x' : ℕ → ℝ) (m : ℕ), retTime x K = (m : ℕ∞) → (∀ i ≤ m, x i = x' i) →
        (G x ↔ G x') := by
      intro x x' m hm hag
      simp only [G]
      refine forall₂_congr fun l hl => ?_
      rw [cyc_agree hag (le_of_eq hm) p (j := l + 1) (by omega)]
    have hstep := regen_step hU h.indep h.identDistrib K G hGm hG hB
    set E := {ω | ∀ l < K + 1, cyc p (l + 1) (lch (useq U ω)) ∈ A l}
    set Z := {ω | retTime (lch (useq U ω)) K = ⊤}
    have hZ : P Z = 0 := retTime_ne_top_ae h K
    have hmemE : ∀ ω (m : ℕ), retTime (lch (useq U ω)) K = (m : ℕ∞) →
        (ω ∈ E ↔ G (lch (useq U ω)) ∧ sseq U m ω ∈ B) := by
      intro ω m hm
      have hz : lch (useq U ω) m = 0 := zero_of_retTime _ (lch_zero _) K m hm
      have hc := cyc_shift (lch_sseq U hz) hm p
      simp only [E, B, G, mem_setOf_eq, Nat.forall_lt_succ_right]
      rw [hc]
    have h1 : P E = P {ω | ∃ m : ℕ, retTime (lch (useq U ω)) K = (m : ℕ∞) ∧
        G (lch (useq U ω)) ∧ sseq U m ω ∈ B} := by
      apply le_antisymm
      · calc P E ≤ P ({ω | ∃ m : ℕ, retTime (lch (useq U ω)) K = (m : ℕ∞) ∧
              G (lch (useq U ω)) ∧ sseq U m ω ∈ B} ∪ Z) := by
              apply measure_mono
              intro ω hω
              by_cases hT : retTime (lch (useq U ω)) K = ⊤
              · exact Or.inr hT
              · obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp hT
                exact Or.inl ⟨m, hm.symm, (hmemE ω m hm.symm).mp hω⟩
          _ ≤ _ + P Z := measure_union_le _ _
          _ = _ := by rw [hZ, add_zero]
      · apply measure_mono
        rintro ω ⟨m, hm, hGω, hBω⟩
        exact (hmemE ω m hm).mpr ⟨hGω, hBω⟩
    have h2 : P {ω | retTime (lch (useq U ω)) K ≠ ⊤ ∧ G (lch (useq U ω))} =
        P {ω | G (lch (useq U ω))} := by
      apply le_antisymm (measure_mono fun ω hω => hω.2)
      calc P {ω | G (lch (useq U ω))}
          ≤ P ({ω | retTime (lch (useq U ω)) K ≠ ⊤ ∧ G (lch (useq U ω))} ∪ Z) := by
            apply measure_mono
            intro ω hω
            by_cases hT : retTime (lch (useq U ω)) K = ⊤
            · exact Or.inr hT
            · exact Or.inl ⟨hT, hω⟩
        _ ≤ _ + P Z := measure_union_le _ _
        _ = _ := by rw [hZ, add_zero]
    rw [h1, hstep, h2, Finset.prod_range_succ]
    congr 1

/-- The `j`-th cycle has the law of the first one. -/
lemma cyc_law {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) (j : ℕ)
    {A : Set (ℕ∞ × ℝ≥0∞)} (hA : MeasurableSet A) :
    P {ω | cyc p (j + 1) (lch (useq U ω)) ∈ A} = P {ω | cyc p 1 (lch (useq U ω)) ∈ A} := by
  haveI := h.isProbability
  have hc := cycles_prod h (fun l => if l = j then A else univ)
    (fun l => by split_ifs <;> simp [hA]) (j + 1)
  have hl : {ω | ∀ l < j + 1, cyc p (l + 1) (lch (useq U ω)) ∈
      (if l = j then A else univ)} = {ω | cyc p (j + 1) (lch (useq U ω)) ∈ A} := by
    ext ω
    simp only [mem_setOf_eq]
    constructor
    · intro hω; simpa using hω j (by omega)
    · intro hω l _
      split_ifs with hlj
      · rw [hlj]; exact hω
      · exact mem_univ _
  rw [hl] at hc
  rw [hc, Finset.prod_eq_single j]
  · simp
  · intro l _ hlj; simp [hlj]
  · intro hj; simp at hj

/-- **The cycles `(τ_j, W_j)` of the reflected walk are i.i.d.** -/
theorem cycles_iid_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    iIndepFun (fun (j : ℕ) (ω : Ω) =>
        (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1))) P ∧
      ∀ j : ℕ, IdentDistrib
        (fun ω => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1)))
        (fun ω => (retTime (chain U ω) 1 - retTime (chain U ω) 0, W (chain U ω) p 1)) P P := by
  haveI := h.isProbability
  have hU := h.measurable
  have hf : ∀ j : ℕ, (fun ω => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j,
      W (chain U ω) p (j + 1))) = fun ω => cyc p (j + 1) (lch (useq U ω)) := by
    intro j; funext ω; simp [cyc, chain_eq_lch_useq]
  have hf1 : (fun ω => (retTime (chain U ω) 1 - retTime (chain U ω) 0, W (chain U ω) p 1)) =
      fun ω => cyc p 1 (lch (useq U ω)) := by
    funext ω; simp [cyc, chain_eq_lch_useq]
  have hmeas : ∀ j, Measurable fun ω => cyc p j (lch (useq U ω)) := fun j =>
    (measurable_cyc p j).comp (measurable_useq hU)
  have hF : (fun (j : ℕ) (ω : Ω) => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j,
      W (chain U ω) p (j + 1))) = fun j ω => cyc p (j + 1) (lch (useq U ω)) := funext hf
  refine ⟨?_, fun j => ?_⟩
  · rw [hF, iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    set K := S.sup id + 1
    have hSK : ∀ i ∈ S, i < K := fun i hi => Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
    have hc := cycles_prod h (fun l => if l ∈ S then sets l else univ)
      (fun l => by split_ifs with hl <;> simp [hsets l, hl]) K
    have hl : (⋂ i ∈ S, (fun ω => cyc p (i + 1) (lch (useq U ω))) ⁻¹' sets i) =
        {ω | ∀ l < K, cyc p (l + 1) (lch (useq U ω)) ∈ (if l ∈ S then sets l else univ)} := by
      ext ω
      simp only [mem_iInter, mem_preimage, mem_setOf_eq]
      constructor
      · intro hω l _
        split_ifs with hlS
        · exact hω l hlS
        · exact mem_univ _
      · intro hω i hi
        have := hω i (hSK i hi)
        rwa [if_pos hi] at this
    rw [hl, hc]
    rw [← Finset.prod_subset (s₁ := S) (fun i hi => Finset.mem_range.mpr (hSK i hi))]
    · refine Finset.prod_congr rfl fun i hi => ?_
      rw [if_pos hi]
      exact (cyc_law h i (hsets i hi)).symm
    · intro l _ hlS
      simp [hlS]
  · rw [hf j, hf1]
    refine ⟨(hmeas (j + 1)).aemeasurable, (hmeas 1).aemeasurable, ?_⟩
    ext A hA
    rw [Measure.map_apply (hmeas (j + 1)) hA, Measure.map_apply (hmeas 1) hA]
    exact cyc_law h j hA

end ReflectedRWLDP.SamplePath

end Sec_RegenE

section Sec_CycleMeans

open MeasureTheory ProbabilityTheory Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Before the first return the chain is positive. -/
lemma chain_pos_before_T1 (U : ℕ → Ω → ℝ) (ω : Ω) {j : ℕ} (hj : 1 ≤ j)
    (hlt : (j : ℕ∞) < retTime (chain U ω) 1) : 0 < chain U ω j := by
  refine lt_of_le_of_ne (chain_nonneg U ω j) fun h0 => ?_
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hz : 1 ≤ zc (chain U ω) (j' + 1) := by
    rw [zc_succ, if_pos h0.symm]; omega
  have := (retTime_le_iff (chain U ω) 1 (j' + 1)).mpr hz
  exact absurd hlt (not_lt.mpr this)

lemma one_le_retTime_one (x : ℕ → ℝ) : 1 ≤ retTime x 1 := by
  by_contra hc
  push Not at hc
  have h0 : retTime x 1 ≤ ((0 : ℕ) : ℕ∞) := by
    have := Order.lt_one_iff.mp hc; rw [this]; simp
  have := (retTime_le_iff x 1 0).mp h0
  simp [zc_zero] at this

/-- On `{T₁ > m}` (`m ≥ 1`), the partial sum `S_m` is positive. -/
lemma sum_pos_of_lt_T1 (U : ℕ → Ω → ℝ) (ω : Ω) {m : ℕ} (hm : 1 ≤ m)
    (hlt : (m : ℕ∞) < retTime (chain U ω) 1) : 0 < ∑ i ∈ Finset.range m, U (0 + i) ω := by
  have hpos : ∀ j, 1 ≤ j → j ≤ m → 0 < chain U ω (0 + j) := fun j h1 h2 => by
    rw [zero_add]
    exact chain_pos_before_T1 U ω h1 (lt_of_le_of_lt (by exact_mod_cast h2) hlt)
  have hrun := chain_run U ω (a := 0) (by simp [chain, lindley]) m hpos
  rw [← hrun]; exact hpos m hm le_rfl

/-- For `1 ≤ i ≤ T₁`, `X_i = (S_i)^+`. -/
lemma chain_eq_max_sum (U : ℕ → Ω → ℝ) (ω : Ω) {i : ℕ} (hi : 1 ≤ i)
    (hle : (i : ℕ∞) ≤ retTime (chain U ω) 1) :
    chain U ω i = max (∑ k ∈ Finset.range i, U k ω) 0 := by
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  have hpos : ∀ j, 1 ≤ j → j ≤ i' → 0 < chain U ω (0 + j) := fun j h1 h2 => by
    rw [zero_add]
    refine chain_pos_before_T1 U ω h1 (lt_of_lt_of_le ?_ hle)
    exact_mod_cast (show j < i' + 1 by omega)
  have hrun := chain_run U ω (a := 0) (by simp [chain, lindley]) i' hpos
  rw [zero_add] at hrun
  rw [chain_succ, hrun, Finset.sum_range_succ]
  simp

/-- `x^p ≤ (p/θ)^p e^{θ x}` for `x ≥ 0`. -/
lemma rpow_le_exp {x p θ : ℝ} (hx : 0 ≤ x) (hp : 0 < p) (hθ : 0 < θ) :
    x ^ p ≤ (p / θ) ^ p * Real.exp (θ * x) := by
  have h1 : x ≤ p / θ * Real.exp (θ * x / p) := by
    have := Real.add_one_le_exp (θ * x / p)
    have h2 : θ * x / p ≤ Real.exp (θ * x / p) := by linarith
    calc x = p / θ * (θ * x / p) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
  calc x ^ p ≤ (p / θ * Real.exp (θ * x / p)) ^ p := Real.rpow_le_rpow hx h1 hp.le
    _ = (p / θ) ^ p * Real.exp (θ * x) := by
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]
      congr 2; field_simp

lemma natCast_le_tsum_indicator (x : ℕ∞) :
    ENat.toENNReal x ≤ ∑' m : ℕ, if (m : ℕ∞) < x then (1 : ℝ≥0∞) else 0 := by
  induction x using ENat.recTopCoe with
  | top =>
    simp only [ENat.toENNReal_top, ENat.coe_lt_top, if_true]
    rw [ENNReal.tsum_const_eq_top_of_ne_zero one_ne_zero]
  | coe n =>
    rw [tsum_eq_sum (s := Finset.range n)]
    · simp only [Nat.cast_lt]
      rw [Finset.sum_ite_of_true (fun m hm => Finset.mem_range.mp hm)]
      simp
    · intro m hm
      simp only [Finset.mem_range, not_lt] at hm
      simp [Nat.cast_lt, not_lt.mpr hm]

theorem cycle_means_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    1 ≤ ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P ∧
      ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P < ⊤ ∧
      ∫⁻ ω, W (chain U ω) p 1 ∂P < ⊤ := by
  haveI := h.isProbability
  have hU := h.measurable
  have hmT : Measurable fun ω => retTime (chain U ω) 1 := by
    have : (fun ω => retTime (chain U ω) 1) = fun ω => retTime (lch (useq U ω)) 1 := by
      funext ω; rw [chain_eq_lch_useq]
    rw [this]; exact (measurable_retTime 1).comp (measurable_useq hU)
  refine ⟨?_, ?_, ?_⟩
  · calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂P := by simp
      _ ≤ _ := lintegral_mono fun ω => by
        have := ENat.toENNReal_le.mpr (one_le_retTime_one (chain U ω))
        simpa using this
  · obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
    have hm : ∀ m : ℕ, Measurable fun ω =>
        if (m : ℕ∞) < retTime (chain U ω) 1 then (1 : ℝ≥0∞) else 0 := fun m =>
      Measurable.ite (hmT (MeasurableSet.of_discrete (s := Ioi (m : ℕ∞)))) measurable_const
        measurable_const
    calc ∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P
        ≤ ∫⁻ ω, ∑' m : ℕ, (if (m : ℕ∞) < retTime (chain U ω) 1 then (1 : ℝ≥0∞) else 0) ∂P :=
          lintegral_mono fun ω => natCast_le_tsum_indicator _
      _ = ∑' m : ℕ, P {ω | (m : ℕ∞) < retTime (chain U ω) 1} := by
          rw [lintegral_tsum fun m => (hm m).aemeasurable]
          congr 1; funext m
          have hs : MeasurableSet {ω | (m : ℕ∞) < retTime (chain U ω) 1} :=
            hmT (MeasurableSet.of_discrete (s := Ioi (m : ℕ∞)))
          rw [← lintegral_indicator_one hs]
          congr 1; funext ω
          simp [Set.indicator_apply]
      _ ≤ ∑' m : ℕ, ENNReal.ofReal (ρ ^ m) := by
          refine ENNReal.tsum_le_tsum fun m => ?_
          rcases Nat.eq_zero_or_pos m with rfl | hm1
          · simp [prob_le_one]
          · calc P {ω | (m : ℕ∞) < retTime (chain U ω) 1}
                ≤ P {ω | 0 < ∑ i ∈ Finset.range m, U (0 + i) ω} :=
                  measure_mono fun ω hω => sum_pos_of_lt_T1 U ω hm1 hω
              _ ≤ _ := hρ 0 m
      _ = ENNReal.ofReal (∑' m : ℕ, ρ ^ m) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
            (summable_geometric_of_lt_one hρ0.le hρ1)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top
  · obtain ⟨θ, hθ, hint, hlt⟩ := exists_mgf_lt_one h
    have hp := h.p_pos
    set C : ℝ := (p / θ) ^ p
    have hC : 0 ≤ C := by positivity
    set r : ℝ := mgf (U 0) P θ
    have hr0 : 0 < r := mgf_pos hint
    have hintU : ∀ i, Integrable (fun ω => Real.exp (θ * U i ω)) P := by
      intro i
      have hcomp := (h.identDistrib i).comp (Real.measurable_exp.comp (measurable_const_mul θ))
      exact (hcomp.integrable_iff).mpr hint
    have hmgf : ∀ i, mgf (U i) P θ = r := fun i =>
      by rw [mgf_congr_identDistrib (h.identDistrib i)]
    set g : ℕ → Ω → ℝ := fun i ω => C * Real.exp (θ * ∑ k ∈ Finset.range i, U k ω)
    have hgm : ∀ i, Measurable (g i) := fun i =>
      (Real.measurable_exp.comp ((Finset.measurable_sum _ fun k _ => hU k).const_mul θ)).const_mul C
    have hgint : ∀ i, ∫⁻ ω, ENNReal.ofReal (g i ω) ∂P = ENNReal.ofReal (C * r ^ i) := by
      intro i
      have hI := h.indep.integrable_exp_mul_sum h.measurable (s := Finset.range i)
        (fun k _ => hintU k)
      have hsum : ∀ ω, (∑ k ∈ Finset.range i, U k) ω = ∑ k ∈ Finset.range i, U k ω := fun ω =>
        Finset.sum_apply _ _ _
      rw [← ofReal_integral_eq_lintegral_ofReal]
      · congr 1
        simp only [g]
        rw [integral_const_mul]
        congr 1
        have := h.indep.mgf_sum h.measurable (t := θ) (Finset.range i)
        rw [show (∫ ω, Real.exp (θ * ∑ k ∈ Finset.range i, U k ω) ∂P) =
          mgf (∑ k ∈ Finset.range i, U k) P θ by simp only [mgf, hsum]]
        rw [this]
        simp only [hmgf, Finset.prod_const, Finset.card_range]
      · simp only [g]; simp only [hsum] at hI; exact hI.const_mul C
      · exact Eventually.of_forall fun ω => by positivity
    have hW : ∀ ω, W (chain U ω) p 1 ≤ ∑' i : ℕ, ENNReal.ofReal (g i ω) := by
      intro ω
      unfold W
      refine ENNReal.tsum_le_tsum fun i => ?_
      simp only [Set.indicator_apply, mem_setOf_eq]
      split_ifs with hi
      · obtain ⟨hi1, hi2⟩ := hi
        have hi1' : 1 ≤ i := by
          have : (0 : ℕ∞) < i := by simpa [retTime] using hi1
          have : (0 : ℕ) < i := by exact_mod_cast this
          omega
        apply ENNReal.ofReal_le_ofReal
        rw [chain_eq_max_sum U ω hi1' hi2]
        rcases le_total (∑ k ∈ Finset.range i, U k ω) 0 with hs | hs
        · rw [max_eq_right hs, Real.zero_rpow hp.ne']
          simp only [g]; positivity
        · rw [max_eq_left hs]
          exact rpow_le_exp hs hp hθ
      · exact bot_le
    calc ∫⁻ ω, W (chain U ω) p 1 ∂P ≤ ∫⁻ ω, ∑' i : ℕ, ENNReal.ofReal (g i ω) ∂P :=
          lintegral_mono hW
      _ = ∑' i : ℕ, ENNReal.ofReal (C * r ^ i) := by
          rw [lintegral_tsum fun i => (hgm i).ennreal_ofReal.aemeasurable]
          exact tsum_congr hgint
      _ = ENNReal.ofReal (∑' i : ℕ, C * r ^ i) :=
          (ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity)
            ((summable_geometric_of_lt_one hr0.le hlt).mul_left C)).symm
      _ < ⊤ := ENNReal.ofReal_lt_top

end ReflectedRWLDP.SamplePath

end Sec_CycleMeans

section Sec_Cramer32

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-! ### Chernoff bounds for i.i.d. sums with exponential moments near `0` -/

lemma cgf_hasDerivAt_zero {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet V P)) :
    HasDerivAt (cgf V P) (∫ ω, V ω ∂P) 0 := by
  have := (analyticAt_cgf h0).differentiableAt.hasDerivAt
  rwa [deriv_cgf_zero h0, probReal_univ, div_one] at this

lemma exists_theta_pos' {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet V P)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ θ > 0, Integrable (fun ω => Real.exp (θ * V ω)) P ∧
      cgf V P θ ≤ θ * (∫ ω, V ω ∂P) + θ * κ := by
  have ht := (cgf_hasDerivAt_zero h0).tendsto_slope_zero_right
  have e1 := ht.eventually (Iio_mem_nhds (show ∫ ω, V ω ∂P < ∫ ω, V ω ∂P + κ by linarith))
  have e2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ interior (integrableExpSet V P) :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds h0)
  have e3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3⟩ := (e1.and (e2.and e3)).exists
  refine ⟨t, ht3, (interior_subset ht2 : t ∈ integrableExpSet V P), ?_⟩
  simp only [mem_Iio, zero_add, cgf_zero, sub_zero, smul_eq_mul] at ht1
  have := (inv_mul_lt_iff₀ ht3).mp ht1
  linarith

lemma exists_theta_neg' {P : Measure Ω} [IsProbabilityMeasure P] {V : Ω → ℝ}
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet V P)) {κ : ℝ} (hκ : 0 < κ) :
    ∃ θ < 0, Integrable (fun ω => Real.exp (θ * V ω)) P ∧
      cgf V P θ ≤ θ * (∫ ω, V ω ∂P) - θ * κ := by
  have ht := (cgf_hasDerivAt_zero h0).tendsto_slope_zero_left
  have e1 := ht.eventually (Ioi_mem_nhds (show ∫ ω, V ω ∂P - κ < ∫ ω, V ω ∂P by linarith))
  have e2 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t ∈ interior (integrableExpSet V P) :=
    nhdsWithin_le_nhds (isOpen_interior.mem_nhds h0)
  have e3 : ∀ᶠ t in 𝓝[<] (0 : ℝ), t < 0 := self_mem_nhdsWithin
  obtain ⟨t, ht1, ht2, ht3⟩ := (e1.and (e2.and e3)).exists
  refine ⟨t, ht3, (interior_subset ht2 : t ∈ integrableExpSet V P), ?_⟩
  simp only [mem_Ioi, zero_add, cgf_zero, sub_zero, smul_eq_mul] at ht1
  have h2 : t * (t⁻¹ * cgf V P t) = cgf V P t := by rw [← mul_assoc, mul_inv_cancel₀ ht3.ne, one_mul]
  have h3 : t * (t⁻¹ * cgf V P t) < t * (∫ ω, V ω ∂P - κ) := mul_lt_mul_of_neg_left ht1 ht3
  linarith

lemma cgf_sum_iid {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    {θ : ℝ} (hint : Integrable (fun ω => Real.exp (θ * X 0 ω)) P) (K : ℕ) :
    Integrable (fun ω => Real.exp (θ * (∑ j ∈ Finset.range K, X j) ω)) P ∧
      cgf (∑ j ∈ Finset.range K, X j) P θ = K * cgf (X 0) P θ := by
  have hintX : ∀ i, Integrable (fun ω => Real.exp (θ * X i ω)) P := by
    intro i
    have hcomp := (hid i).comp (Real.measurable_exp.comp (measurable_const_mul θ))
    exact (hcomp.integrable_iff).mpr hint
  refine ⟨hind.integrable_exp_mul_sum hX fun i _ => hintX i, ?_⟩
  rw [hind.cgf_sum hX fun i _ => hintX i]
  have : ∀ i, cgf (X i) P θ = cgf (X 0) P θ := fun i => by
    unfold cgf; rw [mgf_congr_identDistrib (hid i)]
  simp [this]

/-- **Upper Chernoff bound** for i.i.d. sums. -/
lemma chernoff_upper {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet (X 0) P)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ K : ℕ, P {ω | (K : ℝ) * (∫ ω, X 0 ω ∂P + δ) ≤ ∑ j ∈ Finset.range K, X j ω} ≤
      ENNReal.ofReal (Real.exp (-c * K)) := by
  obtain ⟨θ, hθ, hint, hcgf⟩ := exists_theta_pos' h0 (half_pos hδ)
  refine ⟨θ * (δ / 2), by positivity, fun K => ?_⟩
  obtain ⟨hI, hc⟩ := cgf_sum_iid hX hind hid hint K
  have hsum : ∀ ω, ∑ j ∈ Finset.range K, X j ω = (∑ j ∈ Finset.range K, X j) ω := fun ω =>
    (Finset.sum_apply _ _ _).symm
  simp_rw [hsum]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (measure_ge_le_exp_cgf _ hθ.le hI) (Real.exp_le_exp.mpr ?_)
  rw [hc]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

/-- **Lower Chernoff bound** for i.i.d. sums. -/
lemma chernoff_lower {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (h0 : (0 : ℝ) ∈ interior (integrableExpSet (X 0) P)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ K : ℕ, P {ω | ∑ j ∈ Finset.range K, X j ω ≤ (K : ℝ) * (∫ ω, X 0 ω ∂P - δ)} ≤
      ENNReal.ofReal (Real.exp (-c * K)) := by
  obtain ⟨θ, hθ, hint, hcgf⟩ := exists_theta_neg' h0 (half_pos hδ)
  refine ⟨-θ * (δ / 2), by nlinarith, fun K => ?_⟩
  obtain ⟨hI, hc⟩ := cgf_sum_iid hX hind hid hint K
  have hsum : ∀ ω, ∑ j ∈ Finset.range K, X j ω = (∑ j ∈ Finset.range K, X j) ω := fun ω =>
    (Finset.sum_apply _ _ _).symm
  simp_rw [hsum]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (measure_le_le_exp_cgf _ hθ.le hI) (Real.exp_le_exp.mpr ?_)
  rw [hc]
  have hK : (0 : ℝ) ≤ K := Nat.cast_nonneg K
  nlinarith

end ReflectedRWLDP.SamplePath

end Sec_Cramer32

section Sec_Lemma31

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### `speedLog` asymptotics -/

lemma speedLog_eq_real {s : ℝ} {q : ℝ≥0∞} (hq0 : q ≠ 0) (hqt : q ≠ ⊤) :
    speedLog s q = ((Real.log q.toReal / s : ℝ) : EReal) := by
  unfold speedLog
  rw [ENNReal.log_pos_real hq0 hqt, ← EReal.coe_mul]
  congr 1
  ring

lemma speedLog_zero {s : ℝ} (hs : 0 < s) : speedLog s 0 = ⊥ := by
  unfold speedLog
  rw [ENNReal.log_zero]
  exact EReal.coe_mul_bot_of_pos (inv_pos.mpr hs)

lemma speedLog_mono {s : ℝ} (hs : 0 < s) {q q' : ℝ≥0∞} (h : q ≤ q') :
    speedLog s q ≤ speedLog s q' := by
  unfold speedLog
  exact mul_le_mul_of_nonneg_left (ENNReal.log_le_log h)
    (by exact_mod_cast (inv_pos.mpr hs).le)

lemma real_of_tendsto_speedLog {s : ℕ → ℝ} (hs : ∀ᶠ n in atTop, 0 < s n) {a : ℕ → ℝ≥0∞}
    (hat : ∀ n, a n ≠ ⊤) {A : ℝ}
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal))) :
    (∀ᶠ n in atTop, a n ≠ 0) ∧
      Tendsto (fun n => Real.log (a n).toReal / s n) atTop (𝓝 A) := by
  have hne : ∀ᶠ n in atTop, speedLog (s n) (a n) ≠ ⊥ :=
    ha.eventually (eventually_ne_nhds (EReal.coe_ne_bot A))
  have h0 : ∀ᶠ n in atTop, a n ≠ 0 := by
    filter_upwards [hne, hs] with n h1 h2 h3
    rw [h3, speedLog_zero h2] at h1
    exact h1 rfl
  refine ⟨h0, ?_⟩
  apply EReal.tendsto_coe.mp
  refine ha.congr' ?_
  filter_upwards [h0] with n hn
  exact speedLog_eq_real hn (hat n)

/-- If `s_n⁻¹ log a_n → A` and `s_n⁻¹ log b_n → B` with `B < A`, then any `d_n` with
`a_n ≤ d_n + b_n` satisfies `liminf s_n⁻¹ log d_n ≥ A`. -/
theorem le_liminf_speedLog_of_diff {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a b d : ℕ → ℝ≥0∞} (hat : ∀ n, a n ≠ ⊤) (hbt : ∀ n, b n ≠ ⊤) {A B : ℝ} (hBA : B < A)
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal)))
    (hb : Tendsto (fun n => speedLog (s n) (b n)) atTop (𝓝 (B : EReal)))
    (hd : ∀ᶠ n in atTop, a n ≤ d n + b n) :
    (A : EReal) ≤ liminf (fun n => speedLog (s n) (d n)) atTop := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  obtain ⟨ha0, har⟩ := real_of_tendsto_speedLog hs0 hat ha
  obtain ⟨hb0, hbr⟩ := real_of_tendsto_speedLog hs0 hbt hb
  have h1 : ∀ᶠ n in atTop,
      Real.log (b n).toReal / s n - Real.log (a n).toReal / s n < (B - A) / 2 :=
    (hbr.sub har).eventually (gt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, s n * ((B - A) / 2) < -Real.log 2 :=
    (hs.atTop_mul_const_of_neg (by linarith : (B - A) / 2 < 0)).eventually
      (eventually_lt_atBot _)
  -- eventually `2 b_n ≤ a_n`, hence `a_n / 2 ≤ d_n`
  have key : ∀ᶠ n in atTop, ENNReal.ofReal ((a n).toReal / 2) ≤ d n := by
    filter_upwards [h1, h2, hs0, ha0, hb0, hd] with n e1 e2 e3 e4 e5 e6
    have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e4 (hat n)
    have hbpos : 0 < (b n).toReal := ENNReal.toReal_pos e5 (hbt n)
    have hlog : Real.log (b n).toReal - Real.log (a n).toReal < -Real.log 2 := by
      have : (Real.log (b n).toReal - Real.log (a n).toReal) =
          s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n) := by
        field_simp
      rw [this]
      calc s n * (Real.log (b n).toReal / s n - Real.log (a n).toReal / s n)
          ≤ s n * ((B - A) / 2) := mul_le_mul_of_nonneg_left e1.le e3.le
        _ < -Real.log 2 := e2
    have h2b : 2 * (b n).toReal < (a n).toReal := by
      have : Real.log (2 * (b n).toReal) < Real.log (a n).toReal := by
        rw [Real.log_mul (by norm_num) hbpos.ne']; linarith
      exact (Real.log_lt_log_iff (by positivity) hapos).mp this
    rcases eq_or_ne (d n) ⊤ with hdt | hdt
    · rw [hdt]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hdt]
    have : (a n).toReal ≤ (d n).toReal + (b n).toReal := by
      rw [← ENNReal.toReal_add hdt (hbt n)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt, hbt n⟩) e6
    linarith
  have hlim : Tendsto (fun n => ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal))
      atTop (𝓝 (A : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using har.sub (tendsto_const_nhds.div_atTop hs)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [key, hs0, ha0] with n e1 e2 e3
  have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e3 (hat n)
  calc ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal)
      = speedLog (s n) (ENNReal.ofReal ((a n).toReal / 2)) := by
        rw [speedLog_eq_real (by simp; positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), Real.log_div hapos.ne' (by norm_num)]
        congr 1; ring
    _ ≤ speedLog (s n) (d n) := speedLog_mono e2 e1


/-! ### The map `Υ(x) = x 𝟙_{{1}}` -/

/-- `Υ(x) = x 𝟙_{{1}}` as an element of `𝔻[0,1]`. -/
noncomputable def Ups (x : ℝ) : DPath 1 := stepPath 1 (fun k => if k = 1 then x else 0)

lemma clamp01_eq_one_iff {t : ℝ} : clamp01 t = 1 ↔ 1 ≤ t := by
  unfold clamp01
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : max 0 (min t 1) < 1 := max_lt (by norm_num) (min_lt_iff.mpr (Or.inl hc))
    linarith
  · intro h; rw [min_eq_right h]; norm_num

lemma clamp01_mem (t : ℝ) : clamp01 t ∈ Icc (0:ℝ) 1 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

lemma floor_mul_clamp_eq_iff {n : ℕ} (hn : 1 ≤ n) (t : ℝ) :
    ⌊(n : ℝ) * clamp01 t⌋₊ = n ↔ 1 ≤ t := by
  rw [← clamp01_eq_one_iff]
  have hc := clamp01_mem t
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  constructor
  · intro h
    by_contra hc1
    have hlt : clamp01 t < 1 := lt_of_le_of_ne hc.2 hc1
    have : (n : ℝ) * clamp01 t < n := by nlinarith
    have := (Nat.floor_lt (mul_nonneg hnpos.le hc.1)).mpr this
    omega
  · intro h; rw [h, mul_one, Nat.floor_natCast]

lemma Ups_apply (x t : ℝ) : (Ups x : ℝ → ℝ) t = if 1 ≤ t then x else 0 := by
  show (fun k => if k = 1 then x else 0) ⌊((1:ℕ) : ℝ) * clamp01 t⌋₊ = _
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff le_rfl t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff le_rfl t).mp h')), if_neg h]

lemma Sbar_eq_Ups {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) {n : ℕ} (hn : 1 ≤ n) (ω : Ω) :
    Sbar U p n ω = Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) := by
  apply Subtype.ext
  funext t
  show (fun k => if k = n then (n : ℝ)⁻¹ * V (chain U ω) p n else 0) ⌊(n : ℝ) * clamp01 t⌋₊ =
    (Ups ((n : ℝ)⁻¹ * V (chain U ω) p n) : ℝ → ℝ) t
  rw [Ups_apply]
  simp only
  by_cases h : 1 ≤ t
  · rw [if_pos ((floor_mul_clamp_eq_iff hn t).mpr h), if_pos h]
  · rw [if_neg (fun h' => h ((floor_mul_clamp_eq_iff hn t).mp h')), if_neg h]

lemma leftLim0_Ups (x : ℝ) {t : ℝ} (ht : t ≤ 1) : leftLim0 (Ups x) t = 0 := by
  unfold leftLim0
  split_ifs with h0
  · rfl
  · apply leftLim_eq_of_tendsto
    apply tendsto_const_nhds.congr'
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [Ups_apply, if_neg (by intro h; exact absurd (lt_of_lt_of_le (mem_Iio.mp hs) ht) (not_lt.mpr h))]

/-- The parametrization of `Γ′(x 𝟙_{{1}})`. -/
lemma isParam_Ups (x : ℝ) :
    IsParam (Ups x) (fun s => x * max 0 (2 * s - 1)) (fun s => min (2 * s) 1) := by
  refine ⟨by fun_prop, by fun_prop, ?_, ?_⟩
  · ext ⟨u, t⟩
    simp only [mem_image, extGraph, mem_setOf_eq, Prod.mk.injEq, mem_Icc]
    constructor
    · rintro ⟨s, hs, rfl, rfl⟩
      have ht0 : 0 ≤ min (2 * s) 1 := le_min (by linarith [hs.1]) (by norm_num)
      refine ⟨⟨ht0, min_le_right _ _⟩, ?_⟩
      rw [leftLim0_Ups x (min_le_right _ _), Ups_apply]
      by_cases h : 2 * s ≤ 1
      · have : max 0 (2 * s - 1) = 0 := max_eq_left (by linarith)
        rw [this, mul_zero]
        split_ifs <;> simp [le_max_left, min_le_left]
      · push Not at h
        rw [min_eq_right h.le, if_pos le_rfl, max_eq_right (by linarith)]
        have h1 : 0 ≤ 2 * s - 1 := by linarith
        have h2 : 2 * s - 1 ≤ 1 := by linarith [hs.2]
        rcases le_total 0 x with hx | hx
        · rw [min_eq_left hx, max_eq_right hx]
          exact ⟨mul_nonneg hx h1, by nlinarith⟩
        · rw [min_eq_right hx, max_eq_left hx]
          exact ⟨by nlinarith, by nlinarith⟩
    · rintro ⟨⟨ht0, ht1⟩, hu⟩
      rw [leftLim0_Ups x ht1, Ups_apply] at hu
      rcases lt_or_eq_of_le ht1 with ht1 | rfl
      · rw [if_neg (not_le.mpr ht1), min_self, max_self] at hu
        have hu0 : u = 0 := le_antisymm hu.2 hu.1
        refine ⟨t / 2, ⟨by linarith, by linarith⟩, ?_, ?_⟩
        · rw [hu0, max_eq_left (by linarith), mul_zero]
        · rw [min_eq_left (by linarith)]; ring
      · rw [if_pos le_rfl] at hu
        rcases eq_or_ne x 0 with hx | hx
        · subst hx
          simp only [min_self, max_self] at hu
          refine ⟨1 / 2, ⟨by norm_num, by norm_num⟩, ?_, ?_⟩
          · rw [zero_mul]; exact le_antisymm hu.1 hu.2
          · norm_num
        · have hr : u / x ∈ Icc (0:ℝ) 1 := by
            rcases lt_or_gt_of_ne hx with hx | hx
            · rw [min_eq_right hx.le, max_eq_left hx.le] at hu
              exact ⟨div_nonneg_of_nonpos hu.2 hx.le, (div_le_one_of_neg hx).mpr hu.1⟩
            · rw [min_eq_left hx.le, max_eq_right hx.le] at hu
              exact ⟨div_nonneg hu.1 hx.le, (div_le_one hx).mpr hu.2⟩
          refine ⟨(u / x + 1) / 2, ⟨by linarith [hr.1], by linarith [hr.2]⟩, ?_, ?_⟩
          · rw [max_eq_right (by linarith [hr.1])]
            field_simp
            ring
          · rw [min_eq_right (by linarith [hr.1])]
  · intro s₁ hs₁ s₂ hs₂ h12
    rcases eq_or_lt_of_le h12 with h | h
    · left; rw [h]
    by_cases hc : 2 * s₁ < 1
    · right; left
      simp only
      rw [min_eq_left hc.le]
      exact lt_min (by linarith) hc
    · push Not at hc
      have e1 : min (2 * s₁) 1 = 1 := min_eq_right hc
      have e2 : min (2 * s₂) 1 = 1 := min_eq_right (by linarith)
      rcases eq_or_ne x 0 with hx | hx
      · left; simp [hx, e1, e2]
      · right; right
        simp only [e1, e2, leftLim0_Ups x le_rfl, zero_sub, abs_neg, true_and]
        rw [max_eq_right (by linarith), max_eq_right (by linarith), abs_mul, abs_mul,
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₁ - 1),
          abs_of_nonneg (by linarith : (0:ℝ) ≤ 2 * s₂ - 1)]
        exact mul_lt_mul_of_pos_left (by linarith) (abs_pos.mpr hx)

lemma dM1_le_of_param' {T : ℝ} {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t)
    (hq : IsParam ζ v r) : dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `Υ` is `1`-Lipschitz into `(𝔻[0,1], d_{M₁′})`. -/
theorem dM1_Ups_le (x y : ℝ) : dM1 (Ups x) (Ups y) ≤ ENNReal.ofReal |x - y| := by
  refine le_trans (dM1_le_of_param' (isParam_Ups x) (isParam_Ups y)) ?_
  have h0 : supDist 1 (fun s => min (2 * s) 1) (fun s => min (2 * s) 1) = 0 := by
    unfold supDist; simp
  rw [h0, add_zero]
  unfold supDist
  refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
  rw [← sub_mul, abs_mul, abs_of_nonneg (le_max_left 0 (2 * s - 1))]
  have : max 0 (2 * s - 1) ≤ 1 := max_le (by norm_num) (by linarith [hs.2])
  nlinarith [abs_nonneg (x - y)]


/-! ### Lemma 3.1 from Theorem 2.3 -/

lemma alpha_pos' {p : ℝ} (hp : 0 < p) : 0 < alpha p := by
  unfold alpha; positivity

lemma chain_nonneg' {Ω : Type*} (U : ℕ → Ω → ℝ) (ω : Ω) (k : ℕ) : 0 ≤ chain U ω k := by
  cases k with
  | zero => simp [chain, lindley]
  | succ k => simp only [chain, lindley]; exact le_max_right _ _

lemma V_chain_nonneg {Ω : Type*} (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) (n : ℕ) :
    0 ≤ V (chain U ω) p n :=
  Finset.sum_nonneg fun i _ => Real.rpow_nonneg (chain_nonneg' U ω i) p

lemma Ups_mem_DOne {x : ℝ} (hx : 0 ≤ x) : Ups x ∈ DOne := by
  refine ⟨x, hx, fun t ht => ?_⟩
  rw [Ups_apply]
  by_cases h : 1 ≤ t
  · have : t = 1 := le_antisymm ht.2 h
    rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
  · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
      mul_zero]

lemma eq_Ups_of_mem_DOne {ζ : DPath 1} (hζ : ζ ∈ DOne) : ∃ x : ℝ, 0 ≤ x ∧ ζ = Ups x := by
  obtain ⟨x, hx, hval⟩ := hζ
  refine ⟨x, hx, Subtype.ext (funext fun t => ?_)⟩
  show ζ t = (Ups x : ℝ → ℝ) t
  rw [Ups_apply]
  rcases lt_or_ge t 0 with h0 | h0
  · rw [ζ.2.2.2.1 t h0, hval 0 ⟨le_rfl, by norm_num⟩, if_neg (by linarith),
      indicator_of_notMem (by simp), mul_zero]
  rcases le_or_gt t 1 with h1 | h1
  · rw [hval t ⟨h0, h1⟩]
    by_cases h : 1 ≤ t
    · have : t = 1 := le_antisymm h1 h
      rw [if_pos h, this, indicator_of_mem (mem_singleton 1), mul_one]
    · rw [if_neg h, indicator_of_notMem (fun h' => h (le_of_eq (mem_singleton_iff.mp h').symm)),
        mul_zero]
  · rw [ζ.2.2.2.2 t h1, hval 1 ⟨by norm_num, le_rfl⟩, if_pos h1.le,
      indicator_of_mem (mem_singleton 1), mul_one]

lemma rateS_Ups {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    {x : ℝ} (hx : 0 ≤ x) :
    rateS P U p (Ups x) = Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p) := by
  unfold rateS
  rw [if_pos (Ups_mem_DOne hx)]
  have h1 : (Ups x : ℝ → ℝ) 1 = x := by rw [Ups_apply, if_pos le_rfl]
  have h2 : Function.leftLim (Ups x : ℝ → ℝ) 1 = 0 := by
    have := leftLim0_Ups x (le_refl (1:ℝ))
    unfold leftLim0 at this
    rwa [if_neg one_ne_zero] at this
  rw [h1, h2, sub_zero]

lemma neg_coe_iInf_le {ι : Type*} {s : Set ι} {f : ι → ℝ≥0∞} {L : EReal}
    (h : ∀ i ∈ s, -((f i : ℝ≥0∞) : EReal) ≤ L) :
    -(((⨅ i ∈ s, f i : ℝ≥0∞)) : EReal) ≤ L := by
  rw [EReal.neg_le]
  have h' : ∀ i ∈ s, -L ≤ ((f i : ℝ≥0∞) : EReal) := fun i hi => EReal.neg_le.mp (h i hi)
  generalize -L = m at h' ⊢
  induction m using EReal.rec with
  | bot => exact bot_le
  | top =>
    have : ∀ i ∈ s, f i = ⊤ := fun i hi => by
      have := h' i hi
      rw [top_le_iff] at this
      exact EReal.coe_ennreal_eq_top_iff.mp this
    have : (⨅ i ∈ s, f i) = ⊤ := by simp only [iInf_eq_top]; exact this
    rw [this]; simp
  | coe r =>
    rcases le_or_gt r 0 with hr | hr
    · exact le_trans (by exact_mod_cast hr) (EReal.coe_ennreal_nonneg _)
    · have hr' : ((r : ℝ) : EReal) = ((ENNReal.ofReal r : ℝ≥0∞) : EReal) := by
        rw [EReal.coe_ennreal_ofReal, max_eq_left hr.le]
      rw [hr'] at h' ⊢
      exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr
        (le_iInf₂ fun i hi => EReal.coe_ennreal_le_coe_ennreal_iff.mp (h' i hi))

/-- **Lemma 3.1** from **Theorem 2.3** and `B*₀ ∈ (0,∞)` (proof on pp. 9–10). -/
theorem lemma_3_1_of {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ}
    (h : Standing P U p)
    (h23 : ∀ b : ℝ, 0 ≤ b → Tendsto (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | (n : ℝ) * b ≤ V (chain U ω) p n}))
      atTop (𝓝 (-((Bstar P U p 0 * ENNReal.ofReal (b ^ alpha p) : ℝ≥0∞) : EReal))))
    (hB0 : 0 < Bstar P U p 0) (hBt : Bstar P U p 0 < ⊤) :
    SatisfiesLDP P (Sbar U p) dM1 (fun n => (n : ℝ) ^ alpha p) (rateS P U p) := by
  haveI := h.isProbability
  have hα := alpha_pos' h.p_pos
  have hs : Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
    (tendsto_rpow_atTop hα).comp tendsto_natCast_atTop_atTop
  have hs0 : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p := hs.eventually_gt_atTop 0
  set X : ℕ → Ω → ℝ := fun n ω => (n : ℝ)⁻¹ * V (chain U ω) p n with hXdef
  have hX0 : ∀ n ω, 0 ≤ X n ω := fun n ω =>
    mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (V_chain_nonneg U p ω n)
  have hSX : ∀ n : ℕ, 1 ≤ n → ∀ ω, Sbar U p n ω = Ups (X n ω) := fun n hn ω =>
    Sbar_eq_Ups U p hn ω
  have hge1 : ∀ᶠ n : ℕ in atTop, 1 ≤ n := eventually_ge_atTop 1
  -- a small real radius inside a positive `ε`
  have hrad : ∀ ε : ℝ≥0∞, 0 < ε → ∃ r : ℝ, 0 < r ∧ ENNReal.ofReal r < ε := by
    intro ε hε
    obtain ⟨r, -, hr0, hr⟩ := ENNReal.lt_iff_exists_real_btwn.mp hε
    exact ⟨r, ENNReal.ofReal_pos.mp hr0, hr⟩
  constructor
  · -- lower bound
    intro G hG
    apply neg_coe_iInf_le
    intro ζ hζ
    by_cases hD : ζ ∈ DOne
    swap
    · have : rateS P U p ζ = ⊤ := by unfold rateS; rw [if_neg hD]
      rw [this]; simp
    obtain ⟨x, hx0, rfl⟩ := eq_Ups_of_mem_DOne hD
    rw [rateS_Ups P U p hx0]
    obtain ⟨ε, hε, hball⟩ := hG _ hζ
    obtain ⟨r, hr, hrε⟩ := hrad ε hε
    have hfin : ∀ y : ℝ, Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) ≠ ⊤ := fun y =>
      ENNReal.mul_ne_top hBt.ne ENNReal.ofReal_ne_top
    set A := (Bstar P U p 0 * ENNReal.ofReal (x ^ alpha p)).toReal
    set B := (Bstar P U p 0 * ENNReal.ofReal ((x + r) ^ alpha p)).toReal
    have hconv : ∀ y : ℝ, (-((Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p) : ℝ≥0∞) : EReal)) =
        ((-(Bstar P U p 0 * ENNReal.ofReal (y ^ alpha p)).toReal : ℝ) : EReal) := by
      intro y
      rw [EReal.coe_neg, EReal.coe_ennreal_toReal (hfin y)]
    have hAB : -B < -A := by
      simp only [A, B, neg_lt_neg_iff, ENNReal.toReal_mul]
      rw [ENNReal.toReal_ofReal (Real.rpow_nonneg hx0 _),
        ENNReal.toReal_ofReal (Real.rpow_nonneg (by linarith) _)]
      exact mul_lt_mul_of_pos_left (Real.rpow_lt_rpow hx0 (by linarith) hα)
        (ENNReal.toReal_pos hB0.ne' hBt.ne)
    rw [hconv x]
    have ha := h23 x hx0
    rw [hconv x] at ha
    have hb := h23 (x + r) (by linarith)
    rw [hconv (x + r)] at hb
    refine le_liminf_speedLog_of_diff hs (fun n => measure_ne_top P _)
      (fun n => measure_ne_top P _) hAB ha hb ?_
    filter_upwards [hge1] with n hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    simp only [mem_setOf_eq] at hω
    simp only [mem_union, mem_setOf_eq]
    by_cases hc : (n : ℝ) * (x + r) ≤ V (chain U ω) p n
    · exact Or.inr hc
    · left
      push Not at hc
      rw [hSX n hn ω]
      apply hball
      simp only [mem_setOf_eq]
      have e1 : x ≤ X n ω := (le_inv_mul_iff₀ hnpos).mpr hω
      have e2 : X n ω < x + r := (inv_mul_lt_iff₀ hnpos).mpr hc
      calc dM1 (Ups x) (Ups (X n ω)) ≤ ENNReal.ofReal |x - X n ω| := dM1_Ups_le _ _
        _ ≤ ENNReal.ofReal r := by
          apply ENNReal.ofReal_le_ofReal
          rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        _ < ε := hrε
  · -- upper bound
    intro F hF
    set Aset : Set ℝ := {x | 0 ≤ x ∧ Ups x ∈ F}
    by_cases hA : Aset.Nonempty
    swap
    · refine limsup_le_of_le (by isBoundedDefault) ?_
      filter_upwards [hge1, hs0] with n hn hsn
      have : {ω | Sbar U p n ω ∈ F} = ∅ := by
        ext ω
        simp only [mem_setOf_eq, mem_empty_iff_false, iff_false]
        intro hω
        rw [hSX n hn ω] at hω
        exact hA ⟨X n ω, hX0 n ω, hω⟩
      rw [this, measure_empty, speedLog_zero hsn]
      exact bot_le
    set a := sInf Aset
    have hbdd : BddBelow Aset := ⟨0, fun y hy => hy.1⟩
    have ha0 : 0 ≤ a := le_csInf hA (fun y hy => hy.1)
    have haA : Ups a ∈ F := by
      by_contra hc
      obtain ⟨ε, hε, hball⟩ := hF (Ups a) hc
      obtain ⟨r, hr, hrε⟩ := hrad ε hε
      obtain ⟨x, hxA, hxlt⟩ := Real.lt_sInf_add_pos hA hr
      have hax : a ≤ x := csInf_le hbdd hxA
      have : Ups x ∈ Fᶜ := by
        apply hball
        simp only [mem_setOf_eq]
        calc dM1 (Ups a) (Ups x) ≤ ENNReal.ofReal |a - x| := dM1_Ups_le _ _
          _ ≤ ENNReal.ofReal r := by
            apply ENNReal.ofReal_le_ofReal
            rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
          _ < ε := hrε
      exact this hxA.2
    calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p) (P {ω | Sbar U p n ω ∈ F})) atTop
        ≤ limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
            (P {ω | (n : ℝ) * a ≤ V (chain U ω) p n})) atTop := by
          refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
          filter_upwards [hge1, hs0] with n hn hsn
          apply speedLog_mono hsn
          apply measure_mono
          intro ω hω
          simp only [mem_setOf_eq] at hω ⊢
          rw [hSX n hn ω] at hω
          have hle : a ≤ X n ω := csInf_le hbdd ⟨hX0 n ω, hω⟩
          exact (le_inv_mul_iff₀ (by exact_mod_cast hn : (0:ℝ) < n)).mp hle
      _ = -((Bstar P U p 0 * ENNReal.ofReal (a ^ alpha p) : ℝ≥0∞) : EReal) :=
          (h23 a ha0).limsup_eq
      _ ≤ -(((⨅ ζ ∈ F, rateS P U p ζ : ℝ≥0∞)) : EReal) := by
          rw [EReal.neg_le_neg_iff]
          apply EReal.coe_ennreal_le_coe_ennreal_iff.mpr
          rw [← rateS_Ups P U p ha0]
          exact iInf₂_le _ haA

end ReflectedRWLDP.SamplePath

end Sec_Lemma31

section Sec_ParamCore

open Set Filter Topology

namespace ReflectedRWLDP.SamplePath

/-- Hypotheses on a "clock" `G` (with left limits `Gm`) for building a parametrization. -/
structure GoodClock {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) : Prop where
  Gm0 : Gm 0 = 0
  G0 : 0 ≤ G 0
  grow : ∀ s ∈ Icc (0:ℝ) T, ∀ t ∈ Icc (0:ℝ) T, s ≤ t → G s + (t - s) ≤ G t
  rc : ∀ t ∈ Ico (0:ℝ) T, ContinuousWithinAt G (Ici t) t
  Gm_ge : ∀ t ∈ Ioc (0:ℝ) T, ∀ s ∈ Ico (0:ℝ) t, G s ≤ Gm t
  Gm_approx : ∀ t ∈ Ioc (0:ℝ) T, ∀ ε > 0, ∃ s ∈ Ico (0:ℝ) t, Gm t - ε < G s
  jump_iff : ∀ t ∈ Icc (0:ℝ) T, Gm t < G t ↔ jump ξ t ≠ 0

namespace GoodClock

variable {T : ℝ} {ξ : DPath T} {G Gm : ℝ → ℝ}

/-- The time coordinate of the clock parametrization. -/
noncomputable def tau (T : ℝ) (G : ℝ → ℝ) (σ : ℝ) : ℝ := sInf {t ∈ Icc (0:ℝ) T | σ ≤ G t}

/-- The fraction of the jump at time `tau σ` reached at clock value `σ`. -/
noncomputable def frac (T : ℝ) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (σ - Gm (tau T G σ)) / (G (tau T G σ) - Gm (tau T G σ))

/-- The space coordinate of the clock parametrization. -/
noncomputable def uP {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (σ : ℝ) : ℝ :=
  leftLim0 ξ (tau T G σ) + frac T G Gm σ * jump ξ (tau T G σ)

lemma Gm_le_G (h : GoodClock ξ G Gm) (hT : 0 ≤ T) : ∀ t ∈ Icc (0:ℝ) T, Gm t ≤ G t := by
  intro t ht
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · subst h0; rw [h.Gm0]; exact h.G0
  · by_contra hlt
    push Not at hlt
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx t ⟨hpos, ht.2⟩ (Gm t - G t) (by linarith)
    have := h.grow s ⟨hs.1, by linarith [hs.2, ht.2]⟩ t ht hs.2.le
    linarith [hs.2]

lemma G_mono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T)
    (hst : s ≤ t) : G s ≤ G t := by
  have := h.grow s hs t ht hst; linarith

lemma G_strictMono (h : GoodClock ξ G Gm) {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T)
    (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) : G s < G t := by
  have := h.grow s hs t ht hst.le; linarith

section tau

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma tau_set_nonempty {σ : ℝ} (hσ : σ ≤ G T) : {t ∈ Icc (0:ℝ) T | σ ≤ G t}.Nonempty :=
  ⟨T, ⟨⟨hT, le_rfl⟩, hσ⟩⟩

lemma tau_mem {σ : ℝ} (hσ : σ ≤ G T) : tau T G σ ∈ Icc (0:ℝ) T := by
  have hne := tau_set_nonempty h hT hσ
  have hbdd : BddBelow {t ∈ Icc (0:ℝ) T | σ ≤ G t} := ⟨0, fun x hx => hx.1.1⟩
  constructor
  · exact le_csInf hne (fun x hx => hx.1.1)
  · exact csInf_le hbdd ⟨⟨hT, le_rfl⟩, hσ⟩

lemma tau_le {σ t : ℝ} (ht : t ∈ Icc (0:ℝ) T) (hσt : σ ≤ G t) : tau T G σ ≤ t :=
  csInf_le ⟨0, fun x hx => hx.1.1⟩ ⟨ht, hσt⟩

lemma G_lt_of_lt_tau {σ s : ℝ} (hσ : σ ≤ G T) (hs : s ∈ Icc (0:ℝ) T) (hlt : s < tau T G σ) :
    G s < σ := by
  by_contra hc
  push Not at hc
  have := tau_le h hT hs hc
  linarith

lemma le_G_tau {σ : ℝ} (hσ : σ ≤ G T) : σ ≤ G (tau T G σ) := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.2 with heq | hlt
  · rw [heq]; exact hσ
  · -- right-continuity of `G` at `tau σ`
    by_contra hc
    push Not at hc
    have hrc := h.rc _ ⟨hmem.1, hlt⟩
    have hev : ∀ᶠ t in 𝓝[Ici (tau T G σ)] (tau T G σ), G t < σ :=
      hrc.eventually (gt_mem_nhds hc)
    rw [Filter.Eventually, mem_nhdsWithin] at hev
    obtain ⟨U, hU, hxU, hUs⟩ := hev
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hU _ hxU
    set t0 := tau T G σ
    set t1 := min (t0 + ε / 2) T
    have ht1 : t0 < t1 := lt_min (by linarith) hlt
    have ht1mem : t1 ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], min_le_right _ _⟩
    -- every `t ∈ (t0, t1]` has `G t < σ`
    have hGt1 : G t1 < σ := by
      apply hUs
      refine ⟨hball ?_, ht1.le⟩
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      constructor <;> [linarith; linarith [min_le_left (t0 + ε / 2) T]]
    -- but the infimum is approximated from above
    obtain ⟨t, ⟨htmem, hσt⟩, htlt⟩ := (csInf_lt_iff ⟨0, fun x hx => hx.1.1⟩
      (tau_set_nonempty h hT hσ)).mp (show t0 < t1 from ht1)
    have := G_mono h htmem ht1mem htlt.le
    linarith

lemma Gm_tau_le {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : Gm (tau T G σ) ≤ σ := by
  have hmem := tau_mem h hT hσ
  rcases eq_or_lt_of_le hmem.1 with h0 | hpos
  · rw [← h0, h.Gm0]; exact hσ0
  · by_contra hc
    push Not at hc
    obtain ⟨s, hs, hs2⟩ := h.Gm_approx _ ⟨hpos, hmem.2⟩ (Gm (tau T G σ) - σ) (by linarith)
    have := G_lt_of_lt_tau h hT hσ ⟨hs.1, by linarith [hs.2, hmem.2]⟩ hs.2
    linarith

lemma tau_mono {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') : tau T G σ ≤ tau T G σ' :=
  by
  have hmem := tau_mem h hT hσ'
  exact tau_le h hT hmem (le_trans hle (le_G_tau h hT hσ'))

lemma tau_lip {σ σ' : ℝ} (hσ' : σ' ≤ G T) (hle : σ ≤ σ') :
    tau T G σ' ≤ tau T G σ + (σ' - σ) := by
  have hσ : σ ≤ G T := le_trans hle hσ'
  have hmem := tau_mem h hT hσ
  set t' := tau T G σ + (σ' - σ)
  by_cases ht' : T ≤ t'
  · exact le_trans (tau_mem h hT hσ').2 ht'
  · push Not at ht'
    have ht'mem : t' ∈ Icc (0:ℝ) T := ⟨by linarith [hmem.1], ht'.le⟩
    apply tau_le h hT ht'mem
    have := h.grow _ hmem t' ht'mem (by linarith)
    have := le_G_tau h hT hσ
    linarith

lemma frac_mem {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) : frac T G Gm σ ∈ Icc (0:ℝ) 1 := by
  unfold frac
  have h1 := Gm_tau_le h hT hσ0 hσ
  have h2 := le_G_tau h hT hσ
  rcases eq_or_lt_of_le (Gm_le_G h hT _ (tau_mem h hT hσ)) with heq | hlt
  · rw [heq, sub_self, div_zero]; exact ⟨le_rfl, zero_le_one⟩
  · constructor
    · apply div_nonneg <;> linarith
    · rw [div_le_one (by linarith)]; linarith


end tau

/-- `uP σ` in terms of the clock value: `uP σ = L + (σ - Gm) * c` where `c = jump/(G - Gm)`. -/
lemma uP_eq (σ : ℝ) :
    uP ξ G Gm σ = leftLim0 ξ (tau T G σ) +
      (σ - Gm (tau T G σ)) * (jump ξ (tau T G σ) / (G (tau T G σ) - Gm (tau T G σ))) := by
  unfold uP frac; ring

/-- At the top of the flat piece the space coordinate is `ξ(tau σ)`. -/
lemma xi_eq (hT : 0 ≤ T) (h : GoodClock ξ G Gm) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) :
    ξ t = leftLim0 ξ t + (G t - Gm t) * (jump ξ t / (G t - Gm t)) := by
  rcases eq_or_lt_of_le (Gm_le_G h hT t ht) with heq | hlt
  · have hj : jump ξ t = 0 := by
      by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
    rw [heq, sub_self, zero_mul, add_zero]
    have : ξ t = leftLim0 ξ t + jump ξ t := by unfold jump; ring
    rw [this, hj, add_zero]
  · rw [mul_div_cancel₀ _ (by linarith : G t - Gm t ≠ 0)]
    unfold jump; ring

lemma abs_convex_le {a b c e θ : ℝ} (hθ : θ ∈ Icc (0:ℝ) 1) (ha : |a - c| ≤ e) (hb : |b - c| ≤ e) :
    |a + θ * (b - a) - c| ≤ e := by
  have : a + θ * (b - a) - c = (1 - θ) * (a - c) + θ * (b - c) := by ring
  rw [this]
  calc |(1 - θ) * (a - c) + θ * (b - c)| ≤ |(1 - θ) * (a - c)| + |θ * (b - c)| := abs_add_le _ _
    _ = (1 - θ) * |a - c| + θ * |b - c| := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by linarith [hθ.2]), abs_of_nonneg hθ.1]
    _ ≤ (1 - θ) * e + θ * e := by
        gcongr
        · linarith [hθ.2]
        · exact hθ.1
    _ = e := by ring

/-- Right side control of a càdlàg path. -/
lemma right_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ioc t0 T, s < t0 + δ →
      |leftLim0 ξ s - ξ t0| ≤ ε ∧ |ξ s - ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.2 with heq | hlt
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [heq] at hs; exact absurd hs.2 (not_le.mpr hs.1)
  · have hrc := ξ.2.1 t0 ⟨ht0.1, hlt⟩
    rw [Metric.continuousWithinAt_iff] at hrc
    obtain ⟨δ, hδ, hδ'⟩ := hrc ε hε
    have key : ∀ r, t0 ≤ r → r < t0 + δ → |ξ r - ξ t0| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr1 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨δ, hδ, fun s hs hsδ => ⟨?_, (key s hs.1.le hsδ).le⟩⟩
    have hs0 : s ≠ 0 := by linarith [hs.1, ht0.1]
    have hspos : 0 < s := by linarith [hs.1, ht0.1]
    unfold leftLim0; rw [if_neg hs0]
    obtain ⟨l, hl⟩ := ξ.2.2.1 s ⟨hspos, hs.2⟩
    rw [leftLim_eq_of_tendsto hl]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (ξ t0 - ε) (ξ t0 + ε) := by
      have : Ioo t0 s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hs.1
      filter_upwards [this] with r hr
      have := key r hr.1.le (by linarith [hr.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hl hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

/-- Left side control of a càdlàg path. -/
lemma left_ctrl (ξ : DPath T) {t0 : ℝ} (ht0 : t0 ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Ico 0 t0, t0 - δ < s →
      |leftLim0 ξ s - leftLim0 ξ t0| ≤ ε ∧ |ξ s - leftLim0 ξ t0| ≤ ε := by
  rcases eq_or_lt_of_le ht0.1 with heq | hpos
  · refine ⟨1, one_pos, fun s hs _ => ?_⟩
    exfalso; rw [← heq] at hs; exact absurd hs.2 (not_lt.mpr hs.1)
  · obtain ⟨l, hl⟩ := ξ.2.2.1 t0 ⟨hpos, ht0.2⟩
    have hL : leftLim0 ξ t0 = l := by
      unfold leftLim0; rw [if_neg (ne_of_gt hpos)]; exact leftLim_eq_of_tendsto hl
    rw [hL]
    rw [Metric.tendsto_nhdsWithin_nhds] at hl
    obtain ⟨δ, hδ, hδ'⟩ := hl ε hε
    have key : ∀ r, t0 - δ < r → r < t0 → |ξ r - l| < ε := by
      intro r hr1 hr2
      have := hδ' (x := r) hr2 (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
      rwa [Real.dist_eq] at this
    refine ⟨min δ t0, lt_min hδ hpos, fun s hs hsδ => ⟨?_, (key s (by linarith [min_le_left δ t0]) hs.2).le⟩⟩
    have hspos : 0 < s := by linarith [min_le_right δ t0]
    unfold leftLim0; rw [if_neg (ne_of_gt hspos)]
    obtain ⟨m, hm⟩ := ξ.2.2.1 s ⟨hspos, by linarith [hs.2, ht0.2]⟩
    rw [leftLim_eq_of_tendsto hm]
    have hev : ∀ᶠ r in 𝓝[<] s, ξ r ∈ Icc (l - ε) (l + ε) := by
      have : Ioo (t0 - min δ t0) s ∈ 𝓝[<] s := Ioo_mem_nhdsLT hsδ
      filter_upwards [this] with r hr
      have := key r (by linarith [hr.1, min_le_left δ t0]) (by linarith [hr.2, hs.2])
      rw [abs_lt] at this
      exact ⟨by linarith, by linarith⟩
    have hmem := isClosed_Icc.mem_of_tendsto hm hev
    rw [abs_le]; constructor <;> linarith [hmem.1, hmem.2]

section cont

variable (h : GoodClock ξ G Gm) (hT : 0 ≤ T)
include h hT

lemma uP_mem_seg {σ : ℝ} (hσ0 : 0 ≤ σ) (hσ : σ ≤ G T) {c e : ℝ}
    (ha : |leftLim0 ξ (tau T G σ) - c| ≤ e) (hb : |ξ (tau T G σ) - c| ≤ e) :
    |uP ξ G Gm σ - c| ≤ e := by
  unfold uP jump
  exact abs_convex_le (frac_mem h hT hσ0 hσ) ha hb

lemma continuousOn_uP : ContinuousOn (uP ξ G Gm) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  set t0 := tau T G σ0 with ht0def
  have ht0 : t0 ∈ Icc 0 T := tau_mem h hT hσ0.2
  set c := jump ξ t0 / (G t0 - Gm t0)
  obtain ⟨δr, hδr, hR⟩ := right_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  obtain ⟨δl, hδl, hL⟩ := left_ctrl ξ ht0 (by positivity : (0:ℝ) < ε / 4)
  refine ⟨min (min δr δl) (ε / 2 / (|c| + 1)), lt_min (lt_min hδr hδl)
    (div_pos (half_pos hε) (by positivity)), ?_⟩
  intro σ hσ hdist
  rw [Real.dist_eq] at hdist ⊢
  have hd1 : |σ - σ0| < δr := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_left _ _))
  have hd2 : |σ - σ0| < δl := lt_of_lt_of_le hdist (le_trans (min_le_left _ _) (min_le_right _ _))
  have hd3 : |σ - σ0| * |c| ≤ ε / 2 := by
    have h3 : |σ - σ0| < ε / 2 / (|c| + 1) := lt_of_lt_of_le hdist (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at h3
    nlinarith [abs_nonneg (σ - σ0), abs_nonneg c]
  have hu0 : uP ξ G Gm σ0 = leftLim0 ξ t0 + (σ0 - Gm t0) * c := uP_eq σ0
  have hξ0 : ξ t0 = leftLim0 ξ t0 + (G t0 - Gm t0) * c := xi_eq hT h ht0
  set t := tau T G σ with htdef
  have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
  rcases lt_trichotomy t t0 with hlt | heq | hgt
  · -- left case
    have hσσ0 : σ ≤ σ0 := by
      by_contra hc; push Not at hc
      have : t0 ≤ t := tau_mono h hT hσ.2 hc.le
      linarith
    have ht0pos : 0 < t0 := lt_of_le_of_lt ht.1 hlt
    have hσGm : σ ≤ Gm t0 := le_trans (le_G_tau h hT hσ.2) (h.Gm_ge t0 ⟨ht0pos, ht0.2⟩ t ⟨ht.1, hlt⟩)
    have hGmσ0 : Gm t0 ≤ σ0 := Gm_tau_le h hT hσ0.1 hσ0.2
    have hlip : t0 ≤ t + (σ0 - σ) := tau_lip h hT hσ0.2 hσσ0
    have habs : |σ - σ0| = σ0 - σ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    obtain ⟨hA, hB⟩ := hL t ⟨ht.1, hlt⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - leftLim0 ξ t0| ≤ ε / 2 := by
      rw [hu0, add_sub_cancel_left, abs_mul, abs_of_nonneg (by linarith)]
      calc (σ0 - Gm t0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - leftLim0 ξ t0| + |uP ξ G Gm σ0 - leftLim0 ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · -- same time
    have hu : uP ξ G Gm σ = leftLim0 ξ t0 + (σ - Gm t0) * c := by rw [uP_eq σ, ← htdef, heq]
    rw [hu, hu0]
    have : leftLim0 ξ t0 + (σ - Gm t0) * c - (leftLim0 ξ t0 + (σ0 - Gm t0) * c)
        = (σ - σ0) * c := by ring
    rw [this, abs_mul]; linarith
  · -- right case
    have hσσ0 : σ0 ≤ σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_mono h hT hσ0.2 hc.le
      linarith
    have hGσ : G t0 < σ := by
      by_contra hc; push Not at hc
      have : t ≤ t0 := tau_le h hT ht0 hc
      linarith
    have hσ0G : σ0 ≤ G t0 := le_G_tau h hT hσ0.2
    have hlip : t ≤ t0 + (σ - σ0) := tau_lip h hT hσ.2 hσσ0
    have habs : |σ - σ0| = σ - σ0 := abs_of_nonneg (by linarith)
    obtain ⟨hA, hB⟩ := hR t ⟨hgt, ht.2⟩ (by linarith)
    have hmain := uP_mem_seg h hT hσ.1 hσ.2 hA hB
    have hx : |uP ξ G Gm σ0 - ξ t0| ≤ ε / 2 := by
      rw [hu0, hξ0]
      have : leftLim0 ξ t0 + (σ0 - Gm t0) * c - (leftLim0 ξ t0 + (G t0 - Gm t0) * c)
          = -((G t0 - σ0) * c) := by ring
      rw [this, abs_neg, abs_mul, abs_of_nonneg (by linarith)]
      calc (G t0 - σ0) * |c| ≤ |σ - σ0| * |c| := by
            rw [habs]; gcongr <;> linarith
        _ ≤ ε / 2 := hd3
    calc |uP ξ G Gm σ - uP ξ G Gm σ0|
        ≤ |uP ξ G Gm σ - ξ t0| + |uP ξ G Gm σ0 - ξ t0| := by
          rw [abs_sub_comm (uP ξ G Gm σ0)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma continuousOn_tau : ContinuousOn (tau T G) (Icc 0 (G T)) := by
  intro σ0 hσ0
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  refine ⟨ε, hε, fun σ hσ hd => ?_⟩
  rw [Real.dist_eq] at hd ⊢
  rcases le_total σ σ0 with hle | hle
  · have h1 := tau_mono h hT hσ0.2 hle
    have h2 := tau_lip h hT hσ0.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith
  · have h1 := tau_mono h hT hσ.2 hle
    have h2 := tau_lip h hT hσ.2 hle
    rw [abs_lt] ; rw [abs_lt] at hd; constructor <;> linarith


lemma Gm_nonneg {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) : 0 ≤ Gm t := by
  rcases eq_or_lt_of_le ht.1 with h0 | hpos
  · rw [← h0, h.Gm0]
  · exact le_trans h.G0 (h.Gm_ge t ⟨hpos, ht.2⟩ 0 ⟨le_rfl, hpos⟩)

lemma G_lt_Gm {s t : ℝ} (hs : s ∈ Icc (0:ℝ) T) (ht : t ∈ Icc (0:ℝ) T) (hst : s < t) :
    G s < Gm t := by
  have htpos : 0 < t := lt_of_le_of_lt hs.1 hst
  have h1 := G_strictMono h hs ⟨by linarith [hs.1], by linarith [ht.2]⟩
    (show s < (s + t) / 2 by linarith)
  have h2 := h.Gm_ge t ⟨htpos, ht.2⟩ ((s + t) / 2) ⟨by linarith [hs.1], by linarith⟩
  linarith

lemma mem_extGraph {σ : ℝ} (hσ : σ ∈ Icc 0 (G T)) :
    (uP ξ G Gm σ, tau T G σ) ∈ extGraph ξ := by
  refine ⟨tau_mem h hT hσ.2, ?_⟩
  show uP ξ G Gm σ ∈ _
  have hθ := frac_mem h hT hσ.1 hσ.2
  unfold uP jump
  set a := leftLim0 ξ (tau T G σ)
  set b := ξ (tau T G σ)
  set θ := frac T G Gm σ
  rcases le_total a b with hab | hab
  · rw [min_eq_left hab, max_eq_right hab]
    constructor <;> nlinarith [hθ.1, hθ.2]
  · rw [min_eq_right hab, max_eq_left hab]
    constructor <;> nlinarith [hθ.1, hθ.2]

lemma surj_extGraph {q : ℝ × ℝ} (hq : q ∈ extGraph ξ) :
    ∃ σ ∈ Icc 0 (G T), (uP ξ G Gm σ, tau T G σ) = q := by
  obtain ⟨u, t⟩ := q
  obtain ⟨ht, hu⟩ := hq
  simp only at ht hu
  set L := leftLim0 ξ t
  set θ := (u - L) / jump ξ t
  have hGmG := Gm_le_G h hT t ht
  have hjb : jump ξ t = ξ t - L := rfl
  have hθ : θ ∈ Icc (0:ℝ) 1 := by
    rcases eq_or_ne (jump ξ t) 0 with hj | hj
    · simp only [θ, hj, div_zero]; exact ⟨le_rfl, zero_le_one⟩
    · rcases lt_or_gt_of_ne hj with hneg | hpos
      · have hlt : ξ t < L := by linarith
        rw [min_eq_right hlt.le, max_eq_left hlt.le] at hu
        constructor
        · exact div_nonneg_of_nonpos (by linarith [hu.2]) hneg.le
        · rw [div_le_one_of_neg hneg]; linarith [hu.1]
      · have hlt : L < ξ t := by linarith
        rw [min_eq_left hlt.le, max_eq_right hlt.le] at hu
        constructor
        · exact div_nonneg (by linarith [hu.1]) hpos.le
        · rw [div_le_one hpos]; linarith [hu.2]
  set σ := Gm t + (G t - Gm t) * θ with hσdef
  have hσ1 : Gm t ≤ σ := by nlinarith [hθ.1]
  have hσ2 : σ ≤ G t := by nlinarith [hθ.2]
  have hσmem : σ ∈ Icc 0 (G T) :=
    ⟨le_trans (Gm_nonneg h hT ht) hσ1, le_trans hσ2 (G_mono h ht ⟨hT, le_rfl⟩ ht.2)⟩
  have htau : tau T G σ = t := by
    apply le_antisymm (tau_le h hT ht hσ2)
    by_contra hc
    push Not at hc
    have hm := tau_mem h hT hσmem.2
    have h1 := G_lt_Gm h hT hm ht hc
    have h2 := le_G_tau h hT hσmem.2
    linarith
  refine ⟨σ, hσmem, ?_⟩
  have hu' : uP ξ G Gm σ = u := by
    unfold uP frac
    rw [htau]
    rcases eq_or_lt_of_le hGmG with heq | hlt
    · have hj : jump ξ t = 0 := by
        by_contra hj; exact absurd heq (ne_of_lt ((h.jump_iff t ht).mpr hj))
      have hξL : ξ t = L := by linarith
      rw [hξL, min_self, max_self] at hu
      rw [hj, mul_zero, add_zero]; exact le_antisymm hu.1 hu.2
    · have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hlt
      have : (σ - Gm t) / (G t - Gm t) = θ := by
        rw [hσdef]; field_simp; ring
      rw [this]
      simp only [θ]
      field_simp
      ring
  rw [hu', htau]

lemma strict {σ σ' : ℝ} (hσ : σ ∈ Icc 0 (G T)) (hσ' : σ' ∈ Icc 0 (G T)) (hlt : σ < σ') :
    graphLT ξ (uP ξ G Gm σ, tau T G σ) (uP ξ G Gm σ', tau T G σ') := by
  have hmono := tau_mono h hT hσ'.2 hlt.le
  rcases eq_or_lt_of_le hmono with heq | hlt'
  · right
    refine ⟨heq, ?_⟩
    simp only
    set t := tau T G σ
    have ht : t ∈ Icc 0 T := tau_mem h hT hσ.2
    have hGmσ : Gm t ≤ σ := Gm_tau_le h hT hσ.1 hσ.2
    have hσ'G : σ' ≤ G t := by rw [heq]; exact le_G_tau h hT hσ'.2
    have hGG : Gm t < G t := by linarith
    have hj : jump ξ t ≠ 0 := (h.jump_iff t ht).mp hGG
    have e1 : leftLim0 ξ t - uP ξ G Gm σ = -(frac T G Gm σ * jump ξ t) := by unfold uP; ring
    have e2 : leftLim0 ξ t - uP ξ G Gm σ' = -(frac T G Gm σ' * jump ξ t) := by
      unfold uP; rw [← heq]; ring
    rw [← heq, e1, e2, abs_neg, abs_neg, abs_mul, abs_mul]
    have hf1 := frac_mem h hT hσ.1 hσ.2
    have hf2 := frac_mem h hT hσ'.1 hσ'.2
    rw [abs_of_nonneg hf1.1, abs_of_nonneg hf2.1]
    apply mul_lt_mul_of_pos_right _ (abs_pos.mpr hj)
    unfold frac
    rw [← heq]
    exact div_lt_div_of_pos_right (by linarith) (by linarith)
  · left; exact hlt'

end cont

/-- The rescaled clock parametrization on `[0,T]`. -/
noncomputable def Pu {T : ℝ} (ξ : DPath T) (G Gm : ℝ → ℝ) (s : ℝ) : ℝ :=
  uP ξ G Gm (s * (G T / T))

/-- The rescaled clock parametrization on `[0,T]` (time coordinate). -/
noncomputable def Pt (T : ℝ) (G : ℝ → ℝ) (s : ℝ) : ℝ := tau T G (s * (G T / T))

lemma clock_param (h : GoodClock ξ G Gm) (hT : 0 < T) :
    IsParam ξ (Pu ξ G Gm) (Pt T G) ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
  have hGT : T ≤ G T := by
    have := h.grow 0 ⟨le_rfl, hT.le⟩ T ⟨hT.le, le_rfl⟩ hT.le
    linarith [h.G0]
  have hc : 0 < G T / T := div_pos (by linarith) hT
  have hmaps : MapsTo (fun s => s * (G T / T)) (Icc 0 T) (Icc 0 (G T)) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * (G T / T) ≤ T * (G T / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = G T := by field_simp
  have hcont : Continuous (fun s : ℝ => s * (G T / T)) := continuous_id.mul continuous_const
  have hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ξ (Pu ξ G Gm s₁, Pt T G s₁) (Pu ξ G Gm s₂, Pt T G s₂) := by
    intro s₁ hs₁ s₂ hs₂ hlt
    exact strict h hT.le (hmaps hs₁) (hmaps hs₂) (mul_lt_mul_of_pos_right hlt hc)
  refine ⟨⟨(continuousOn_uP h hT.le).comp hcont.continuousOn hmaps,
    (continuousOn_tau h hT.le).comp hcont.continuousOn hmaps, ?_, ?_⟩, hstrict⟩
  · apply Subset.antisymm
    · rintro _ ⟨s, hs, rfl⟩
      exact mem_extGraph h hT.le (hmaps hs)
    · intro q hq
      obtain ⟨σ, hσ, hσq⟩ := surj_extGraph h hT.le hq
      refine ⟨σ / (G T / T), ⟨div_nonneg hσ.1 hc.le, ?_⟩, ?_⟩
      · rw [div_le_iff₀ hc]
        calc σ ≤ G T := hσ.2
          _ = T * (G T / T) := by field_simp
      · simp only [Pu, Pt]
        rw [div_mul_cancel₀ _ hc.ne']
        exact hσq
  · intro s₁ hs₁ s₂ hs₂ hle
    rcases eq_or_lt_of_le hle with heq | hlt
    · left; rw [heq]
    · right; exact hstrict s₁ hs₁ s₂ hs₂ hlt

end GoodClock

end ReflectedRWLDP.SamplePath

end Sec_ParamCore

section Sec_ParamTri

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma graphLT_irrefl (ξ : DPath T) (q : ℝ × ℝ) : ¬ graphLT ξ q q := by
  rintro (h | ⟨_, h⟩) <;> exact lt_irrefl _ h

lemma graphLT_trans (ξ : DPath T) {a b c : ℝ × ℝ} (hab : graphLT ξ a b) (hbc : graphLT ξ b c) :
    graphLT ξ a c := by
  rcases hab with h1 | ⟨h1, h1'⟩ <;> rcases hbc with h2 | ⟨h2, h2'⟩
  · exact Or.inl (h1.trans h2)
  · exact Or.inl (h2 ▸ h1)
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr ⟨h1.trans h2, by rw [h1] at h1' ⊢; rw [h2] at h1' ⊢; exact h1'.trans (h2 ▸ h2')⟩

lemma graphLE_not_LT (ξ : DPath T) {a b : ℝ × ℝ} (hab : graphLE ξ a b) (hba : graphLT ξ b a) :
    False := by
  rcases hab with rfl | hab
  · exact graphLT_irrefl ξ a hba
  · exact graphLT_irrefl ξ a (graphLT_trans ξ hab hba)

/-- A continuous nondecreasing self-map of `[0,T]` fixing the endpoints. -/
structure IsReparam (T : ℝ) (f : ℝ → ℝ) : Prop where
  cont : ContinuousOn f (Icc 0 T)
  mono : MonotoneOn f (Icc 0 T)
  zero : f 0 = 0
  top : f T = T

lemma IsReparam.mapsTo {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    MapsTo f (Icc 0 T) (Icc 0 T) := by
  intro s hs
  constructor
  · rw [← hf.zero]; exact hf.mono ⟨le_rfl, hT⟩ hs hs.1
  · rw [← hf.top]; exact hf.mono hs ⟨hT, le_rfl⟩ hs.2

lemma IsReparam.image_eq {f : ℝ → ℝ} (hf : IsReparam T f) (hT : 0 ≤ T) :
    f '' Icc 0 T = Icc 0 T := by
  apply Subset.antisymm
  · rintro _ ⟨s, hs, rfl⟩; exact hf.mapsTo hT hs
  · have := intermediate_value_Icc hT hf.cont
    rwa [hf.zero, hf.top] at this

/-- Precomposing a parametrization with a reparametrization gives a parametrization. -/
lemma IsParam.comp {ξ : DPath T} {u t f : ℝ → ℝ} (hp : IsParam ξ u t) (hf : IsReparam T f)
    (hT : 0 ≤ T) : IsParam ξ (u ∘ f) (t ∘ f) := by
  obtain ⟨hu, ht, him, hmono⟩ := hp
  refine ⟨hu.comp hf.cont (hf.mapsTo hT), ht.comp hf.cont (hf.mapsTo hT), ?_, ?_⟩
  · rw [← him]; conv_rhs => rw [← hf.image_eq hT]
    rw [image_image]; rfl
  · intro s₁ hs₁ s₂ hs₂ hle
    exact hmono _ (hf.mapsTo hT hs₁) _ (hf.mapsTo hT hs₂) (hf.mono hs₁ hs₂ hle)

lemma supDist_comp_le {f u v : ℝ → ℝ} (hf : MapsTo f (Icc 0 T) (Icc 0 T)) :
    supDist T (u ∘ f) (v ∘ f) ≤ supDist T u v := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  exact le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |u s - v s|) (f s) (hf hs)

lemma supDist_triangle (f g k : ℝ → ℝ) :
    supDist T f k ≤ supDist T f g + supDist T g k := by
  unfold supDist
  refine iSup₂_le fun s hs => ?_
  calc ENNReal.ofReal |f s - k s| ≤ ENNReal.ofReal |f s - g s| + ENNReal.ofReal |g s - k s| := by
        rw [← ENNReal.ofReal_add (abs_nonneg _) (abs_nonneg _)]
        exact ENNReal.ofReal_le_ofReal (abs_sub_le _ _ _)
    _ ≤ _ := add_le_add
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |f s - g s|) s hs)
        (le_iSup₂ (f := fun s (_ : s ∈ Icc (0:ℝ) T) => ENNReal.ofReal |g s - k s|) s hs)

lemma supDist_congr {f f' g g' : ℝ → ℝ} (hf : ∀ s ∈ Icc (0:ℝ) T, f s = f' s)
    (hg : ∀ s ∈ Icc (0:ℝ) T, g s = g' s) : supDist T f g = supDist T f' g' := by
  unfold supDist
  refine iSup_congr fun s => iSup_congr fun hs => ?_
  rw [hf s hs, hg s hs]

lemma supDist_self (f : ℝ → ℝ) : supDist T f f = 0 := by
  unfold supDist; simp

/-- Factorization of any parametrization through a strictly increasing one. -/
lemma factor_through {ζ : DPath T} (hT : 0 < T) {Pu Pt : ℝ → ℝ} (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂))
    {v r : ℝ → ℝ} (hp : IsParam ζ v r) :
    ∃ f : ℝ → ℝ, IsReparam T f ∧ ∀ s ∈ Icc (0:ℝ) T, v s = Pu (f s) ∧ r s = Pt (f s) := by
  have hinj : ∀ σ₁ ∈ Icc (0:ℝ) T, ∀ σ₂ ∈ Icc (0:ℝ) T,
      (Pu σ₁, Pt σ₁) = (Pu σ₂, Pt σ₂) → σ₁ = σ₂ := by
    intro σ₁ h₁ σ₂ h₂ heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have := hstrict σ₁ h₁ σ₂ h₂ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
    · have := hstrict σ₂ h₂ σ₁ h₁ hlt; rw [heq] at this; exact graphLT_irrefl ζ _ this
  -- every point of `p` is hit by `P`
  have hex : ∀ s ∈ Icc (0:ℝ) T, ∃ σ ∈ Icc (0:ℝ) T, (Pu σ, Pt σ) = (v s, r s) := by
    intro s hs
    have : (v s, r s) ∈ extGraph ζ := by rw [← hp.2.2.1]; exact ⟨s, hs, rfl⟩
    rw [← hP.2.2.1] at this
    obtain ⟨σ, hσ, he⟩ := this
    exact ⟨σ, hσ, he⟩
  classical
  let f : ℝ → ℝ := fun s => if hs : s ∈ Icc (0:ℝ) T then (hex s hs).choose else 0
  have hfmem : ∀ s ∈ Icc (0:ℝ) T, f s ∈ Icc (0:ℝ) T := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.1
  have hfeq : ∀ s ∈ Icc (0:ℝ) T, (Pu (f s), Pt (f s)) = (v s, r s) := by
    intro s hs; simp only [f, dif_pos hs]; exact (hex s hs).choose_spec.2
  have hsurj : ∀ σ ∈ Icc (0:ℝ) T, ∃ s ∈ Icc (0:ℝ) T, f s = σ := by
    intro σ hσ
    have : (Pu σ, Pt σ) ∈ extGraph ζ := by rw [← hP.2.2.1]; exact ⟨σ, hσ, rfl⟩
    rw [← hp.2.2.1] at this
    obtain ⟨s, hs, he⟩ := this
    exact ⟨s, hs, hinj _ (hfmem s hs) _ hσ (by rw [hfeq s hs]; exact he)⟩
  have hmono : MonotoneOn f (Icc 0 T) := by
    intro s₁ hs₁ s₂ hs₂ hle
    by_contra hc
    push Not at hc
    have h1 := hstrict _ (hfmem s₂ hs₂) _ (hfmem s₁ hs₁) hc
    rw [hfeq s₁ hs₁, hfeq s₂ hs₂] at h1
    exact graphLE_not_LT ζ (hp.2.2.2 s₁ hs₁ s₂ hs₂ hle) h1
  have hT0 : (0:ℝ) ∈ Icc (0:ℝ) T := ⟨le_rfl, hT.le⟩
  have hTT : T ∈ Icc (0:ℝ) T := ⟨hT.le, le_rfl⟩
  have hzero : f 0 = 0 := by
    obtain ⟨s, hs, hfs⟩ := hsurj 0 hT0
    have := hmono hT0 hs hs.1
    exact le_antisymm (hfs ▸ this) (hfmem 0 hT0).1
  have htop : f T = T := by
    obtain ⟨s, hs, hfs⟩ := hsurj T hTT
    have := hmono hs hTT hs.2
    exact le_antisymm (hfmem T hTT).2 (hfs ▸ this)
  -- continuity via the closed embedding `P|[0,T]`
  have hcont : ContinuousOn f (Icc 0 T) := by
    let K := Icc (0:ℝ) T
    let e : K → ℝ × ℝ := fun σ => (Pu σ, Pt σ)
    have he : Continuous e :=
      (hP.1.prodMk hP.2.1).restrict
    have heinj : Function.Injective e := fun a b hab => Subtype.ext (hinj a a.2 b b.2 hab)
    have hemb := he.isClosedEmbedding heinj
    let g : K → K := fun s => ⟨f s, hfmem s s.2⟩
    have hg : Continuous g := by
      rw [hemb.isInducing.continuous_iff]
      have : e ∘ g = fun s : K => (v s, r s) := by
        funext s; exact hfeq s s.2
      rw [this]
      exact (hp.1.prodMk hp.2.1).restrict
    rw [continuousOn_iff_continuous_restrict]
    exact continuous_subtype_val.comp hg
  refine ⟨f, ⟨hcont, hmono, hzero, htop⟩, fun s hs => ?_⟩
  have := hfeq s hs
  simp only [Prod.mk.injEq] at this
  exact ⟨this.1.symm, this.2.symm⟩

section matching

variable {f f' : ℝ → ℝ}

/-- The matching set at level `y`. -/
def matchSet (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : Set ℝ :=
  {s ∈ Icc (max 0 (y - T)) (min T y) | f s ≤ f' (y - s)}

/-- The matching function `μ(y) = sup A_y`. -/
noncomputable def mu (T : ℝ) (f f' : ℝ → ℝ) (y : ℝ) : ℝ := sSup (matchSet T f f' y)

variable (hT : 0 < T) (hf : IsReparam T f) (hf' : IsReparam T f')
include hT hf hf'

lemma lo_mem {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : max 0 (y - T) ∈ matchSet T f f' y := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  refine ⟨⟨le_rfl, max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))⟩, ?_⟩
  rcases le_total y T with hyT | hyT
  · rw [max_eq_left (by linarith), sub_zero, hf.zero]
    exact (hmf' ⟨hy.1, hyT⟩).1
  · rw [max_eq_right (by linarith), show y - (y - T) = T by ring, hf'.top]
    exact (hmf ⟨by linarith, by linarith [hy.2]⟩).2

lemma mu_mem_Icc {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) :
    mu T f f' y ∈ Icc (max 0 (y - T)) (min T y) := by
  have hne : (matchSet T f f' y).Nonempty := ⟨_, lo_mem hT hf hf' hy⟩
  constructor
  · exact le_csSup ⟨min T y, fun x hx => hx.1.2⟩ (lo_mem hT hf hf' hy)
  · exact csSup_le hne (fun x hx => hx.1.2)

lemma mu_ge {y s : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hs : s ∈ matchSet T f f' y) :
    s ≤ mu T f f' y :=
  le_csSup ⟨min T y, fun x hx => hx.1.2⟩ hs

lemma mu_eq {y : ℝ} (hy : y ∈ Icc 0 (2 * T)) : f (mu T f f' y) = f' (y - mu T f f' y) := by
  have hy1 := hy.1; have hy2 := hy.2
  have hmf := hf.mapsTo hT.le
  have hmf' := hf'.mapsTo hT.le
  set a := max 0 (y - T)
  set b := min T y
  have hab : a ≤ b := max_le (le_min hT.le hy.1) (le_min (by linarith) (by linarith))
  have hsub : ∀ s ∈ Icc a b, s ∈ Icc 0 T ∧ y - s ∈ Icc 0 T := by
    intro s hs
    refine ⟨⟨le_trans (le_max_left _ _) hs.1, le_trans hs.2 (min_le_left _ _)⟩,
      ⟨by linarith [hs.2, min_le_right T y], by linarith [hs.1, le_max_right 0 (y - T)]⟩⟩
  -- `g s = f' (y - s) - f s` is continuous and antitone on `[a,b]`
  set g : ℝ → ℝ := fun s => f' (y - s) - f s
  have hgc : ContinuousOn g (Icc a b) := by
    apply ContinuousOn.sub
    · exact hf'.cont.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs => (hsub s hs).2)
    · exact hf.cont.mono (fun s hs => (hsub s hs).1)
  have hganti : ∀ s ∈ Icc a b, ∀ s' ∈ Icc a b, s ≤ s' → g s' ≤ g s := by
    intro s hs s' hs' hle
    have h1 := hf.mono (hsub s hs).1 (hsub s' hs').1 hle
    have h2 := hf'.mono (hsub s' hs').2 (hsub s hs).2 (by linarith)
    simp only [g]; linarith
  have hga : 0 ≤ g a := by
    have := (lo_mem hT hf hf' hy).2; simp only [g]; linarith
  have hgb : g b ≤ 0 := by
    simp only [g]
    rcases le_total T y with hTy | hTy
    · rw [show b = T from min_eq_left hTy, hf.top]
      have hyT : y - T ∈ Icc (0:ℝ) T := ⟨by linarith, by linarith⟩
      have := (hmf' hyT).2; linarith
    · rw [show b = y from min_eq_right hTy, sub_self, hf'.zero]
      have := (hmf ⟨hy.1, hTy⟩).1; linarith
  obtain ⟨c, hc, hgc0⟩ := intermediate_value_Icc' hab hgc ⟨hgb, hga⟩
  have hμ := mu_mem_Icc hT hf hf' hy
  have hcmem : c ∈ matchSet T f f' y := ⟨hc, by simp only [g] at hgc0; linarith⟩
  have hcμ := mu_ge hT hf hf' hy hcmem
  -- `μ` belongs to the (closed) matching set
  have hclosed : IsClosed (matchSet T f f' y) := by
    have : matchSet T f f' y = Icc a b ∩ g ⁻¹' (Ici 0) := by
      ext s; simp only [matchSet, mem_setOf_eq, mem_inter_iff, mem_preimage, mem_Ici, g]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
      · rintro ⟨h1, h2⟩; exact ⟨h1, by linarith⟩
    rw [this]; exact hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hμmem : mu T f f' y ∈ matchSet T f f' y :=
    hclosed.csSup_mem ⟨_, lo_mem hT hf hf' hy⟩ ⟨min T y, fun x hx => hx.1.2⟩
  have h1 := hganti c hc _ hμ hcμ
  have h2 := hμmem.2
  simp only [g] at h1 hgc0
  linarith

lemma mu_mono {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y ≤ mu T f f' y' := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  by_cases hc : y' - T ≤ mu T f f' y
  · apply mu_ge hT hf hf' hy'
    refine ⟨⟨max_le (le_trans (le_max_left _ _) hμ.1) hc,
      le_min (le_trans hμ.2 (min_le_left _ _)) (le_trans hμ.2 (le_trans (min_le_right _ _) hle))⟩, ?_⟩
    have hs : mu T f f' y ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ.1, le_trans hμ.2 (min_le_left _ _)⟩
    rw [mu_eq hT hf hf' hy]
    apply hf'.mono ⟨by linarith [hμ.2, min_le_right T y], by linarith [hμ.1, le_max_right 0 (y - T)]⟩
      ⟨by linarith [hμ.2, min_le_right T y], by linarith⟩ (by linarith)
  · push Not at hc
    linarith [hμ'.1, le_max_right 0 (y' - T)]

lemma mu_lip {y y' : ℝ} (hy : y ∈ Icc 0 (2 * T)) (hy' : y' ∈ Icc 0 (2 * T)) (hle : y ≤ y') :
    mu T f f' y' ≤ mu T f f' y + (y' - y) := by
  have hμ := mu_mem_Icc hT hf hf' hy
  have hμ' := mu_mem_Icc hT hf hf' hy'
  set s := mu T f f' y' - (y' - y)
  by_cases hs0 : s < 0
  · linarith [hμ.1, le_max_left 0 (y - T)]
  push Not at hs0
  have hsT : y - T ≤ s := by linarith [hμ'.1, le_max_right 0 (y' - T)]
  have hsb : s ≤ min T y := le_min (by linarith [hμ'.2, min_le_left T y'])
    (by linarith [hμ'.2, min_le_right T y'])
  have hsmem : s ∈ matchSet T f f' y := by
    refine ⟨⟨max_le hs0 hsT, hsb⟩, ?_⟩
    have hμ'01 : mu T f f' y' ∈ Icc 0 T :=
      ⟨le_trans (le_max_left _ _) hμ'.1, le_trans hμ'.2 (min_le_left _ _)⟩
    have h1 := hf.mono ⟨hs0, le_trans hsb (min_le_left _ _)⟩ hμ'01 (by linarith)
    have h2 := mu_eq hT hf hf' hy'
    have : y - s = y' - mu T f f' y' := by ring
    rw [this]; linarith
  have := mu_ge hT hf hf' hy hsmem
  linarith

/-- Two reparametrizations can be matched by two further reparametrizations. -/
lemma match_reparam :
    ∃ l₁ l₂ : ℝ → ℝ, IsReparam T l₁ ∧ IsReparam T l₂ ∧
      ∀ x ∈ Icc (0:ℝ) T, f (l₁ x) = f' (l₂ x) := by
  have h2 : ∀ x ∈ Icc (0:ℝ) T, 2 * x ∈ Icc 0 (2 * T) :=
    fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hlipabs : ∀ x ∈ Icc (0:ℝ) T, ∀ x' ∈ Icc (0:ℝ) T,
      |mu T f f' (2 * x') - mu T f f' (2 * x)| ≤ 2 * |x' - x| := by
    intro x hx x' hx'
    rcases le_total x x' with hle | hle
    · have a1 := mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
      rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith
    · have a1 := mu_mono hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      have a2 := mu_lip hT hf hf' (h2 x' hx') (h2 x hx) (by linarith)
      rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith
  have hcont : ContinuousOn (fun x => mu T f f' (2 * x)) (Icc 0 T) := by
    intro x hx
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε / 2, half_pos hε, fun x' hx' hd => ?_⟩
    rw [Real.dist_eq] at hd ⊢
    have := hlipabs x hx x' hx'
    linarith
  have hT0 : (0:ℝ) ∈ Icc 0 (2 * T) := ⟨le_rfl, by linarith⟩
  have h2T : 2 * T ∈ Icc 0 (2 * T) := ⟨by linarith, le_rfl⟩
  have hμ0 : mu T f f' (2 * 0) = 0 := by
    have := mu_mem_Icc hT hf hf' (show 2 * (0:ℝ) ∈ Icc 0 (2 * T) by simpa using hT0)
    have h1 : max 0 (2 * (0:ℝ) - T) = 0 := by rw [max_eq_left]; linarith
    have h2 : min T (2 * (0:ℝ)) = 0 := by rw [min_eq_right] <;> linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  have hμT : mu T f f' (2 * T) = T := by
    have := mu_mem_Icc hT hf hf' h2T
    have h1 : max 0 (2 * T - T) = T := by rw [max_eq_right] <;> linarith
    have h2 : min T (2 * T) = T := by rw [min_eq_left]; linarith
    rw [h1, h2] at this; exact le_antisymm this.2 this.1
  refine ⟨fun x => mu T f f' (2 * x), fun x => 2 * x - mu T f f' (2 * x), ⟨hcont, ?_, hμ0, hμT⟩,
    ⟨(continuousOn_const.mul continuousOn_id).sub hcont, ?_, ?_, ?_⟩, ?_⟩
  · intro x hx x' hx' hle
    exact mu_mono hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
  · intro x hx x' hx' hle
    have := mu_lip hT hf hf' (h2 x hx) (h2 x' hx') (by linarith)
    linarith
  · show 2 * 0 - mu T f f' (2 * 0) = 0
    rw [hμ0]; ring
  · show 2 * T - mu T f f' (2 * T) = T
    rw [hμT]; ring
  · intro x hx
    exact mu_eq hT hf hf' (h2 x hx)

end matching

lemma dM1_le_of_param {ξ ζ : DPath T} {u t v r : ℝ → ℝ} (hp : IsParam ξ u t) (hq : IsParam ζ v r) :
    dM1 ξ ζ ≤ supDist T u v + supDist T t r := by
  unfold dM1
  exact iInf_le_of_le u <| iInf_le_of_le t <| iInf_le_of_le v <| iInf_le_of_le r <|
    iInf_le_of_le hp <| iInf_le_of_le hq le_rfl

/-- `d(ξ,ξ) = 0` as soon as `ξ` has a parametrization. -/
lemma dM1_self_of_param {ξ : DPath T} {u t : ℝ → ℝ} (hp : IsParam ξ u t) : dM1 ξ ξ = 0 :=
  le_antisymm (by simpa [supDist_self] using dM1_le_of_param hp hp) (zero_le)

/-- The triangle inequality, as soon as the middle path has a strictly increasing
parametrization. -/
lemma dM1_triangle_of_strict (hT : 0 < T) {ξ ζ η : DPath T} {Pu Pt : ℝ → ℝ}
    (hP : IsParam ζ Pu Pt)
    (hstrict : ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
      graphLT ζ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂)) :
    dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  have core : ∀ u1 t1 v1 r1 v2 r2 w2 q2 : ℝ → ℝ, IsParam ξ u1 t1 → IsParam ζ v1 r1 →
      IsParam ζ v2 r2 → IsParam η w2 q2 →
      dM1 ξ η ≤ (supDist T u1 v1 + supDist T t1 r1) + (supDist T v2 w2 + supDist T r2 q2) := by
    intro u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
    obtain ⟨f1, hf1, hf1e⟩ := factor_through hT hP hstrict hq1
    obtain ⟨f2, hf2, hf2e⟩ := factor_through hT hP hstrict hq2
    obtain ⟨l1, l2, hl1, hl2, hl⟩ := match_reparam hT hf1 hf2
    have hm1 := hl1.mapsTo hT.le
    have hm2 := hl2.mapsTo hT.le
    have hv : ∀ x ∈ Icc (0:ℝ) T, (v1 ∘ l1) x = (v2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).1, (hf2e _ (hm2 hx)).1, hl x hx]
    have hr : ∀ x ∈ Icc (0:ℝ) T, (r1 ∘ l1) x = (r2 ∘ l2) x := by
      intro x hx
      simp only [Function.comp]
      rw [(hf1e _ (hm1 hx)).2, (hf2e _ (hm2 hx)).2, hl x hx]
    have hcomp := dM1_le_of_param (hp1.comp hl1 hT.le) (hp2.comp hl2 hT.le)
    have e1 : supDist T (u1 ∘ l1) (w2 ∘ l2) ≤ supDist T u1 v1 + supDist T v2 w2 := by
      calc supDist T (u1 ∘ l1) (w2 ∘ l2)
          ≤ supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v1 ∘ l1) (w2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (u1 ∘ l1) (v1 ∘ l1) + supDist T (v2 ∘ l2) (w2 ∘ l2) := by
            rw [supDist_congr hv (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    have e2 : supDist T (t1 ∘ l1) (q2 ∘ l2) ≤ supDist T t1 r1 + supDist T r2 q2 := by
      calc supDist T (t1 ∘ l1) (q2 ∘ l2)
          ≤ supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r1 ∘ l1) (q2 ∘ l2) := supDist_triangle _ _ _
        _ = supDist T (t1 ∘ l1) (r1 ∘ l1) + supDist T (r2 ∘ l2) (q2 ∘ l2) := by
            rw [supDist_congr hr (fun _ _ => rfl)]
        _ ≤ _ := add_le_add (supDist_comp_le hm1) (supDist_comp_le hm2)
    calc dM1 ξ η ≤ _ := hcomp
      _ ≤ (supDist T u1 v1 + supDist T v2 w2) + (supDist T t1 r1 + supDist T r2 q2) :=
          add_le_add e1 e2
      _ = _ := by ring
  unfold dM1
  simp only [ENNReal.iInf_add, ENNReal.add_iInf, le_iInf_iff]
  intro v2 r2 w2 q2 hq2 hp2 u1 t1 v1 r1 hp1 hq1
  have := core u1 t1 v1 r1 v2 r2 w2 q2 hp1 hq1 hq2 hp2
  unfold dM1 at this
  exact this

end ReflectedRWLDP.SamplePath

end Sec_ParamTri

section Sec_ParamExist

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

/-- Small jumps near any time. -/
lemma jump_small_near (ξ : DPath T) {t : ℝ} (ht : t ∈ Icc (0:ℝ) T) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε := by
  obtain ⟨δr, hδr, hR⟩ := GoodClock.right_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  obtain ⟨δl, hδl, hL⟩ := GoodClock.left_ctrl ξ ht (by positivity : (0:ℝ) < ε / 3)
  refine ⟨min δr δl, lt_min hδr hδl, fun s hs hne hd => ?_⟩
  have hd1 : |s - t| < δr := lt_of_lt_of_le hd (min_le_left _ _)
  have hd2 : |s - t| < δl := lt_of_lt_of_le hd (min_le_right _ _)
  rw [abs_lt] at hd1 hd2
  unfold jump
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · obtain ⟨h1, h2⟩ := hL s ⟨hs.1, hlt⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - leftLim0 ξ t| + |leftLim0 ξ s - leftLim0 ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith
  · obtain ⟨h1, h2⟩ := hR s ⟨hgt, hs.2⟩ (by linarith)
    calc |ξ s - leftLim0 ξ s| ≤ |ξ s - ξ t| + |leftLim0 ξ s - ξ t| := by
          rw [abs_sub_comm (leftLim0 ξ s)]; exact abs_sub_le _ _ _
      _ < ε := by linarith

lemma countable_bigJumps (ξ : DPath T) {ε : ℝ} (hε : 0 < ε) :
    {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}.Countable := by
  set S := {t ∈ Icc (0:ℝ) T | ε ≤ |jump ξ t|}
  have hδ : ∀ t ∈ S, ∃ δ > 0, ∀ s ∈ Icc (0:ℝ) T, s ≠ t → |s - t| < δ → |jump ξ s| < ε :=
    fun t ht => jump_small_near ξ ht.1 hε
  choose! δ hδpos hδprop using hδ
  have hq : ∀ t ∈ S, ∃ q : ℚ, t - δ t < q ∧ (q : ℝ) < t := by
    intro t ht
    exact exists_rat_btwn (by linarith [hδpos t ht])
  choose! q hq1 using hq
  refine MapsTo.countable_of_injOn (mapsTo_univ q S) ?_ countable_univ
  intro t ht t' ht' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t' ht' t ht.1 hne (by rw [abs_lt]; constructor <;> linarith [h1.2, h2.1])
    linarith [ht.2]
  · have h1 := hq1 t ht
    have h2 := hq1 t' ht'
    rw [heq] at h1
    have := hδprop t ht t' ht'.1 (Ne.symm hne) (by rw [abs_lt]; constructor <;> linarith [h1.1, h2.2])
    linarith [ht'.2]

lemma countable_jumps (ξ : DPath T) : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}.Countable := by
  have : {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0} =
      ⋃ n : ℕ, {t ∈ Icc (0:ℝ) T | 1 / ((n:ℝ) + 1) ≤ |jump ξ t|} := by
    ext t
    simp only [mem_setOf_eq, mem_iUnion]
    constructor
    · rintro ⟨ht, hj⟩
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt (abs_pos.mpr hj)
      exact ⟨n, ht, hn.le⟩
    · rintro ⟨n, ht, hn⟩
      refine ⟨ht, fun hj => ?_⟩
      rw [hj, abs_zero] at hn
      have : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
      linarith
  rw [this]
  exact countable_iUnion fun n => countable_bigJumps ξ (by positivity)

/-- Summable positive weights on the jump set. -/
lemma exists_weight (ξ : DPath T) :
    ∃ w : ℝ → ℝ, Summable w ∧ (∀ t, 0 ≤ w t) ∧
      ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0) := by
  set J := {t ∈ Icc (0:ℝ) T | jump ξ t ≠ 0}
  have hJ := countable_jumps ξ
  letI : Encodable J := hJ.toEncodable
  classical
  let w0 : ℝ → ℝ := fun t => if h : t ∈ J then (1 / 2 : ℝ) ^ (Encodable.encode (⟨t, h⟩ : J)) else 0
  refine ⟨J.indicator w0, ?_, ?_, ?_⟩
  · rw [← summable_subtype_iff_indicator]
    have : (w0 ∘ Subtype.val : J → ℝ) = fun j : J => (1 / 2 : ℝ) ^ (Encodable.encode j) := by
      funext j; simp only [Function.comp, w0, dif_pos j.2]
    rw [this]
    exact summable_geometric_two.comp_injective Encodable.encode_injective
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]; positivity
    · rw [indicator_of_notMem h]
  · intro t
    by_cases h : t ∈ J
    · rw [indicator_of_mem h]; simp only [w0, dif_pos h]
      exact ⟨fun _ => h, fun _ => by positivity⟩
    · rw [indicator_of_notMem h]
      exact ⟨fun h' => absurd h' (lt_irrefl 0), fun h' => absurd h' h⟩

/-- The weighted clock `G(t) = t + ∑_{j ≤ t} w(j)`. -/
noncomputable def wClock (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iic t).indicator w j

/-- Its left limit `G(t-) = t + ∑_{j < t} w(j)`. -/
noncomputable def wClockLeft (w : ℝ → ℝ) (t : ℝ) : ℝ := t + ∑' j, (Iio t).indicator w j

lemma goodClock_of_weight (ξ : DPath T) (hT : 0 < T) {w : ℝ → ℝ} (hw : Summable w)
    (hw0 : ∀ t, 0 ≤ w t) (hwpos : ∀ t, (0 < w t ↔ t ∈ Icc (0:ℝ) T ∧ jump ξ t ≠ 0)) :
    GoodClock ξ (wClock w) (wClockLeft w) := by
  have hsum : ∀ A : Set ℝ, Summable (A.indicator w) := fun A => hw.indicator A
  have hind0 : ∀ A : Set ℝ, ∀ j, 0 ≤ A.indicator w j := fun A j => indicator_nonneg (fun j _ => hw0 j) j
  have hmonoind : ∀ A B : Set ℝ, A ⊆ B → ∑' j, A.indicator w j ≤ ∑' j, B.indicator w j :=
    fun A B hAB => (hsum A).tsum_le_tsum (fun j => indicator_le_indicator_of_subset hAB
      (fun j => hw0 j) j) (hsum B)
  have hbound : ∀ A : Set ℝ, ∀ j, ‖A.indicator w j‖ ≤ w j := by
    intro A j
    rw [Real.norm_eq_abs, abs_of_nonneg (hind0 A j)]
    exact indicator_le_self' (fun j _ => hw0 j) j
  -- right-continuity of the sum
  have hrc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[Ici t] t)
      (𝓝 (∑' j, (Iic t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases le_or_gt k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_mem (show k ∈ Iic t from hkt),
        indicator_of_mem (show k ∈ Iic s from le_trans hkt hs)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [nhdsWithin_le_nhds (Iio_mem_nhds hkt)] with s hs
      rw [indicator_of_notMem (fun h => (not_le.mpr hkt) (mem_Iic.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr hs) (mem_Iic.mp h))]
  have hlc : ∀ t, Tendsto (fun s => ∑' j, (Iic s).indicator w j) (𝓝[<] t)
      (𝓝 (∑' j, (Iio t).indicator w j)) := by
    intro t
    refine tendsto_tsum_of_dominated_convergence hw (fun k => ?_)
      (Eventually.of_forall fun s k => hbound _ k)
    rcases lt_or_ge k t with hkt | hkt
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hkt] with s hs
      rw [indicator_of_mem (show k ∈ Iio t from hkt),
        indicator_of_mem (show k ∈ Iic s from hs.1.le)]
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      rw [indicator_of_notMem (fun h => (not_lt.mpr hkt) (mem_Iio.mp h)),
        indicator_of_notMem (fun h => (not_le.mpr (lt_of_lt_of_le hs hkt)) (mem_Iic.mp h))]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Gm0
    unfold wClockLeft
    rw [zero_add]
    have : ∀ j, (Iio (0:ℝ)).indicator w j = 0 := by
      intro j
      by_cases hj : j < 0
      · rw [indicator_of_mem (mem_Iio.mpr hj)]
        by_contra hne
        have := (hwpos j).mp (lt_of_le_of_ne (hw0 j) (Ne.symm hne))
        linarith [this.1.1]
      · rw [indicator_of_notMem (fun h => hj (mem_Iio.mp h))]
    simp [this]
  · -- G0
    unfold wClock; rw [zero_add]; exact tsum_nonneg (hind0 _)
  · -- grow
    intro s hs t ht hst
    unfold wClock
    have := hmonoind (Iic s) (Iic t) (Iic_subset_Iic.mpr hst)
    linarith
  · -- rc
    intro t ht
    unfold wClock
    exact (continuousWithinAt_id).add (hrc t)
  · -- Gm_ge
    intro t ht s hs
    unfold wClock wClockLeft
    have := hmonoind (Iic s) (Iio t) (Iic_subset_Iio.mpr hs.2)
    linarith [hs.2]
  · -- Gm_approx
    intro t ht ε hε
    have hlim : Tendsto (wClock w) (𝓝[<] t) (𝓝 (wClockLeft w t)) := by
      unfold wClock wClockLeft
      exact (tendsto_id.mono_left nhdsWithin_le_nhds).add (hlc t)
    have hev : ∀ᶠ s in 𝓝[<] t, wClockLeft w t - ε < wClock w s ∧ s ∈ Ico 0 t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      filter_upwards [Ioo_mem_nhdsLT ht.1] with s hs
      exact ⟨hs.1.le, hs.2⟩
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    exact ⟨s, hs2, hs1⟩
  · -- jump_iff
    intro t ht
    have hsplit : ∀ j, (Iic t).indicator w j = (Iio t).indicator w j + (if j = t then w t else 0) := by
      intro j
      rcases lt_trichotomy j t with hjt | hjt | hjt
      · rw [indicator_of_mem (show j ∈ Iic t from hjt.le), indicator_of_mem (show j ∈ Iio t from hjt),
          if_neg hjt.ne, add_zero]
      · subst hjt
        rw [indicator_of_mem (mem_Iic.mpr le_rfl),
          indicator_of_notMem (fun h => lt_irrefl j (mem_Iio.mp h)), if_pos rfl, zero_add]
      · rw [indicator_of_notMem (fun h => (not_le.mpr hjt) (mem_Iic.mp h)),
          indicator_of_notMem (fun h => (not_lt.mpr hjt.le) (mem_Iio.mp h)), if_neg hjt.ne', add_zero]
    have hsumeq : ∑' j, (Iic t).indicator w j = ∑' j, (Iio t).indicator w j + w t := by
      rw [tsum_congr hsplit, (hsum _).tsum_add (summable_of_ne_finset_zero (s := {t})
        (fun j hj => by rw [Finset.mem_singleton] at hj; rw [if_neg hj])), tsum_ite_eq]
    unfold wClock wClockLeft
    rw [hsumeq]
    constructor
    · intro h; have := (hwpos t).mp (by linarith); exact this.2
    · intro h; have := (hwpos t).mpr ⟨ht, h⟩; linarith

/-- Every path of `𝔻[0,T]` has a strictly increasing parametrization. -/
lemma exists_strict_param (ξ : DPath T) (hT : 0 < T) :
    ∃ Pu Pt : ℝ → ℝ, IsParam ξ Pu Pt ∧
      ∀ s₁ ∈ Icc (0:ℝ) T, ∀ s₂ ∈ Icc (0:ℝ) T, s₁ < s₂ →
        graphLT ξ (Pu s₁, Pt s₁) (Pu s₂, Pt s₂) := by
  obtain ⟨w, hw, hw0, hwpos⟩ := exists_weight ξ
  exact ⟨_, _, GoodClock.clock_param (goodClock_of_weight ξ hT hw hw0 hwpos) hT⟩

theorem dM1_pseudoMetric' (T : ℝ) (hT : 0 < T) :
    (∀ ξ : DPath T, dM1 ξ ξ = 0) ∧
      ∀ ξ ζ η : DPath T, dM1 ξ η ≤ dM1 ξ ζ + dM1 ζ η := by
  refine ⟨fun ξ => ?_, fun ξ ζ η => ?_⟩
  · obtain ⟨Pu, Pt, hP, -⟩ := exists_strict_param ξ hT
    exact dM1_self_of_param hP
  · obtain ⟨Pu, Pt, hP, hs⟩ := exists_strict_param ζ hT
    exact dM1_triangle_of_strict hT hP hs

end ReflectedRWLDP.SamplePath

end Sec_ParamExist

section Sec_MonoGrid

open Set Filter Topology
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {T : ℝ}

lemma leftLim0_mono_bounds (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) {t : ℝ}
    (ht : t ∈ Ioc (0:ℝ) T) :
    (∀ s ∈ Ico (0:ℝ) t, ξ s ≤ leftLim0 ξ t) ∧ leftLim0 ξ t ≤ ξ t ∧
      Tendsto ξ (𝓝[<] t) (𝓝 (leftLim0 ξ t)) := by
  obtain ⟨l, hl⟩ := ξ.2.2.1 t ht
  have hL : leftLim0 ξ t = l := by
    unfold leftLim0; rw [if_neg (ne_of_gt ht.1)]; exact leftLim_eq_of_tendsto hl
  rw [hL]
  refine ⟨fun s hs => ?_, ?_, hl⟩
  · apply ge_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT hs.2] with r hr
    exact hmono ⟨hs.1, by linarith [hs.2, ht.2]⟩ ⟨by linarith [hs.1, hr.1], by linarith [hr.2, ht.2]⟩
      hr.1.le
  · apply le_of_tendsto hl
    filter_upwards [Ioo_mem_nhdsLT ht.1] with r hr
    exact hmono ⟨hr.1.le, by linarith [hr.2, ht.2]⟩ ⟨ht.1.le, ht.2⟩ hr.2.le

/-- The clock `G(t) = t + ξ(t)` of a nondecreasing path with `ξ(0) ≥ 0`. -/
lemma goodClock_mono (ξ : DPath T) (hmono : MonotoneOn ξ (Icc 0 T)) (h0 : 0 ≤ ξ 0) :
    GoodClock ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [leftLim0]
  · simpa using h0
  · intro s hs t ht hst
    have := hmono hs ht hst
    linarith
  · intro t ht
    exact (continuousWithinAt_id).add (ξ.2.1 t ht)
  · intro t ht s hs
    have := (leftLim0_mono_bounds ξ hmono ht).1 s hs
    linarith [hs.2]
  · intro t ht ε hε
    have hlim := (leftLim0_mono_bounds ξ hmono ht).2.2
    have hev : ∀ᶠ s in 𝓝[<] t, leftLim0 ξ t - ε / 2 < ξ s ∧ s ∈ Ioo (max 0 (t - ε / 2)) t := by
      refine (hlim.eventually (lt_mem_nhds (by linarith))).and ?_
      exact Ioo_mem_nhdsLT (max_lt ht.1 (by linarith))
    obtain ⟨s, hs1, hs2⟩ := hev.exists
    refine ⟨s, ⟨le_trans (le_max_left _ _) hs2.1.le, hs2.2⟩, ?_⟩
    linarith [le_max_right 0 (t - ε / 2), hs2.1]
  · intro t ht
    have hle : leftLim0 ξ t ≤ ξ t := by
      rcases eq_or_lt_of_le ht.1 with h | h
      · subst h; simpa [leftLim0] using h0
      · exact (leftLim0_mono_bounds ξ hmono ⟨h, ht.2⟩).2.1
    simp only [jump]
    constructor
    · intro h; intro h'; linarith
    · intro h
      rcases eq_or_lt_of_le hle with h' | h'
      · exact absurd (by linarith) h
      · linarith

/-- For the monotone clock, the space and time coordinates add up to the clock value. -/
lemma mono_uP_add_tau (ξ : DPath T) (hT : 0 ≤ T) (hmono : MonotoneOn ξ (Icc 0 T))
    (h0 : 0 ≤ ξ 0) {σ : ℝ} (hσ : σ ∈ Icc 0 (T + ξ T)) :
    GoodClock.uP ξ (fun t => t + ξ t) (fun t => t + leftLim0 ξ t) σ +
      GoodClock.tau T (fun t => t + ξ t) σ = σ := by
  have h := goodClock_mono ξ hmono h0
  set τ := GoodClock.tau T (fun t => t + ξ t) σ
  have h1 : τ + leftLim0 ξ τ ≤ σ := GoodClock.Gm_tau_le h hT hσ.1 hσ.2
  have h2 : σ ≤ τ + ξ τ := GoodClock.le_G_tau h hT hσ.2
  unfold GoodClock.uP GoodClock.frac jump
  rw [← show τ = GoodClock.tau T (fun t => t + ξ t) σ from rfl]
  simp only
  rcases eq_or_ne (ξ τ - leftLim0 ξ τ) 0 with h3 | h3
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = 0 := by linarith
    rw [this, div_zero, zero_mul]
    linarith
  · have : (τ + ξ τ - (τ + leftLim0 ξ τ)) = ξ τ - leftLim0 ξ τ := by ring
    rw [this, div_mul_cancel₀ _ h3]
    ring

/-- Two nondecreasing paths that agree at `0` and, to the right of every time `t`, at some time
within distance `h`, are within `M₁′` distance `2h`. -/
theorem dM1_le_of_grid (ξ ζ : DPath T) (hT : 0 < T) (hξm : MonotoneOn ξ (Icc 0 T))
    (hζm : MonotoneOn ζ (Icc 0 T)) (hξ0 : 0 ≤ ξ 0) (hζ0 : 0 ≤ ζ 0) {h : ℝ} (hh : 0 ≤ h)
    (h00 : ξ 0 = ζ 0)
    (hbr : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ξ b = ζ b) :
    dM1 ξ ζ ≤ ENNReal.ofReal (2 * h) := by
  set Gξ : ℝ → ℝ := fun t => t + ξ t
  set Gζ : ℝ → ℝ := fun t => t + ζ t
  have cξ := goodClock_mono ξ hξm hξ0
  have cζ := goodClock_mono ζ hζm hζ0
  have hTT : ξ T = ζ T := by
    obtain ⟨b, hb, -, hbe⟩ := hbr T ⟨hT, le_rfl⟩
    rwa [le_antisymm hb.2 hb.1] at hbe
  have hGT : Gξ T = Gζ T := by simp only [Gξ, Gζ, hTT]
  -- comparison of the two time changes
  have key : ∀ (α β : DPath T), MonotoneOn α (Icc 0 T) → MonotoneOn β (Icc 0 T) → 0 ≤ α 0 →
      0 ≤ β 0 → α 0 = β 0 → (∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ α b = β b) →
      ∀ σ ∈ Icc 0 (T + α T),
        GoodClock.tau T (fun t => t + β t) σ ≤ GoodClock.tau T (fun t => t + α t) σ + h := by
    intro α β hαm hβm hα0 hβ0 hab0 hbrab σ hσ
    have cα := goodClock_mono α hαm hα0
    have cβ := goodClock_mono β hβm hβ0
    set t := GoodClock.tau T (fun t => t + α t) σ
    have htmem : t ∈ Icc 0 T := GoodClock.tau_mem cα hT.le hσ.2
    have hσt : σ ≤ t + α t := GoodClock.le_G_tau cα hT.le hσ.2
    rcases eq_or_lt_of_le htmem.1 with h0 | hpos
    · have : σ ≤ 0 + β 0 := by rw [← hab0]; rw [← h0] at hσt; exact hσt
      have := GoodClock.tau_le cβ hT.le ⟨le_rfl, hT.le⟩ this
      rw [← h0]; linarith
    · obtain ⟨b, hb, hbt, hbe⟩ := hbrab t ⟨hpos, htmem.2⟩
      have h1 : σ ≤ b + β b := by
        have := GoodClock.G_mono cα htmem ⟨by linarith [hb.1], hb.2⟩ hb.1
        rw [← hbe]; linarith
      have := GoodClock.tau_le cβ hT.le ⟨by linarith [hb.1], hb.2⟩ h1
      linarith
  have hbr' : ∀ t ∈ Ioc (0:ℝ) T, ∃ b ∈ Icc t T, b ≤ t + h ∧ ζ b = ξ b := by
    intro t ht; obtain ⟨b, hb, h1, h2⟩ := hbr t ht; exact ⟨b, hb, h1, h2.symm⟩
  have hτ : ∀ σ ∈ Icc 0 (T + ξ T),
      |GoodClock.tau T Gξ σ - GoodClock.tau T Gζ σ| ≤ h := by
    intro σ hσ
    have e1 := key ξ ζ hξm hζm hξ0 hζ0 h00 hbr σ hσ
    have e2 := key ζ ξ hζm hξm hζ0 hξ0 h00.symm hbr' σ (by rw [← hTT]; exact hσ)
    rw [abs_le]; constructor <;> linarith
  -- the two clock parametrizations
  obtain ⟨pξ, -⟩ := GoodClock.clock_param cξ hT
  obtain ⟨pζ, -⟩ := GoodClock.clock_param cζ hT
  have hc : 0 < (T + ξ T) / T :=
    div_pos (by linarith [hξm ⟨le_rfl, hT.le⟩ ⟨hT.le, le_rfl⟩ hT.le]) hT
  have hσmem : ∀ s ∈ Icc (0:ℝ) T, s * ((T + ξ T) / T) ∈ Icc 0 (T + ξ T) := by
    intro s hs
    refine ⟨mul_nonneg hs.1 hc.le, ?_⟩
    calc s * ((T + ξ T) / T) ≤ T * ((T + ξ T) / T) := mul_le_mul_of_nonneg_right hs.2 hc.le
      _ = T + ξ T := by field_simp
  have hle := dM1_le_of_param pξ pζ
  refine le_trans hle ?_
  rw [two_mul, ENNReal.ofReal_add hh hh]
  apply add_le_add
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pu]
    rw [← hTT]
    have a1 := mono_uP_add_tau ξ hT.le hξm hξ0 (hσmem s hs)
    have a2 := mono_uP_add_tau ζ hT.le hζm hζ0 (show s * ((T + ξ T) / T) ∈ Icc 0 (T + ζ T) by
      rw [← hTT]; exact hσmem s hs)
    have a3 := hτ _ (hσmem s hs)
    rw [abs_le] at a3 ⊢
    constructor <;> linarith [a3.1, a3.2]
  · unfold supDist
    refine iSup₂_le fun s hs => ENNReal.ofReal_le_ofReal ?_
    simp only [GoodClock.Pt]
    rw [← hTT]
    exact hτ _ (hσmem s hs)

end ReflectedRWLDP.SamplePath

end Sec_MonoGrid

section Sec_Lemma38

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Step paths -/

lemma stepPath_apply (n : ℕ) (h : ℕ → ℝ) (t : ℝ) :
    (stepPath n h : ℝ → ℝ) t = h ⌊(n : ℝ) * clamp01 t⌋₊ := rfl

lemma clamp01_of_mem {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : clamp01 t = t := by
  unfold clamp01; rw [min_eq_left ht.2, max_eq_right ht.1]

lemma floor_grid {n k : ℕ} (hn : 1 ≤ n) (hk : k ≤ n) :
    ⌊(n : ℝ) * clamp01 ((k : ℝ) / n)⌋₊ = k := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have hmem : (k : ℝ) / n ∈ Icc (0:ℝ) 1 :=
    ⟨by positivity, by rw [div_le_one hnpos]; exact_mod_cast hk⟩
  rw [clamp01_of_mem hmem, mul_div_cancel₀ _ hnpos.ne', Nat.floor_natCast]

lemma floor_le_n {n : ℕ} {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : ⌊(n : ℝ) * clamp01 t⌋₊ ≤ n := by
  rw [clamp01_of_mem ht]
  apply Nat.floor_le_of_le
  calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 (Nat.cast_nonneg n)
    _ = n := mul_one _

lemma stepPath_monotoneOn {n : ℕ} {h : ℕ → ℝ} (hmono : ∀ a b, a ≤ b → b ≤ n → h a ≤ h b) :
    MonotoneOn (stepPath n h : ℝ → ℝ) (Icc 0 1) := by
  intro s hs t ht hst
  rw [stepPath_apply, stepPath_apply]
  apply hmono _ _ _ (floor_le_n ht)
  apply Nat.floor_le_floor
  rw [clamp01_of_mem hs, clamp01_of_mem ht]
  exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)

/-! ### The deterministic estimate -/

variable {Ω : Type*} [MeasurableSpace Ω]

lemma sum_rpow_mono {x : ℕ → ℝ} (hx : ∀ i, 0 ≤ x i) (p : ℝ) {a b : ℕ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Icc 1 a, x i ^ p ≤ ∑ i ∈ Finset.Icc 1 b, x i ^ p :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
    (fun i _ _ => Real.rpow_nonneg (hx i) p)

/-- On the event that no excursion of the chain started at a zero in `[0,n]` stays positive for
`M` steps, the `M₁′` distance between `Ȳ_n` and `Z̄_n + S̄_n` is at most `2M/n`. -/
theorem dM1_Ybar_ZS_le (U : ℕ → Ω → ℝ) (p : ℝ) (ω : Ω) {n M : ℕ} (hn : 1 ≤ n)
    (hgood : ∀ a ≤ n, chain U ω a = 0 → ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j)) :
    dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω) ≤ ENNReal.ofReal (2 * ((M : ℝ) / n)) := by
  set x := chain U ω with hxdef
  have hx0 : x 0 = 0 := rfl
  have hxnn : ∀ i, 0 ≤ x i := chain_nonneg U ω
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  set Yf : ℕ → ℝ := fun k => (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 k, x i ^ p with hYf
  set Zf : ℕ → ℝ := fun k =>
    (n : ℝ)⁻¹ * (∑ j ∈ Finset.Icc 1 (NcountNat x k), W x p j).toReal with hZf
  set Sf : ℕ → ℝ := fun k => if k = n then (n : ℝ)⁻¹ * V x p n else 0 with hSf
  have hZf' : ∀ k, Zf k = (n : ℝ)⁻¹ * ∑ i ∈ Finset.Icc 1 (lastZero x k), x i ^ p := by
    intro k; simp only [hZf]; rw [sum_W_N_toReal x p hxnn k]
  have hYn : Yf n = Zf n + Sf n := by
    simp only [hYf, hSf, if_pos rfl]
    rw [hZf', V_eq, ← mul_add]
    congr 1
    have : Finset.Icc 1 n = Finset.Icc 1 (lastZero x n) ∪ Finset.Ioc (lastZero x n) n := by
      ext i; have := lastZero_le x n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    rw [this, Finset.sum_union]
    rw [Finset.disjoint_left]; intro i h1 h2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at h1 h2; omega
  have hagree : ∀ k ≤ n, (x k = 0 ∨ k = n) → Yf k = Zf k + Sf k := by
    intro k hk hk'
    rcases hk' with hz | rfl
    · by_cases hkn : k = n
      · subst hkn; exact hYn
      · simp only [hSf, if_neg hkn, add_zero]
        rw [hZf', lastZero_eq_of_zero x hx0 hz]
    · exact hYn
  -- the two paths
  set ξ := Ybar U p n ω
  set ζ := Zbar U p n ω + Sbar U p n ω
  have hξ : ∀ t, (ξ : ℝ → ℝ) t = Yf ⌊(n : ℝ) * clamp01 t⌋₊ := fun t => rfl
  have hζ : ∀ t, (ζ : ℝ → ℝ) t = Zf ⌊(n : ℝ) * clamp01 t⌋₊ + Sf ⌊(n : ℝ) * clamp01 t⌋₊ :=
    fun t => rfl
  have hYmono : ∀ a b, a ≤ b → b ≤ n → Yf a ≤ Yf b := by
    intro a b hab _
    simp only [hYf]
    exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p hab) (by positivity)
  have hWmono : ∀ a b, a ≤ b → b ≤ n → Zf a + Sf a ≤ Zf b + Sf b := by
    intro a b hab hbn
    rcases eq_or_lt_of_le hbn with hb | hb
    · rw [hb, ← hYn]
      rcases eq_or_lt_of_le (hb ▸ hab : a ≤ n) with ha | ha
      · rw [ha, ← hYn]
      · simp only [hSf, if_neg ha.ne, add_zero]
        rw [hZf']
        simp only [hYf]
        exact mul_le_mul_of_nonneg_left
          (sum_rpow_mono hxnn p (le_trans (lastZero_le x a) ha.le)) (by positivity)
    · simp only [hSf, if_neg (show a ≠ n by omega), if_neg hb.ne, add_zero]
      rw [hZf', hZf']
      exact mul_le_mul_of_nonneg_left (sum_rpow_mono hxnn p (lastZero_mono x hx0 hab))
        (by positivity)
  have hξm : MonotoneOn (ξ : ℝ → ℝ) (Icc 0 1) := stepPath_monotoneOn hYmono
  have hζm : MonotoneOn (ζ : ℝ → ℝ) (Icc 0 1) := by
    intro s hs t ht hst
    rw [hζ, hζ]
    apply hWmono _ _ _ (floor_le_n ht)
    apply Nat.floor_le_floor
    rw [clamp01_of_mem hs, clamp01_of_mem ht]
    exact mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg n)
  have hfl0 : ⌊(n : ℝ) * clamp01 0⌋₊ = 0 := by
    simp [clamp01]
  have hY0 : Yf 0 = 0 := by simp [hYf]
  have hW0 : Zf 0 + Sf 0 = 0 := by
    rw [hZf']
    have : lastZero x 0 = 0 := Nat.le_zero.mp (lastZero_le x 0)
    simp only [hSf, this, if_neg (show (0:ℕ) ≠ n by omega)]
    simp
  have h00 : (ξ : ℝ → ℝ) 0 = (ζ : ℝ → ℝ) 0 := by rw [hξ, hζ, hfl0, hY0, hW0]
  have hξ0 : 0 ≤ (ξ : ℝ → ℝ) 0 := by rw [hξ, hfl0, hY0]
  have hζ0 : 0 ≤ (ζ : ℝ → ℝ) 0 := by rw [hζ, hfl0, hW0]
  -- brackets
  have hbr : ∀ t ∈ Ioc (0:ℝ) 1, ∃ b ∈ Icc t 1, b ≤ t + (M : ℝ) / n ∧
      (ξ : ℝ → ℝ) b = (ζ : ℝ → ℝ) b := by
    intro t ht
    set c := ⌈(n : ℝ) * t⌉₊ with hc
    have hc1 : 1 ≤ c := by
      rw [hc, Nat.one_le_ceil_iff]; exact mul_pos hnpos ht.1
    have hcn : c ≤ n := by
      rw [hc, Nat.ceil_le]
      calc (n:ℝ) * t ≤ n * 1 := mul_le_mul_of_nonneg_left ht.2 hnpos.le
        _ = n := mul_one _
    have hcge : (n : ℝ) * t ≤ c := Nat.le_ceil _
    have hclt : (c : ℝ) < n * t + 1 := Nat.ceil_lt_add_one (mul_pos hnpos ht.1).le
    classical
    have hex : ∃ k, c ≤ k ∧ (x k = 0 ∨ k = n) := ⟨n, hcn, Or.inr rfl⟩
    set bi := Nat.find hex with hbi
    obtain ⟨hbic, hbiz⟩ := Nat.find_spec hex
    have hbin : bi ≤ n := Nat.find_min' hex ⟨hcn, Or.inr rfl⟩
    set a := lastZero x (c - 1)
    have ha : a ≤ c - 1 := lastZero_le x (c - 1)
    have hbiM : bi ≤ a + M := by
      by_contra hcon
      push Not at hcon
      apply hgood a (by omega) (lastZero_zero x hx0 _)
      intro j hj1 hjM
      rcases lt_or_eq_of_le (hxnn (a + j)) with hpos | hzero
      · exact hpos
      · exfalso
        by_cases hajc : a + j ≤ c - 1
        · exact no_zero_after_lastZero x (c - 1) (by omega) hajc hzero.symm
        · have hlt : a + j < bi := by omega
          exact Nat.find_min hex hlt ⟨by omega, Or.inl hzero.symm⟩
    refine ⟨(bi : ℝ) / n, ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [le_div_iff₀ hnpos]
      have : (c : ℝ) ≤ bi := by exact_mod_cast hbic
      linarith
    · rw [div_le_one hnpos]; exact_mod_cast hbin
    · rw [div_le_iff₀ hnpos, add_mul, div_mul_cancel₀ _ hnpos.ne']
      have h1 : (bi : ℝ) ≤ a + M := by exact_mod_cast hbiM
      have h2 : (a : ℝ) ≤ c - 1 := by
        have : a + 1 ≤ c := by omega
        have : (a : ℝ) + 1 ≤ c := by exact_mod_cast this
        linarith
      linarith
    · rw [hξ, hζ, floor_grid hn hbin]
      exact hagree bi hbin hbiz
  have hM : 0 ≤ (M : ℝ) / n := by positivity
  exact dM1_le_of_grid ξ ζ one_pos hξm hζm hξ0 hζ0 hM h00 hbr

/-! ### Asymptotics -/

lemma log_bound_eventually {ρ δ α C : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hδ : 0 < δ) (hα1 : α < 1) :
    ∀ᶠ n : ℕ in atTop,
      Real.log (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) ≤ C * (n : ℝ) ^ α := by
  set c := -Real.log ρ with hcdef
  have hc : 0 < c := by rw [hcdef, neg_pos]; exact Real.log_neg hρ0 hρ1
  set β := max α (1 / 2) with hβ
  have hβ1 : β < 1 := max_lt hα1 (by norm_num)
  set K := 4 + c + |C|
  have hK : 0 < K := by positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - β)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (2 * K / (c * δ)), eventually_ge_atTop 1] with n hn hn1
  have hn1' : (1:ℝ) ≤ n := by exact_mod_cast hn1
  have hnpos : (0:ℝ) < n := by linarith
  set M := ⌊(n : ℝ) * δ / 2⌋₊
  have hM : (n : ℝ) * δ / 2 - 1 < M := by
    have := Nat.lt_floor_add_one ((n : ℝ) * δ / 2); linarith
  have hlog : Real.log (((n : ℝ) + 1) * ρ ^ M) = Real.log ((n : ℝ) + 1) - c * M := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; ring
  -- `log (n+1) ≤ 4 n^β`
  have hnβ : (n : ℝ) ^ (1 / 2 : ℝ) ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_right _ _)
  have hnα : (n : ℝ) ^ α ≤ (n : ℝ) ^ β :=
    Real.rpow_le_rpow_of_exponent_le hn1' (le_max_left _ _)
  have hβge : (1:ℝ) ≤ (n : ℝ) ^ β := Real.one_le_rpow hn1' (by positivity)
  have hl1 : Real.log ((n : ℝ) + 1) ≤ 4 * (n : ℝ) ^ β := by
    have h1 := Real.log_le_rpow_div (x := (n : ℝ) + 1) (by positivity)
      (by norm_num : (0:ℝ) < 1 / 2)
    have h2 : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) ≤ (4 * n) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow (by positivity) (by linarith) (by norm_num)
    have h3 : (4 * (n : ℝ)) ^ (1 / 2 : ℝ) = 2 * (n : ℝ) ^ (1 / 2 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) hnpos.le]
      congr 1
      rw [show (4:ℝ) = 2 ^ (2:ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [h3] at h2
    have : ((n : ℝ) + 1) ^ (1 / 2 : ℝ) / (1 / 2) = 2 * ((n : ℝ) + 1) ^ (1 / 2 : ℝ) := by ring
    linarith
  have hsplit : c * δ / 2 * (n : ℝ) = c * δ / 2 * ((n : ℝ) ^ (1 - β) * (n : ℝ) ^ β) := by
    rw [← Real.rpow_add hnpos]; simp
  have hbig : K * (n : ℝ) ^ β ≤ c * δ / 2 * n := by
    have h1 : 2 * K / (c * δ) * (n : ℝ) ^ β ≤ (n : ℝ) ^ (1 - β) * (n : ℝ) ^ β :=
      mul_le_mul_of_nonneg_right hn (by positivity)
    rw [hsplit]
    have h2 : K * (n : ℝ) ^ β = c * δ / 2 * (2 * K / (c * δ) * (n : ℝ) ^ β) := by
      field_simp
    rw [h2]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    linarith
  have hCα : -(|C| * (n : ℝ) ^ α) ≤ C * (n : ℝ) ^ α := by
    have := neg_abs_le C
    nlinarith [Real.rpow_nonneg hnpos.le α]
  rw [hlog]
  have hcM : c * ((n : ℝ) * δ / 2 - 1) ≤ c * M := mul_le_mul_of_nonneg_left hM.le hc.le
  nlinarith [abs_nonneg C]

lemma speedLog_le_of_le {s q : ℝ} {Q : ℝ≥0∞} (hs : 0 < s) (hq : 0 < q) (hQ : Q ≤ ENNReal.ofReal q)
    {C : ℝ} (hC : Real.log q ≤ C * s) : speedLog s Q ≤ (C : EReal) := by
  unfold speedLog
  calc ((s⁻¹ : ℝ) : EReal) * ENNReal.log Q ≤ ((s⁻¹ : ℝ) : EReal) * ENNReal.log (ENNReal.ofReal q) :=
        mul_le_mul_of_nonneg_left (ENNReal.log_le_log hQ) (by exact_mod_cast (inv_pos.mpr hs).le)
    _ = ((s⁻¹ * Real.log q : ℝ) : EReal) := by
        rw [ENNReal.log_ofReal_of_pos hq, EReal.coe_mul]
    _ ≤ (C : EReal) := by
        apply EReal.coe_le_coe_iff.mpr
        rw [inv_mul_le_iff₀ hs]; linarith

/-- **Lemma 3.8.** `Ȳ_n` and `Z̄_n + S̄_n` are exponentially equivalent at speed `n^α`. -/
theorem lemma_3_8' {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ExpEquivalent P (Ybar U p) (fun n ω => Zbar U p n ω + Sbar U p n ω) dM1
      (fun n => (n : ℝ) ^ alpha p) := by
  intro δ hδ
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
  have hα0 : 0 < alpha p := by unfold alpha; have := h.p_pos; positivity
  have hα1 : alpha p < 1 := by
    unfold alpha; have := h.p_pos; rw [div_lt_one (by linarith)]; linarith
  -- the probability bound
  have hprob : ∀ n : ℕ, 1 ≤ n → 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ →
      P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ≤
        ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ ⌊(n : ℝ) * δ / 2⌋₊) := by
    intro n hn hM
    set M := ⌊(n : ℝ) * δ / 2⌋₊
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    have h2M : 2 * ((M : ℝ) / n) ≤ δ := by
      have : (M : ℝ) ≤ n * δ / 2 := Nat.floor_le (by positivity)
      rw [mul_div_assoc', div_le_iff₀ hnpos]; linarith
    have hsub : {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)} ⊆
        ⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω
      by_contra hcon
      simp only [mem_iUnion, mem_setOf_eq, Finset.mem_range, not_exists, not_lt] at hcon
      have hgood : ∀ a ≤ n, chain U ω a = 0 →
          ¬ ∀ j, 1 ≤ j → j ≤ M → 0 < chain U ω (a + j) := by
        intro a ha hza hrun
        have := chain_run U ω hza M hrun
        have hpos := hrun M hM le_rfl
        rw [this] at hpos
        exact absurd (hcon a (by omega)) (not_le.mpr hpos)
      have := dM1_Ybar_ZS_le U p ω hn hgood
      exact absurd (lt_of_lt_of_le hω (le_trans this (ENNReal.ofReal_le_ofReal h2M)))
        (lt_irrefl _)
    calc P _ ≤ P (⋃ a ∈ Finset.range (n + 1), {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω}) :=
          measure_mono hsub
      _ ≤ ∑ a ∈ Finset.range (n + 1), P {ω | 0 < ∑ i ∈ Finset.range M, U (a + i) ω} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ a ∈ Finset.range (n + 1), ENNReal.ofReal (ρ ^ M) :=
          Finset.sum_le_sum fun a _ => hρ a M
      _ = ENNReal.ofReal (((n : ℝ) + 1) * ρ ^ M) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity)]
          congr 1
          rw [ENNReal.ofReal_add (by positivity) zero_le_one]
          simp
  -- conclusion
  rw [EReal.eq_bot_iff_forall_lt]
  intro y
  have hev : ∀ᶠ n : ℕ in atTop,
      speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)}) ≤
        ((y - 1 : ℝ) : EReal) := by
    have hMlarge : ∀ᶠ n : ℕ in atTop, 1 ≤ ⌊(n : ℝ) * δ / 2⌋₊ := by
      have : Tendsto (fun n : ℕ => ⌊(n : ℝ) * δ / 2⌋₊) atTop atTop := by
        apply tendsto_nat_floor_atTop.comp
        exact (tendsto_natCast_atTop_atTop.atTop_mul_const hδ).atTop_div_const (by norm_num)
      exact this.eventually_ge_atTop 1
    filter_upwards [log_bound_eventually (C := y - 1) hρ0 hρ1 hδ hα1, hMlarge,
      eventually_ge_atTop 1] with n hlog hM hn
    have hnpos : (0:ℝ) < n := by exact_mod_cast hn
    exact speedLog_le_of_le (Real.rpow_pos_of_pos hnpos _) (by positivity) (hprob n hn hM) hlog
  calc limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ENNReal.ofReal δ < dM1 (Ybar U p n ω) (Zbar U p n ω + Sbar U p n ω)})) atTop
      ≤ ((y - 1 : ℝ) : EReal) := limsup_le_of_le (by isBoundedDefault) hev
    _ < (y : EReal) := by exact_mod_cast (show y - 1 < y by linarith)

end ReflectedRWLDP.SamplePath

end Sec_Lemma38

section Sec_LDPfin

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

/-! ### Exponential bounds and `speedLog` -/

lemma le_exp_of_speedLog_le {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C : ℝ} (h : speedLog s q ≤ C) :
    q ≤ ENNReal.ofReal (Real.exp (s * C)) := by
  rcases eq_or_ne q 0 with h0 | h0
  · rw [h0]; exact zero_le
  rcases eq_or_ne q ⊤ with ht | ht
  · exfalso
    rw [ht] at h
    unfold speedLog at h
    rw [ENNReal.log_top, EReal.coe_mul_top_of_pos (inv_pos.mpr hs)] at h
    exact absurd h (by simp)
  rw [speedLog_eq_real h0 ht, EReal.coe_le_coe_iff, div_le_iff₀ hs] at h
  rw [← ENNReal.ofReal_toReal ht]
  apply ENNReal.ofReal_le_ofReal
  have hpos : 0 < q.toReal := ENNReal.toReal_pos h0 ht
  calc q.toReal = Real.exp (Real.log q.toReal) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (s * C) := Real.exp_le_exp.mpr (by linarith)

lemma speedLog_le_of_le_exp {s : ℝ} (hs : 0 < s) {q : ℝ≥0∞} {C K : ℝ} (hK : 1 ≤ K)
    (h : q ≤ ENNReal.ofReal (K * Real.exp (s * C))) :
    speedLog s q ≤ ((C + Real.log K / s : ℝ) : EReal) := by
  apply speedLog_le_of_le hs (by positivity) h
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  linarith

/-- A finite sum of quantities that are eventually `≤ e^{s C}` is eventually `≤ e^{s C'}` for any
`C' > C`. -/
lemma speedLog_sum_le {ι : Type*} (S : Finset ι) {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {b : ι → ℕ → ℝ≥0∞} {C : ℝ} (hb : ∀ l ∈ S, ∀ᶠ n in atTop, speedLog (s n) (b l n) ≤ C)
    {C' : ℝ} (hCC : C < C') :
    ∀ᶠ n in atTop, speedLog (s n) (∑ l ∈ S, b l n) ≤ C' := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  have hall : ∀ᶠ n in atTop, ∀ l ∈ S, speedLog (s n) (b l n) ≤ C :=
    (Finset.eventually_all S).mpr hb
  set K : ℝ := (S.card : ℝ) + 1
  have hK : 1 ≤ K := by simp [K]
  have hlarge : ∀ᶠ n in atTop, Real.log K / (C' - C) ≤ s n := hs.eventually_ge_atTop _
  filter_upwards [hall, hs0, hlarge] with n h1 h2 h3
  have hsum : ∑ l ∈ S, b l n ≤ ENNReal.ofReal (K * Real.exp (s n * C)) := by
    calc ∑ l ∈ S, b l n ≤ ∑ l ∈ S, ENNReal.ofReal (Real.exp (s n * C)) :=
          Finset.sum_le_sum fun l hl => le_exp_of_speedLog_le h2 (h1 l hl)
      _ = ENNReal.ofReal (S.card * Real.exp (s n * C)) := by
          rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (by positivity),
            ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K * Real.exp (s n * C)) := by
          apply ENNReal.ofReal_le_ofReal
          apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
          simp [K]
  refine le_trans (speedLog_le_of_le_exp h2 hK hsum) ?_
  apply EReal.coe_le_coe_iff.mpr
  have : Real.log K / s n ≤ C' - C := by
    rw [div_le_iff₀ h2]
    rw [div_le_iff₀ (by linarith)] at h3
    linarith
  linarith

/-- If `s_n⁻¹ log a_n → A` and eventually `s_n⁻¹ log b_n ≤ B < A`, then any `d_n` with
`a_n ≤ d_n + b_n` satisfies `liminf s_n⁻¹ log d_n ≥ A`. -/
theorem le_liminf_speedLog_of_diff' {s : ℕ → ℝ} (hs : Tendsto s atTop atTop)
    {a b d : ℕ → ℝ≥0∞} (hat : ∀ n, a n ≠ ⊤) {A B : ℝ} (hBA : B < A)
    (ha : Tendsto (fun n => speedLog (s n) (a n)) atTop (𝓝 (A : EReal)))
    (hb : ∀ᶠ n in atTop, speedLog (s n) (b n) ≤ B)
    (hd : ∀ᶠ n in atTop, a n ≤ d n + b n) :
    (A : EReal) ≤ liminf (fun n => speedLog (s n) (d n)) atTop := by
  have hs0 : ∀ᶠ n in atTop, 0 < s n := hs.eventually_gt_atTop 0
  obtain ⟨ha0, har⟩ := real_of_tendsto_speedLog hs0 hat ha
  have h1 : ∀ᶠ n in atTop, (A + B) / 2 < Real.log (a n).toReal / s n :=
    har.eventually (lt_mem_nhds (by linarith))
  have h2 : ∀ᶠ n in atTop, Real.log 2 ≤ s n * ((A - B) / 2) :=
    (hs.atTop_mul_const (by linarith : 0 < (A - B) / 2)).eventually (eventually_ge_atTop _)
  have key : ∀ᶠ n in atTop, ENNReal.ofReal ((a n).toReal / 2) ≤ d n := by
    filter_upwards [h1, h2, hs0, ha0, hb, hd] with n e1 e2 e3 e4 e5 e6
    have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e4 (hat n)
    have hbe := le_exp_of_speedLog_le e3 e5
    have hbt : b n ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hbe
    have hbr : (b n).toReal ≤ Real.exp (s n * B) := by
      have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbe
      rwa [ENNReal.toReal_ofReal (Real.exp_pos _).le] at this
    have hla : s n * ((A + B) / 2) < Real.log (a n).toReal := by
      rw [lt_div_iff₀ e3] at e1; linarith
    have h2b : 2 * (b n).toReal ≤ (a n).toReal := by
      calc 2 * (b n).toReal ≤ 2 * Real.exp (s n * B) := by linarith
        _ = Real.exp (Real.log 2 + s n * B) := by
            rw [Real.exp_add, Real.exp_log (by norm_num)]
        _ ≤ Real.exp (s n * ((A + B) / 2)) := Real.exp_le_exp.mpr (by nlinarith)
        _ ≤ Real.exp (Real.log (a n).toReal) := Real.exp_le_exp.mpr hla.le
        _ = (a n).toReal := Real.exp_log hapos
    rcases eq_or_ne (d n) ⊤ with hdt | hdt
    · rw [hdt]; exact le_top
    rw [ENNReal.ofReal_le_iff_le_toReal hdt]
    have : (a n).toReal ≤ (d n).toReal + (b n).toReal := by
      rw [← ENNReal.toReal_add hdt hbt]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hdt, hbt⟩) e6
    linarith
  have hlim : Tendsto (fun n => ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal))
      atTop (𝓝 (A : EReal)) := by
    apply EReal.tendsto_coe.mpr
    simpa using har.sub (tendsto_const_nhds.div_atTop hs)
  rw [← hlim.liminf_eq]
  refine liminf_le_liminf ?_ (by isBoundedDefault) (by isBoundedDefault)
  filter_upwards [key, hs0, ha0] with n e1 e2 e3
  have hapos : 0 < (a n).toReal := ENNReal.toReal_pos e3 (hat n)
  calc ((Real.log (a n).toReal / s n - Real.log 2 / s n : ℝ) : EReal)
      = speedLog (s n) (ENNReal.ofReal ((a n).toReal / 2)) := by
        rw [speedLog_eq_real (by simp; positivity) ENNReal.ofReal_ne_top,
          ENNReal.toReal_ofReal (by positivity), Real.log_div hapos.ne' (by norm_num)]
        congr 1; ring
    _ ≤ speedLog (s n) (d n) := speedLog_mono e2 e1

/-- Upper bounds `x ≤ −↑L` (for `x ≤ 0`) follow from `x ≤ −c` for all reals `c ≥ 0` below `L`. -/
lemma le_neg_coe_of_forall {x : EReal} {L : ℝ≥0∞} (hx : x ≤ 0)
    (h : ∀ c : ℝ, 0 ≤ c → ENNReal.ofReal c < L → x ≤ ((-c : ℝ) : EReal)) :
    x ≤ -((L : ℝ≥0∞) : EReal) := by
  rcases eq_or_ne L ⊤ with hL | hL
  · rw [hL]
    simp only [EReal.coe_ennreal_top, EReal.neg_top, le_bot_iff]
    apply (EReal.eq_bot_iff_forall_lt x).mpr
    intro y
    have := h (max (-y + 1) 0) (le_max_right _ _) (by rw [hL]; exact ENNReal.ofReal_lt_top)
    calc x ≤ ((-(max (-y + 1) 0) : ℝ) : EReal) := this
      _ < (y : EReal) := by
        apply EReal.coe_lt_coe_iff.mpr
        have := le_max_left (-y + 1) 0
        linarith
  · rw [← EReal.coe_ennreal_toReal hL]
    by_contra hc
    push Not at hc
    rw [← EReal.coe_neg] at hc
    obtain ⟨c, hc1, hc2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    have hcL : -c < L.toReal := by
      have := EReal.coe_lt_coe_iff.mp hc1; linarith
    by_cases hc0 : 0 ≤ -c
    · have := h (-c) hc0 (by
        rw [← ENNReal.ofReal_toReal hL]
        exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr hcL)
      rw [neg_neg] at this
      exact absurd (lt_of_le_of_lt this hc2) (lt_irrefl _)
    · push Not at hc0
      have : (0 : EReal) < c := by exact_mod_cast (by linarith : (0:ℝ) < c)
      exact absurd (lt_of_le_of_lt hx (lt_trans this hc2)) (lt_irrefl _)

/-- `speedLog` of a probability is `≤ 0`. -/
lemma speedLog_le_zero {s : ℝ} (hs : 0 ≤ s) {q : ℝ≥0∞} (hq : q ≤ 1) : speedLog s q ≤ 0 := by
  unfold speedLog
  apply mul_nonpos_of_nonneg_of_nonpos (by exact_mod_cast inv_nonneg.mpr hs)
  calc ENNReal.log q ≤ ENNReal.log 1 := ENNReal.log_le_log hq
    _ = 0 := ENNReal.log_one

end ReflectedRWLDP.SamplePath

end Sec_LDPfin

section Sec_Ren32a

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real-valued cycle lengths `τ_{j+1} = T_{j+1} − T_j`. -/
noncomputable def tauR (U : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : ℝ :=
  ((retTime (chain U ω) (j + 1) - retTime (chain U ω) j).toNat : ℝ)

lemma measurable_pairCyc {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (p : ℝ) (j : ℕ) :
    Measurable fun ω => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j,
      W (chain U ω) p (j + 1)) := by
  have : (fun ω => (retTime (chain U ω) (j + 1) - retTime (chain U ω) j,
      W (chain U ω) p (j + 1))) = fun ω => cyc p (j + 1) (lch (useq U ω)) := by
    funext ω; simp [cyc, chain_eq_lch_useq]
  rw [this]; exact (measurable_cyc p (j + 1)).comp (measurable_useq hU)

lemma tauR_eq_comp (U : ℕ → Ω → ℝ) (p : ℝ) (j : ℕ) :
    tauR U j = (fun q : ℕ∞ × ℝ≥0∞ => (q.1.toNat : ℝ)) ∘ fun ω =>
      (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1)) := rfl

lemma measurable_toNatFst : Measurable fun q : ℕ∞ × ℝ≥0∞ => (q.1.toNat : ℝ) :=
  (measurable_of_countable (fun e : ℕ∞ => (e.toNat : ℝ))).comp measurable_fst

lemma measurable_tauR {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (j : ℕ) :
    Measurable (tauR U j) := by
  rw [tauR_eq_comp U 1 j]; exact measurable_toNatFst.comp (measurable_pairCyc hU 1 j)

lemma tauR_iid {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    iIndepFun (tauR U) P ∧ ∀ j, IdentDistrib (tauR U j) (tauR U 0) P P := by
  obtain ⟨hind, hid⟩ := cycles_iid_proof (p := p) h
  refine ⟨?_, fun j => ?_⟩
  · have := hind.comp (fun _ q => (q.1.toNat : ℝ)) (fun _ => measurable_toNatFst)
    convert this using 1
    funext i; exact tauR_eq_comp U p i
  · have := (hid j).comp measurable_toNatFst
    rw [tauR_eq_comp U p j, tauR_eq_comp U p 0]
    convert this using 2

lemma tauR_zero (U : ℕ → Ω → ℝ) (ω : Ω) :
    tauR U 0 ω = ((retTime (chain U ω) 1).toNat : ℝ) := by
  simp [tauR, retTime]

lemma retTime_chain_ne_top_ae {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∀ᵐ ω ∂P, ∀ j, retTime (chain U ω) j ≠ ⊤ := by
  rw [ae_all_iff]
  intro j
  have := retTime_ne_top_ae h j
  rw [ae_iff]
  simpa [chain_eq_lch_useq] using this

/-- On the full-measure event that all return times are finite, `T_K = ∑_{j<K} τ_{j+1}`. -/
lemma retTime_toNat_eq_sum (U : ℕ → Ω → ℝ) (ω : Ω) (hfin : ∀ j, retTime (chain U ω) j ≠ ⊤)
    (K : ℕ) : ((retTime (chain U ω) K).toNat : ℝ) = ∑ j ∈ Finset.range K, tauR U j ω := by
  induction K with
  | zero => simp [retTime]
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (hfin K)
    obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.mp (hfin (K + 1))
    have hab : a ≤ b := by
      have := retTime_mono (chain U ω) (Nat.le_succ K)
      rw [← ha, ← hb] at this; exact_mod_cast this
    simp only [tauR, ← ha, ← hb, ENat.toNat_coe, ← ENat.coe_sub]
    push_cast [Nat.cast_sub hab]
    ring

lemma le_ncount_iff (x : ℕ → ℝ) (K m : ℕ) : K ≤ NcountNat x m ↔ retTime x K ≤ (m : ℕ∞) :=
  ⟨fun hK => le_trans (retTime_mono x hK) (Ncount_mem x m),
    fun hT => le_csSup (Nset_bdd x m) hT⟩

end ReflectedRWLDP.SamplePath

end Sec_Ren32a

section Sec_Ren32b

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma measurable_T1 {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) :
    Measurable fun ω => retTime (chain U ω) 1 := by
  have : (fun ω => retTime (chain U ω) 1) = fun ω => retTime (lch (useq U ω)) 1 := by
    funext ω; rw [chain_eq_lch_useq]
  rw [this]; exact (measurable_retTime 1).comp (measurable_useq hU)

lemma prob_T1_gt {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧ ∀ m : ℕ,
      P {ω | (m : ℕ∞) < retTime (chain U ω) 1} ≤ ENNReal.ofReal (ρ ^ m) := by
  haveI := h.isProbability
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := exists_rho h
  refine ⟨ρ, hρ0, hρ1, fun m => ?_⟩
  rcases Nat.eq_zero_or_pos m with rfl | hm1
  · simp [prob_le_one]
  · calc P {ω | (m : ℕ∞) < retTime (chain U ω) 1}
        ≤ P {ω | 0 < ∑ i ∈ Finset.range m, U (0 + i) ω} :=
          measure_mono fun ω hω => sum_pos_of_lt_T1 U ω hm1 hω
      _ ≤ _ := hρ 0 m

lemma tauR_nonneg (U : ℕ → Ω → ℝ) (j : ℕ) (ω : Ω) : 0 ≤ tauR U j ω := Nat.cast_nonneg _

lemma exp_tauR_le (U : ℕ → Ω → ℝ) {θ : ℝ} (hθ : 0 ≤ θ) (ω : Ω) :
    ENNReal.ofReal (Real.exp (θ * tauR U 0 ω)) ≤
      ∑' m : ℕ, ENNReal.ofReal (Real.exp (θ * (m + 1))) *
        (if (m : ℕ∞) < retTime (chain U ω) 1 then 1 else 0) := by
  rw [tauR_zero]
  induction h1 : retTime (chain U ω) 1 using ENat.recTopCoe with
  | top =>
    refine le_trans ?_ (ENNReal.le_tsum 0)
    simp only [ENat.toNat_top, Nat.cast_zero, mul_zero, Real.exp_zero, ENNReal.ofReal_one,
      CharP.cast_eq_zero, zero_add]
    rw [if_pos (by simp), mul_one]
    exact ENNReal.one_le_ofReal.mpr (Real.one_le_exp (by linarith))
  | coe N =>
    have hN : 1 ≤ N := by
      have := one_le_retTime_one (chain U ω); rw [h1] at this; exact_mod_cast this
    refine le_trans ?_ (ENNReal.le_tsum (N - 1))
    rw [if_pos (by exact_mod_cast (show N - 1 < N by omega)), mul_one, ENat.toNat_coe]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    have : ((N - 1 : ℕ) : ℝ) + 1 = N := by
      rw [Nat.cast_sub hN]; ring
    rw [this]

lemma tauR_interior {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    (0 : ℝ) ∈ interior (integrableExpSet (tauR U 0) P) := by
  haveI := h.isProbability
  have hU := h.measurable
  obtain ⟨ρ, hρ0, hρ1, hρ⟩ := prob_T1_gt h
  have hlog : Real.log ρ < 0 := Real.log_neg hρ0 hρ1
  set θ1 := -Real.log ρ / 2
  have hθ1 : 0 < θ1 := by simp only [θ1]; linarith
  have hmeasX := measurable_tauR hU 0
  have hsub : Ioo (-1 : ℝ) θ1 ⊆ integrableExpSet (tauR U 0) P := by
    intro θ hθ
    show Integrable (fun ω => Real.exp (θ * tauR U 0 ω)) P
    have hm : Measurable fun ω => Real.exp (θ * tauR U 0 ω) :=
      Real.measurable_exp.comp (hmeasX.const_mul θ)
    rcases le_or_gt θ 0 with hθ0 | hθ0
    · refine Integrable.mono' (integrable_const (1 : ℝ)) hm.aestronglyMeasurable
        (Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ0 (tauR_nonneg U 0 ω))
    · refine ⟨hm.aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal
        (Eventually.of_forall fun ω => (Real.exp_pos _).le)).mpr ?_⟩
      set r := Real.exp θ * ρ
      have hr0 : 0 ≤ r := by positivity
      have hr1 : r < 1 := by
        have : r = Real.exp (θ + Real.log ρ) := by
          rw [Real.exp_add, Real.exp_log hρ0]
        rw [this, Real.exp_lt_one_iff]
        have := hθ.2; simp only [θ1] at this; linarith
      have hmI : ∀ m : ℕ, Measurable fun ω =>
          if (m : ℕ∞) < retTime (chain U ω) 1 then (1 : ℝ≥0∞) else 0 := fun m =>
        Measurable.ite (measurable_T1 hU (MeasurableSet.of_discrete (s := Ioi (m : ℕ∞))))
          measurable_const measurable_const
      calc ∫⁻ ω, ENNReal.ofReal (Real.exp (θ * tauR U 0 ω)) ∂P
          ≤ ∫⁻ ω, ∑' m : ℕ, ENNReal.ofReal (Real.exp (θ * (m + 1))) *
              (if (m : ℕ∞) < retTime (chain U ω) 1 then 1 else 0) ∂P :=
            lintegral_mono fun ω => exp_tauR_le U hθ0.le ω
        _ = ∑' m : ℕ, ENNReal.ofReal (Real.exp (θ * (m + 1))) *
              P {ω | (m : ℕ∞) < retTime (chain U ω) 1} := by
            rw [lintegral_tsum fun m => ((hmI m).const_mul _).aemeasurable]
            congr 1; funext m
            rw [lintegral_const_mul _ (hmI m)]
            congr 1
            have hs : MeasurableSet {ω | (m : ℕ∞) < retTime (chain U ω) 1} :=
              measurable_T1 hU (MeasurableSet.of_discrete (s := Ioi (m : ℕ∞)))
            rw [← lintegral_indicator_one hs]
            congr 1; funext ω
            simp [Set.indicator_apply]
        _ ≤ ∑' m : ℕ, ENNReal.ofReal (Real.exp θ * r ^ m) := by
            refine ENNReal.tsum_le_tsum fun m => ?_
            calc ENNReal.ofReal (Real.exp (θ * (m + 1))) * P {ω | (m : ℕ∞) < retTime (chain U ω) 1}
                ≤ ENNReal.ofReal (Real.exp (θ * (m + 1))) * ENNReal.ofReal (ρ ^ m) := by
                  gcongr; exact hρ m
              _ = ENNReal.ofReal (Real.exp θ * r ^ m) := by
                  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le]
                  congr 1
                  simp only [r, mul_pow, ← Real.exp_nat_mul]
                  rw [show θ * ((m : ℝ) + 1) = θ + m * θ by ring, Real.exp_add]
                  ring
        _ = ENNReal.ofReal (∑' m : ℕ, Real.exp θ * r ^ m) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity)
              ((summable_geometric_of_lt_one hr0 hr1).mul_left _)).symm
        _ < ⊤ := ENNReal.ofReal_lt_top
  exact mem_interior_iff_mem_nhds.mpr (mem_of_superset (Ioo_mem_nhds (by norm_num) hθ1) hsub)

lemma tauR_mean {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    ∫ ω, tauR U 0 ω ∂P = (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal := by
  have hU := h.measurable
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => tauR_nonneg U 0 ω)
    (measurable_tauR hU 0).aestronglyMeasurable]
  congr 1
  apply lintegral_congr_ae
  filter_upwards [retTime_chain_ne_top_ae h] with ω hω
  rw [tauR_zero]
  obtain ⟨N, hN⟩ := ENat.ne_top_iff_exists.mp (hω 1)
  rw [← hN]
  simp

end ReflectedRWLDP.SamplePath

end Sec_Ren32b

section Sec_Ren32c

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma alpha_lt_one' {p : ℝ} (hp : 0 < p) : alpha p < 1 := by
  unfold alpha; rw [div_lt_one (by linarith)]; linarith

lemma tendsto_speed' {p : ℝ} (hp : 0 < p) :
    Tendsto (fun n : ℕ => (n : ℝ) ^ alpha p) atTop atTop :=
  (tendsto_rpow_atTop (alpha_pos' hp)).comp tendsto_natCast_atTop_atTop

lemma speed_pos' {p : ℝ} (hp : 0 < p) : ∀ᶠ n : ℕ in atTop, 0 < (n : ℝ) ^ alpha p :=
  (tendsto_speed' hp).eventually_gt_atTop 0

/-- Linear exponential decay is negligible at speed `n^α`. -/
lemma speedLog_le_of_linear {p : ℝ} (hp : 0 < p) {q : ℕ → ℝ≥0∞} {c : ℝ} (hc : 0 < c)
    (hq : ∀ᶠ n : ℕ in atTop, q n ≤ ENNReal.ofReal (Real.exp (-c * n))) (C : ℝ) :
    ∀ᶠ n : ℕ in atTop, speedLog ((n : ℝ) ^ alpha p) (q n) ≤ (C : EReal) := by
  have hα := alpha_pos' hp
  have hα1 := alpha_lt_one' hp
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - alpha p)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hq, hpow.eventually_ge_atTop (-C / c), eventually_gt_atTop 0] with n e1 e2 e3
  have hn : (0 : ℝ) < n := by exact_mod_cast e3
  have hs : 0 < (n : ℝ) ^ alpha p := Real.rpow_pos_of_pos hn _
  have heq : (n : ℝ) ^ alpha p * (-c * (n : ℝ) ^ (1 - alpha p)) = -c * n := by
    rw [mul_left_comm, ← Real.rpow_add hn]; simp
  have hb : q n ≤ ENNReal.ofReal (1 * Real.exp ((n : ℝ) ^ alpha p * (-c * (n : ℝ) ^ (1 - alpha p)))) := by
    rw [heq, one_mul]; exact e1
  refine le_trans (speedLog_le_of_le_exp hs le_rfl hb) (EReal.coe_le_coe_iff.mpr ?_)
  rw [Real.log_one, zero_div, add_zero]
  have := (div_le_iff₀ hc).mp e2
  linarith

lemma eq_bot_of_forall_le {x : EReal} (h : ∀ C : ℝ, x ≤ (C : EReal)) : x = ⊥ := by
  induction x using EReal.rec with
  | bot => rfl
  | top => exact absurd (h 0) (by simp)
  | coe x =>
    have := h (x - 1)
    rw [EReal.coe_le_coe_iff] at this; linarith

/-- **Renewal concentration** (3.4). -/
theorem renewal_conc_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (t ε : ℝ) (ht : 0 ≤ t) (hε : 0 < ε) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ¬ ((n : ℝ) * (t / (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal - ε) ≤
            (Ncount (chain U ω) (n * t) : ℝ) ∧
          (Ncount (chain U ω) (n * t) : ℝ) ≤
            (n : ℝ) * (t / (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal + ε))}))
      atTop = ⊥ := by
  haveI := h.isProbability
  have hU := h.measurable
  set m := (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal with hmdef
  have hm1 : 1 ≤ m := by
    obtain ⟨h1, h2, _⟩ := cycle_means_proof h
    have := ENNReal.toReal_mono h2.ne h1; simpa using this
  have hm : 0 < m := by linarith
  obtain ⟨hind, hid⟩ := tauR_iid h
  have h0 := tauR_interior h
  have hmean : ∫ ω, tauR U 0 ω ∂P = m := tauR_mean h
  have hfin := retTime_chain_ne_top_ae h
  set v := t / m + ε
  have hv : 0 < v := by positivity
  -- the two deviation events, on the full-measure set
  set L : ℕ → Set Ω := fun n => {ω | (∀ j, retTime (chain U ω) j ≠ ⊤) ∧
    (Ncount (chain U ω) (n * t) : ℝ) < (n : ℝ) * (t / m - ε)}
  set H : ℕ → Set Ω := fun n => {ω | (∀ j, retTime (chain U ω) j ≠ ⊤) ∧
    (n : ℝ) * (t / m + ε) < (Ncount (chain U ω) (n * t) : ℝ)}
  -- upper deviations
  have hH : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, speedLog ((n : ℝ) ^ alpha p) (P (H n)) ≤ (C : EReal) := by
    intro C
    set δ := ε * m / (2 * v)
    have hδ : 0 < δ := by positivity
    obtain ⟨c, hc, hch⟩ := chernoff_lower (measurable_tauR hU) hind hid h0 hδ
    refine speedLog_le_of_linear h.p_pos (mul_pos hc hε) ?_ C
    filter_upwards [eventually_ge_atTop ⌈2 * δ / (ε * m)⌉₊] with n hn
    have hn' : 2 * δ / (ε * m) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have hnδ : 2 * δ ≤ n * (ε * m) := (div_le_iff₀ (by positivity)).mp hn'
    set K := ⌊(n : ℝ) * v⌋₊ + 1
    have hK1 : (n : ℝ) * v < K := by
      simp only [K]; push_cast; exact Nat.lt_floor_add_one _
    have hK2 : (K : ℝ) ≤ n * v + 1 := by
      simp only [K]; push_cast; linarith [Nat.floor_le (by positivity : (0 : ℝ) ≤ n * v)]
    have hsub : H n ⊆ {ω | ∑ j ∈ Finset.range K, tauR U j ω ≤ (K : ℝ) * (∫ ω, tauR U 0 ω ∂P - δ)} := by
      rintro ω ⟨hf, hω⟩
      simp only [mem_setOf_eq]
      rw [← retTime_toNat_eq_sum U ω hf, hmean]
      have hKN : K ≤ Ncount (chain U ω) (n * t) := by
        have : ⌊(n : ℝ) * v⌋₊ < Ncount (chain U ω) (n * t) :=
          (Nat.floor_lt (by positivity)).mpr hω
        omega
      have hT := (le_ncount_iff _ _ _).mp hKN
      obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (hf K)
      rw [← ha] at hT ⊢
      rw [ENat.toNat_coe]
      have ha' : (a : ℝ) ≤ n * t := by
        have : a ≤ ⌊(n : ℝ) * t⌋₊ := by exact_mod_cast hT
        exact le_trans (by exact_mod_cast this) (Nat.floor_le (by positivity))
      have htv : t = m * (v - ε) := by simp only [v]; field_simp; ring
      have e1 : (n : ℝ) * v * m < K * m := mul_lt_mul_of_pos_right hK1 hm
      have e2 : (K : ℝ) * δ ≤ (n * v + 1) * δ := mul_le_mul_of_nonneg_right hK2 hδ.le
      have e3 : (n : ℝ) * v * δ = n * (ε * m) / 2 := by simp only [δ]; field_simp
      rw [htv] at ha'
      nlinarith
    refine le_trans (measure_mono hsub) (le_trans (hch K) (ENNReal.ofReal_le_ofReal ?_))
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) * ε ≤ K := by
      have : (n : ℝ) * ε ≤ n * v := by
        apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg n)
        simp only [v]; linarith [div_nonneg ht hm.le]
      linarith
    nlinarith
  -- lower deviations
  have hL : ∀ C : ℝ, ∀ᶠ n : ℕ in atTop, speedLog ((n : ℝ) ^ alpha p) (P (L n)) ≤ (C : EReal) := by
    rcases le_or_gt (t / m - ε) 0 with hu | hu
    · intro C
      filter_upwards [speed_pos' h.p_pos] with n hn
      have hempty : L n = ∅ := by
        ext ω
        simp only [L, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and, not_lt]
        intro _
        exact le_trans (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hu) (Nat.cast_nonneg _)
      rw [hempty, measure_empty, speedLog_zero hn]; exact bot_le
    set u := t / m - ε
    set δ := ε * m / (2 * u)
    have hδ : 0 < δ := by positivity
    obtain ⟨c, hc, hch⟩ := chernoff_upper (measurable_tauR hU) hind hid h0 hδ
    intro C
    refine speedLog_le_of_linear h.p_pos (mul_pos hc hu) ?_ C
    filter_upwards [eventually_ge_atTop ⌈2 * (m + δ) / (ε * m)⌉₊] with n hn
    have hn' : 2 * (m + δ) / (ε * m) ≤ n := le_trans (Nat.le_ceil _) (by exact_mod_cast hn)
    have hnδ : 2 * (m + δ) ≤ n * (ε * m) := (div_le_iff₀ (by positivity)).mp hn'
    set K := ⌈(n : ℝ) * u⌉₊
    have hK1 : (n : ℝ) * u ≤ K := Nat.le_ceil _
    have hK2 : (K : ℝ) < n * u + 1 := Nat.ceil_lt_add_one (by positivity)
    have hsub : L n ⊆ {ω | (K : ℝ) * (∫ ω, tauR U 0 ω ∂P + δ) ≤ ∑ j ∈ Finset.range K, tauR U j ω} := by
      rintro ω ⟨hf, hω⟩
      simp only [mem_setOf_eq]
      rw [← retTime_toNat_eq_sum U ω hf, hmean]
      have hNK : Ncount (chain U ω) (n * t) < K := Nat.lt_ceil.mpr hω
      have hT : ¬ retTime (chain U ω) K ≤ (⌊(n : ℝ) * t⌋₊ : ℕ∞) := fun hT =>
        absurd ((le_ncount_iff _ _ _).mpr hT) (not_le.mpr hNK)
      obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.mp (hf K)
      rw [← ha] at hT ⊢
      rw [ENat.toNat_coe]
      have ha' : (n : ℝ) * t < a := by
        have : ⌊(n : ℝ) * t⌋₊ < a := by
          by_contra hc'; push Not at hc'; exact hT (by exact_mod_cast hc')
        exact (Nat.floor_lt (by positivity)).mp this
      have htu : t = m * (u + ε) := by simp only [u]; field_simp; ring
      have e2 : (K : ℝ) * (m + δ) ≤ (n * u + 1) * (m + δ) :=
        mul_le_mul_of_nonneg_right hK2.le (by positivity)
      have e3 : (n : ℝ) * u * δ = n * (ε * m) / 2 := by simp only [δ]; field_simp
      rw [htu] at ha'
      nlinarith
    refine le_trans (measure_mono hsub) (le_trans (hch K) (ENNReal.ofReal_le_ofReal ?_))
    apply Real.exp_le_exp.mpr
    nlinarith
  -- combine
  apply eq_bot_of_forall_le
  intro C
  refine limsup_le_of_le (by isBoundedDefault) ?_
  have hsum := speedLog_sum_le (Finset.univ : Finset (Fin 2)) (tendsto_speed' h.p_pos)
    (b := fun l n => ![P (L n), P (H n)] l) (C := C - 1) (C' := C)
    (fun l _ => by fin_cases l; exacts [hL (C - 1), hH (C - 1)]) (by linarith)
  filter_upwards [hsum, speed_pos' h.p_pos] with n e1 e2
  refine le_trans (speedLog_mono e2 ?_) e1
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hnull : P {ω | ¬ ∀ j, retTime (chain U ω) j ≠ ⊤} = 0 := by
    rw [← ae_iff]; exact hfin
  calc P {ω | ¬ ((n : ℝ) * (t / m - ε) ≤ (Ncount (chain U ω) (n * t) : ℝ) ∧
          (Ncount (chain U ω) (n * t) : ℝ) ≤ (n : ℝ) * (t / m + ε))}
      ≤ P (L n ∪ H n ∪ {ω | ¬ ∀ j, retTime (chain U ω) j ≠ ⊤}) := by
        apply measure_mono
        intro ω hω
        simp only [mem_setOf_eq, not_and_or, not_le] at hω
        by_cases hf : ∀ j, retTime (chain U ω) j ≠ ⊤
        · rcases hω with hω | hω
          · exact Or.inl (Or.inl ⟨hf, hω⟩)
          · exact Or.inl (Or.inr ⟨hf, hω⟩)
        · exact Or.inr hf
    _ ≤ P (L n ∪ H n) + P {ω | ¬ ∀ j, retTime (chain U ω) j ≠ ⊤} := measure_union_le _ _
    _ ≤ P (L n) + P (H n) := by rw [hnull, add_zero]; exact measure_union_le _ _

end ReflectedRWLDP.SamplePath

end Sec_Ren32c

section Sec_Blt1

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Truncated means converge to the mean. -/
lemma exists_trunc_mean {P : Measure Ω} {X : Ω → ℝ} (hXm : Measurable X) (hX0 : ∀ ω, 0 ≤ X ω)
    (hXi : Integrable X P) {γ : ℝ} (hγ : 0 < γ) :
    ∃ M : ℕ, ∫ ω, X ω ∂P - γ ≤ ∫ ω, min (X ω) M ∂P := by
  have hlim : Tendsto (fun M : ℕ => ∫ ω, min (X ω) M ∂P) atTop (𝓝 (∫ ω, X ω ∂P)) := by
    refine tendsto_integral_of_dominated_convergence X
      (fun M => (hXm.min measurable_const).aestronglyMeasurable) hXi
      (fun M => Eventually.of_forall fun ω => ?_) (Eventually.of_forall fun ω => ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hX0 ω) (Nat.cast_nonneg M))]
      exact min_le_left _ _
    · refine tendsto_atTop_of_eventually_const (i₀ := ⌈X ω⌉₊) fun M hM => ?_
      exact min_eq_left (le_trans (Nat.le_ceil _) (by exact_mod_cast hM))
  obtain ⟨M, hM⟩ := (hlim.eventually (Ioi_mem_nhds (show ∫ ω, X ω ∂P - γ < ∫ ω, X ω ∂P by linarith))).exists
  exact ⟨M, le_of_lt hM⟩

/-- A negative exponent with `E e^{θX} ≤ e^{θ(µ − δ/2)}` for `X ≥ 0` integrable. -/
lemma exists_theta_lower {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hXm : Measurable X)
    (hX0 : ∀ ω, 0 ≤ X ω) (hXi : Integrable X P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ θ < 0, mgf X P θ ≤ Real.exp (θ * (∫ ω, X ω ∂P - δ / 2)) := by
  obtain ⟨M, hM⟩ := exists_trunc_mean hXm hX0 hXi (show 0 < δ / 4 by positivity)
  set Mr : ℝ := (M : ℝ) with hMrdef
  have hMr : 0 ≤ Mr := Nat.cast_nonneg M
  set θ : ℝ := -min (1 / (Mr + 1)) (δ / (4 * (Mr ^ 2 + 1)))
  have hθneg : θ < 0 := by simp only [θ]; apply neg_neg_of_pos; apply lt_min <;> positivity
  have hθ1 : -θ * Mr ≤ 1 := by
    have : -θ ≤ 1 / (Mr + 1) := by simp only [θ, neg_neg]; exact min_le_left _ _
    calc -θ * Mr ≤ 1 / (Mr + 1) * Mr := mul_le_mul_of_nonneg_right this hMr
      _ ≤ 1 := by rw [div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]; linarith
  have hθ2 : θ ^ 2 * Mr ^ 2 ≤ -θ * (δ / 4) := by
    have h1 : -θ ≤ δ / (4 * (Mr ^ 2 + 1)) := by simp only [θ, neg_neg]; exact min_le_right _ _
    have h2 : -θ * Mr ^ 2 ≤ δ / 4 := by
      calc -θ * Mr ^ 2 ≤ δ / (4 * (Mr ^ 2 + 1)) * Mr ^ 2 :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ ≤ δ / 4 := by
            rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
            nlinarith
    have : θ ^ 2 * Mr ^ 2 = -θ * (-θ * Mr ^ 2) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_left h2 (by linarith)
  refine ⟨θ, hθneg, ?_⟩
  have hmin_int : Integrable (fun ω => min (X ω) Mr) P :=
    Integrable.mono' hXi (hXm.min measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (le_min (hX0 ω) hMr)]; exact min_le_left _ _)
  have hpt : ∀ ω, Real.exp (θ * X ω) ≤ 1 + θ * min (X ω) Mr + θ ^ 2 * Mr ^ 2 := by
    intro ω
    set y := θ * min (X ω) Mr
    have hy : |y| ≤ 1 := by
      rw [abs_le]; constructor
      · have : -θ * min (X ω) Mr ≤ -θ * Mr := mul_le_mul_of_nonneg_left (min_le_right _ _) (by linarith)
        simp only [y]; linarith
      · simp only [y]; exact le_trans (mul_nonpos_of_nonpos_of_nonneg hθneg.le (le_min (hX0 ω) hMr)) zero_le_one
    have h1 := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le hy)).2
    have h2 : y ^ 2 ≤ θ ^ 2 * Mr ^ 2 := by
      simp only [y]; rw [mul_pow]
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact pow_le_pow_left₀ (le_min (hX0 ω) hMr) (min_le_right _ _) 2
    have h3 : Real.exp (θ * X ω) ≤ Real.exp y :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left (min_le_left _ _) hθneg.le)
    linarith
  have hexp_int : Integrable (fun ω => Real.exp (θ * X ω)) P :=
    Integrable.mono' (integrable_const (1 : ℝ))
      (Real.measurable_exp.comp (hXm.const_mul θ)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθneg.le (hX0 ω)))
  calc mgf X P θ = ∫ ω, Real.exp (θ * X ω) ∂P := rfl
    _ ≤ ∫ ω, (1 + θ * min (X ω) Mr + θ ^ 2 * Mr ^ 2) ∂P :=
        integral_mono hexp_int (((integrable_const _).add (hmin_int.const_mul θ)).add
          (integrable_const _)) hpt
    _ = 1 + θ * ∫ ω, min (X ω) Mr ∂P + θ ^ 2 * Mr ^ 2 := by
        have e1 := integral_add ((integrable_const (1 : ℝ)).add (hmin_int.const_mul θ))
          (integrable_const (θ ^ 2 * Mr ^ 2)) (μ := P)
        have e2 := integral_add (integrable_const (1 : ℝ)) (hmin_int.const_mul θ) (μ := P)
        simp only [Pi.add_apply] at e1 e2
        rw [e1, e2, integral_const_mul]
        simp
    _ ≤ 1 + θ * (∫ ω, X ω ∂P - δ / 2) := by
        have : θ * ∫ ω, min (X ω) Mr ∂P ≤ θ * (∫ ω, X ω ∂P - δ / 4) :=
          mul_le_mul_of_nonpos_left hM hθneg.le
        nlinarith
    _ ≤ Real.exp (θ * (∫ ω, X ω ∂P - δ / 2)) := by linarith [Real.add_one_le_exp (θ * (∫ ω, X ω ∂P - δ / 2))]

/-- **Lower Chernoff bound for nonnegative i.i.d. sums** (finite mean suffices). -/
lemma chernoff_lower_nonneg {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → ℝ}
    (hX : ∀ i, Measurable (X i)) (hind : iIndepFun X P) (hid : ∀ i, IdentDistrib (X i) (X 0) P P)
    (hX0 : ∀ i ω, 0 ≤ X i ω) (hXi : Integrable (X 0) P) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c > 0, ∀ K : ℕ, P {ω | ∑ j ∈ Finset.range K, X j ω ≤ (K : ℝ) * (∫ ω, X 0 ω ∂P - δ)} ≤
      ENNReal.ofReal (Real.exp (-c * K)) := by
  obtain ⟨θ, hθ, hmgf⟩ := exists_theta_lower (hX 0) (hX0 0) hXi hδ
  refine ⟨-θ * (δ / 2), by nlinarith, fun K => ?_⟩
  have hintX : ∀ i, Integrable (fun ω => Real.exp (θ * X i ω)) P := fun i =>
    Integrable.mono' (integrable_const (1 : ℝ))
      (Real.measurable_exp.comp ((hX i).const_mul θ)).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hθ.le (hX0 i ω)))
  have hI := hind.integrable_exp_mul_sum hX (s := Finset.range K) fun i _ => hintX i
  have hsum : ∀ ω, ∑ j ∈ Finset.range K, X j ω = (∑ j ∈ Finset.range K, X j) ω := fun ω =>
    (Finset.sum_apply _ _ _).symm
  simp_rw [hsum]
  rw [← ENNReal.ofReal_toReal (measure_ne_top P _), ← measureReal_def]
  apply ENNReal.ofReal_le_ofReal
  refine le_trans (measure_le_le_exp_mul_mgf _ hθ.le hI) ?_
  rw [hind.mgf_sum hX]
  have hm : ∀ i, mgf (X i) P θ = mgf (X 0) P θ := fun i => congrFun (mgf_congr_identDistrib (hid i)) θ
  simp only [hm, Finset.prod_const, Finset.card_range]
  calc Real.exp (-θ * (K * (∫ ω, X 0 ω ∂P - δ))) * mgf (X 0) P θ ^ K
      ≤ Real.exp (-θ * (K * (∫ ω, X 0 ω ∂P - δ))) * Real.exp (θ * (∫ ω, X 0 ω ∂P - δ / 2)) ^ K := by
        gcongr
        exact mgf_nonneg
    _ = Real.exp (-(-θ * (δ / 2)) * K) := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring

end ReflectedRWLDP.SamplePath

end Sec_Blt1

section Sec_Blt2

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The real-valued cycle areas `W_{j+1}`. -/
noncomputable def WR (U : ℕ → Ω → ℝ) (p : ℝ) (j : ℕ) (ω : Ω) : ℝ := (W (chain U ω) p (j + 1)).toReal

lemma measurable_Wchain {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (p : ℝ) (j : ℕ) :
    Measurable fun ω => W (chain U ω) p j := by
  have : (fun ω => W (chain U ω) p j) = fun ω => W (lch (useq U ω)) p j := by
    funext ω; rw [chain_eq_lch_useq]
  rw [this]; exact (measurable_W p j).comp (measurable_useq hU)

lemma measurable_WR {U : ℕ → Ω → ℝ} (hU : ∀ i, Measurable (U i)) (p : ℝ) (j : ℕ) :
    Measurable (WR U p j) := (measurable_Wchain hU p (j + 1)).ennreal_toReal

lemma measurable_toRealSnd : Measurable fun q : ℕ∞ × ℝ≥0∞ => q.2.toReal :=
  ENNReal.measurable_toReal.comp measurable_snd

lemma WR_eq_comp (U : ℕ → Ω → ℝ) (p : ℝ) (j : ℕ) :
    WR U p j = (fun q : ℕ∞ × ℝ≥0∞ => q.2.toReal) ∘ fun ω =>
      (retTime (chain U ω) (j + 1) - retTime (chain U ω) j, W (chain U ω) p (j + 1)) := rfl

lemma WR_iid {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    iIndepFun (WR U p) P ∧ ∀ j, IdentDistrib (WR U p j) (WR U p 0) P P := by
  obtain ⟨hind, hid⟩ := cycles_iid_proof (p := p) h
  refine ⟨?_, fun j => ?_⟩
  · have := hind.comp (fun _ q => q.2.toReal) (fun _ => measurable_toRealSnd)
    convert this using 1
    funext i; exact WR_eq_comp U p i
  · have := (hid j).comp measurable_toRealSnd
    rw [WR_eq_comp U p j, WR_eq_comp U p 0]
    convert this using 2

lemma WR_integrable_mean {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) :
    Integrable (WR U p 0) P ∧ ∫ ω, WR U p 0 ω ∂P = (∫⁻ ω, W (chain U ω) p 1 ∂P).toReal := by
  obtain ⟨_, _, hW⟩ := cycle_means_proof h
  have hm := (measurable_Wchain h.measurable p 1).aemeasurable (μ := P)
  exact ⟨integrable_toReal_of_lintegral_ne_top hm hW.ne,
    integral_toReal hm (ae_lt_top' hm hW.ne)⟩

lemma sum_Ioc_zero_eq_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (L : ℕ) :
    ∑ j ∈ Finset.Ioc 0 L, f j = ∑ j ∈ Finset.range L, f (j + 1) := by
  induction L with
  | zero => simp
  | succ L ih => rw [Finset.sum_Ioc_succ_top (Nat.zero_le L), ih, Finset.sum_range_succ]

lemma lt_ofReal_imp (U : ℕ → Ω → ℝ) (p : ℝ) (L : ℕ) (x : ℝ) (ω : Ω)
    (hlt : ∑ j ∈ Finset.Ioc 0 L, W (chain U ω) p j < ENNReal.ofReal x) :
    ∑ j ∈ Finset.range L, WR U p j ω < x := by
  rw [sum_Ioc_zero_eq_range] at hlt
  have hne : ∑ j ∈ Finset.range L, W (chain U ω) p (j + 1) ≠ ⊤ := ne_top_of_lt hlt
  have := ENNReal.toReal_lt_of_lt_ofReal hlt
  rwa [ENNReal.toReal_sum (fun j hj => ENNReal.sum_ne_top.mp hne j hj)] at this

/-- One block of consecutive cycles has the law of the first ones. -/
lemma block_law {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p) {a b : ℕ}
    (hab : a ≤ b) (c : ℝ≥0∞) :
    P {ω | ∑ j ∈ Finset.Ioc a b, W (chain U ω) p j < c} =
      P {ω | ∑ j ∈ Finset.Ioc 0 (b - a), W (chain U ω) p j < c} := by
  haveI := h.isProbability
  have hU := h.measurable
  have hmeas : ∀ a b : ℕ, MeasurableSet {ω | c ≤ ∑ j ∈ Finset.Ioc a b, W (chain U ω) p j} := by
    intro a b
    exact measurableSet_le measurable_const
      (Finset.measurable_sum _ fun j _ => measurable_Wchain hU p j)
  have key := cycle_blocks_indep_proof h 1 ![a, b]
    (by intro i j hij; fin_cases i <;> fin_cases j <;> simp_all [Fin.le_def]) ![c]
  simp only [Fin.prod_univ_one] at key
  have e1 : {ω | ∀ l : Fin 1, (![c] : Fin 1 → ℝ≥0∞) l ≤
      ∑ j ∈ Finset.Ioc ((![a, b] : Fin 2 → ℕ) l.castSucc) ((![a, b] : Fin 2 → ℕ) l.succ),
        W (chain U ω) p j} = {ω | c ≤ ∑ j ∈ Finset.Ioc a b, W (chain U ω) p j} := by
    ext ω; simp [Fin.forall_fin_one]
  have e2 : {ω | (![c] : Fin 1 → ℝ≥0∞) 0 ≤
      ∑ j ∈ Finset.Ioc 0 ((![a, b] : Fin 2 → ℕ) (0 : Fin 1).succ -
        (![a, b] : Fin 2 → ℕ) (0 : Fin 1).castSucc), W (chain U ω) p j} =
      {ω | c ≤ ∑ j ∈ Finset.Ioc 0 (b - a), W (chain U ω) p j} := by
    ext ω; simp
  rw [e1, e2] at key
  have c1 : {ω | ∑ j ∈ Finset.Ioc a b, W (chain U ω) p j < c} =
      {ω | c ≤ ∑ j ∈ Finset.Ioc a b, W (chain U ω) p j}ᶜ := by ext ω; simp
  have c2 : {ω | ∑ j ∈ Finset.Ioc 0 (b - a), W (chain U ω) p j < c} =
      {ω | c ≤ ∑ j ∈ Finset.Ioc 0 (b - a), W (chain U ω) p j}ᶜ := by ext ω; simp
  rw [c1, c2, prob_compl_eq_one_sub (hmeas a b), prob_compl_eq_one_sub (hmeas 0 (b - a)), key]

end ReflectedRWLDP.SamplePath

end Sec_Blt2

section Sec_Blt3

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

namespace ReflectedRWLDP.SamplePath

variable {Ω : Type*} [MeasurableSpace Ω]

lemma eventually_le_of_limsup_bot' {f : ℕ → EReal} (h : limsup f atTop = ⊥) (C : ℝ) :
    ∀ᶠ n in atTop, f n ≤ (C : EReal) := by
  have hlt : limsup f atTop < (C : EReal) := by rw [h]; exact EReal.bot_lt_coe C
  exact (eventually_lt_of_limsup_lt hlt).mono fun n hn => hn.le

/-- **Lower tail of a renewal block.** -/
theorem block_lower_tail_proof {P : Measure Ω} {U : ℕ → Ω → ℝ} {p : ℝ} (h : Standing P U p)
    (s t b : ℝ) (hs : 0 ≤ s) (hst : s < t) (hb : b < lam P U p * (t - s)) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * s)) (Ncount (chain U ω) (n * t)),
          W (chain U ω) p j < ENNReal.ofReal (n * b)})) atTop = ⊥ := by
  haveI := h.isProbability
  have hU := h.measurable
  set m := (∫⁻ ω, ENat.toENNReal (retTime (chain U ω) 1) ∂P).toReal with hmdef
  set mW := (∫⁻ ω, W (chain U ω) p 1 ∂P).toReal with hmWdef
  have hm1 : 1 ≤ m := by
    obtain ⟨h1, h2, _⟩ := cycle_means_proof h
    have := ENNReal.toReal_mono h2.ne h1; simpa using this
  have hm : 0 < m := by linarith
  have hlam : lam P U p = mW / m := by unfold lam; rw [ENNReal.toReal_div]
  apply eq_bot_of_forall_le
  intro C
  refine limsup_le_of_le (by isBoundedDefault) ?_
  -- trivial case `b ≤ 0`
  rcases le_or_gt b 0 with hb0 | hb0
  · filter_upwards [speed_pos' h.p_pos] with n hn
    have hempty : {ω | ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * s)) (Ncount (chain U ω) (n * t)),
        W (chain U ω) p j < ENNReal.ofReal (n * b)} = ∅ := by
      ext ω
      simp only [mem_setOf_eq, mem_empty_iff_false, iff_false, not_lt]
      rw [ENNReal.ofReal_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg n) hb0)]
      exact zero_le
    rw [hempty, measure_empty, speedLog_zero hn]; exact bot_le
  -- parameters
  set D := (t - s) / m
  have hD : 0 < D := div_pos (by linarith) hm
  have hDmW : b < D * mW := by
    rw [hlam] at hb; simp only [D]
    calc b < mW / m * (t - s) := hb
      _ = (t - s) / m * mW := by ring
  have hmW : 0 < mW := by
    by_contra hc; push Not at hc
    have : D * mW ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hD.le hc
    linarith
  set η := (1 - b / (D * mW)) / 2
  have hbr : b / (D * mW) < 1 := (div_lt_one (by positivity)).mpr hDmW
  have hη : 0 < η := by simp only [η]; linarith
  have hη1 : η < 1 := by
    simp only [η]; have : 0 < b / (D * mW) := by positivity
    linarith
  set ε := D * η / 2
  have hε : 0 < ε := by positivity
  set δ := mW * η
  have hδ : 0 < δ := by positivity
  set g := D * mW * (1 - η) ^ 2 - b
  have hg : 0 < g := by
    have : (1 - η) ^ 2 > 1 - 2 * η := by nlinarith
    have hb' : b = D * mW * (1 - 2 * η) := by
      simp only [η]; field_simp; ring
    simp only [g]; rw [hb']; nlinarith [mul_pos hD hmW]
  -- the Chernoff bound for the cycle areas
  obtain ⟨hind, hid⟩ := WR_iid (p := p) h
  obtain ⟨hint, hmean⟩ := WR_integrable_mean (p := p) h
  obtain ⟨c, hc, hch⟩ := chernoff_lower_nonneg (measurable_WR hU p) hind hid
    (fun j ω => ENNReal.toReal_nonneg) hint hδ
  rw [hmean, ← hmWdef] at hch
  -- window events
  have hws := renewal_conc_proof h s ε hs hε
  have hwt := renewal_conc_proof h t ε (by linarith) hε
  rw [← hmdef] at hws hwt
  -- main term
  set Bn : ℕ → ℝ≥0∞ := fun n => P {ω | ∑ j ∈ Finset.range
    (⌊(n : ℝ) * (t / m - ε)⌋₊ - ⌊(n : ℝ) * (s / m + ε)⌋₊), WR U p j ω < n * b}
  have hB : ∀ C' : ℝ, ∀ᶠ n : ℕ in atTop, speedLog ((n : ℝ) ^ alpha p) (Bn n) ≤ (C' : EReal) := by
    intro C'
    refine speedLog_le_of_linear h.p_pos (show 0 < c * (D - 2 * ε) / 2 by
      have : D - 2 * ε = D * (1 - η) := by simp only [ε]; ring
      rw [this]; have : 0 < 1 - η := by linarith
      positivity) ?_ C'
    filter_upwards [eventually_ge_atTop ⌈mW / g⌉₊,
      eventually_ge_atTop ⌈2 / (D - 2 * ε)⌉₊] with n hn1 hn2
    have hD2 : D - 2 * ε = D * (1 - η) := by simp only [ε]; ring
    have hD2pos : 0 < D - 2 * ε := by rw [hD2]; exact mul_pos hD (by linarith)
    have hn1' : mW ≤ n * g := (div_le_iff₀ hg).mp (le_trans (Nat.le_ceil _) (by exact_mod_cast hn1))
    have hn2' : 2 ≤ n * (D - 2 * ε) :=
      (div_le_iff₀ hD2pos).mp (le_trans (Nat.le_ceil _) (by exact_mod_cast hn2))
    set bb := ⌊(n : ℝ) * (s / m + ε)⌋₊
    set ee := ⌊(n : ℝ) * (t / m - ε)⌋₊
    set L := ee - bb
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hbb : (bb : ℝ) ≤ n * (s / m + ε) := Nat.floor_le (by positivity)
    have hee : (n : ℝ) * (t / m - ε) < ee + 1 := Nat.lt_floor_add_one _
    have hbe : bb ≤ ee := by
      apply Nat.floor_le_floor
      apply mul_le_mul_of_nonneg_left _ hn0
      have : t / m - s / m = D := by simp only [D]; ring
      have : 2 * ε ≤ D := by simp only [ε]; nlinarith
      linarith
    have hL : (n : ℝ) * (D - 2 * ε) - 1 ≤ L := by
      simp only [L]; rw [Nat.cast_sub hbe]
      have : (n : ℝ) * (D - 2 * ε) = n * (t / m - ε) - n * (s / m + ε) := by
        simp only [D]; ring
      linarith
    have hfac : (D - 2 * ε) * (mW - δ) = D * mW * (1 - η) ^ 2 := by simp only [ε, δ]; ring
    have hmWδ : 0 < mW - δ := by simp only [δ]; nlinarith
    have hsub : {ω | ∑ j ∈ Finset.range L, WR U p j ω < n * b} ⊆
        {ω | ∑ j ∈ Finset.range L, WR U p j ω ≤ (L : ℝ) * (mW - δ)} := by
      intro ω hω
      simp only [mem_setOf_eq] at hω ⊢
      refine le_trans hω.le ?_
      have : (n : ℝ) * b + (n * g - mW + δ) ≤ L * (mW - δ) := by
        have := mul_le_mul_of_nonneg_right hL hmWδ.le
        have e : ((n : ℝ) * (D - 2 * ε) - 1) * (mW - δ) = n * b + (n * g - mW + δ) := by
          rw [show ((n : ℝ) * (D - 2 * ε) - 1) * (mW - δ) = n * ((D - 2 * ε) * (mW - δ)) - (mW - δ)
            by ring, hfac]
          simp only [g]; ring
        linarith
      linarith
    refine le_trans (measure_mono hsub) (le_trans (hch L) (ENNReal.ofReal_le_ofReal ?_))
    apply Real.exp_le_exp.mpr
    have : (n : ℝ) * (D - 2 * ε) / 2 ≤ L := by linarith
    nlinarith
  -- combine
  have hsum := speedLog_sum_le (Finset.univ : Finset (Fin 3)) (tendsto_speed' h.p_pos)
    (b := fun l n => ![P {ω | ¬ ((n : ℝ) * (s / m - ε) ≤ (Ncount (chain U ω) (n * s) : ℝ) ∧
          (Ncount (chain U ω) (n * s) : ℝ) ≤ (n : ℝ) * (s / m + ε))},
        P {ω | ¬ ((n : ℝ) * (t / m - ε) ≤ (Ncount (chain U ω) (n * t) : ℝ) ∧
          (Ncount (chain U ω) (n * t) : ℝ) ≤ (n : ℝ) * (t / m + ε))}, Bn n] l)
    (C := C - 1) (C' := C)
    (fun l _ => by
      fin_cases l
      · exact eventually_le_of_limsup_bot' hws _
      · exact eventually_le_of_limsup_bot' hwt _
      · exact hB _) (by linarith)
  filter_upwards [hsum, speed_pos' h.p_pos] with n e1 e2
  refine le_trans (speedLog_mono e2 ?_) e1
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.tail_cons, Matrix.head_cons]
  set bb := ⌊(n : ℝ) * (s / m + ε)⌋₊
  set ee := ⌊(n : ℝ) * (t / m - ε)⌋₊
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hbe : bb ≤ ee := by
    apply Nat.floor_le_floor
    apply mul_le_mul_of_nonneg_left _ hn0
    have : t / m - s / m = D := by simp only [D]; ring
    have : 2 * ε ≤ D := by simp only [ε]; nlinarith
    linarith
  have hBn : P {ω | ∑ j ∈ Finset.Ioc bb ee, W (chain U ω) p j < ENNReal.ofReal (n * b)} ≤ Bn n := by
    rw [block_law h hbe]
    exact measure_mono fun ω hω => lt_ofReal_imp U p _ _ ω hω
  calc P {ω | ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * s)) (Ncount (chain U ω) (n * t)),
        W (chain U ω) p j < ENNReal.ofReal (n * b)}
      ≤ P ({ω | ¬ ((n : ℝ) * (s / m - ε) ≤ (Ncount (chain U ω) (n * s) : ℝ) ∧
          (Ncount (chain U ω) (n * s) : ℝ) ≤ (n : ℝ) * (s / m + ε))} ∪
        {ω | ¬ ((n : ℝ) * (t / m - ε) ≤ (Ncount (chain U ω) (n * t) : ℝ) ∧
          (Ncount (chain U ω) (n * t) : ℝ) ≤ (n : ℝ) * (t / m + ε))} ∪
        {ω | ∑ j ∈ Finset.Ioc bb ee, W (chain U ω) p j < ENNReal.ofReal (n * b)}) := by
        apply measure_mono
        intro ω hω
        by_cases h1 : (n : ℝ) * (s / m - ε) ≤ (Ncount (chain U ω) (n * s) : ℝ) ∧
            (Ncount (chain U ω) (n * s) : ℝ) ≤ (n : ℝ) * (s / m + ε)
        · by_cases h2 : (n : ℝ) * (t / m - ε) ≤ (Ncount (chain U ω) (n * t) : ℝ) ∧
              (Ncount (chain U ω) (n * t) : ℝ) ≤ (n : ℝ) * (t / m + ε)
          · refine Or.inr ?_
            simp only [mem_setOf_eq] at hω ⊢
            refine lt_of_le_of_lt ?_ hω
            refine Finset.sum_le_sum_of_subset (Finset.Ioc_subset_Ioc ?_ ?_)
            · exact Nat.le_floor h1.2
            · calc ee ≤ ⌊((Ncount (chain U ω) (n * t) : ℕ) : ℝ)⌋₊ := Nat.floor_le_floor h2.1
                _ = _ := Nat.floor_natCast _
          · exact Or.inl (Or.inr h2)
        · exact Or.inl (Or.inl h1)
    _ ≤ _ := by
        refine le_trans (measure_union_le _ _) (add_le_add (measure_union_le _ _) hBn)

end ReflectedRWLDP.SamplePath

end Sec_Blt3

open ReflectedRWLDP.SamplePath in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : ℕ → Ω → ℝ) (p : ℝ)
    (h : Standing P U p) (s t b : ℝ) (hs : 0 ≤ s) (hst : s < t) (hb : b < lam P U p * (t - s)) :
    limsup (fun n : ℕ => speedLog ((n : ℝ) ^ alpha p)
        (P {ω | ∑ j ∈ Finset.Ioc (Ncount (chain U ω) (n * s)) (Ncount (chain U ω) (n * t)),
          W (chain U ω) p j < ENNReal.ofReal (n * b)})) atTop = ⊥ :=
  block_lower_tail_proof h s t b hs hst hb
