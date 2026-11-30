-- Prove2me | solution 1 for ForestPersuasion.Symmetric.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:42:32.906043+00:00
-- url     : https://prove2.me/submissions/db73a0c3-54ef-4f97-9644-668c3ef646ff

import Mathlib
import Definitions.hex_81.hex_96.Def_ForestPersuasion_Symmetric_Grid

open scoped NNReal ENNReal
open Classical

namespace ForestPersuasion.L2Aux

open ForestPersuasion.Symmetric

variable {n : ℕ} (I : Model n)

/-! ## Basic tools -/

/-- Add a Boolean signal to receiver `i` (all others receive `false`). -/
def embed {M : Type} (i : Fin n) (s : Fin n → M) (b : Bool) : Fin n → M × Bool :=
  fun j => (s j, if j = i then b else false)

theorem embed_fst {M : Type} (i : Fin n) (s : Fin n → M) (b : Bool) :
    (fun j => (embed i s b j).1) = s := rfl

/-- A biased coin: `true` with probability `min p 1`. -/
noncomputable def coin (p : ℝ≥0) : PMF Bool :=
  PMF.ofFintype (fun b => if b then ((min p 1 : ℝ≥0) : ℝ≥0∞) else ((1 - min p 1 : ℝ≥0) : ℝ≥0∞)) (by
    rw [Fintype.sum_bool]
    simp only [if_true, Bool.false_eq_true, if_false]
    rw [← ENNReal.coe_add, add_tsub_cancel_of_le (min_le_right p 1), ENNReal.coe_one])

theorem coin_apply (p : ℝ≥0) (b : Bool) :
    coin p b = if b then ((min p 1 : ℝ≥0) : ℝ≥0∞) else ((1 - min p 1 : ℝ≥0) : ℝ≥0∞) := rfl

/-- The refined scheme: draw the old signals, then a Boolean for receiver `i`. -/
noncomputable def step {M : Type} (σ : Scheme n M) (i : Fin n)
    (φ : Bool → (Fin n → M) → ℝ≥0) : Scheme n (M × Bool) :=
  fun w => (σ w).bind (fun s => (coin (φ w s)).map (embed i s))

theorem step_apply {M : Type} (σ : Scheme n M) (i : Fin n)
    (φ : Bool → (Fin n → M) → ℝ≥0) (w : Bool) (s' : Fin n → M × Bool) :
    step σ i φ w s' = ∑' s, σ w s * ∑' b, if s' = embed i s b then
      coin (φ w s) b else 0 := by
  simp only [step, PMF.bind_apply, PMF.map_apply]
  refine tsum_congr (fun s => ?_)
  congr 1
  refine tsum_congr (fun b => ?_)
  split_ifs <;> rfl

theorem tsum_step {M : Type} (σ : Scheme n M) (i : Fin n)
    (φ : Bool → (Fin n → M) → ℝ≥0) (w : Bool)
    (g : (Fin n → M × Bool) → ℝ≥0∞) :
    ∑' s', step σ i φ w s' * g s' =
      ∑' s, σ w s * ∑' b, coin (φ w s) b * g (embed i s b) := by
  simp_rw [step_apply, ← ENNReal.tsum_mul_right]
  rw [ENNReal.tsum_comm]
  congr 1; funext s
  simp_rw [mul_assoc, ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  congr 1
  rw [ENNReal.tsum_comm]
  congr 1; funext b
  rw [tsum_eq_single (embed i s b)]
  · simp
  · intro t ht; simp [ht]

theorem step_support {M : Type} (σ : Scheme n M) (i : Fin n)
    (φ : Bool → (Fin n → M) → ℝ≥0) (w : Bool) (s' : Fin n → M × Bool)
    (h : step σ i φ w s' ≠ 0) :
    ∃ s b, s' = embed i s b ∧ σ w s ≠ 0 ∧ coin (φ w s) b ≠ 0 := by
  have : s' ∈ (step σ i φ w).support := h
  rw [step, PMF.mem_support_bind_iff] at this
  obtain ⟨s, hs, hs'⟩ := this
  rw [PMF.mem_support_map_iff] at hs'
  obtain ⟨b, hb, rfl⟩ := hs'
  rw [PMF.mem_support_iff] at hs hb
  exact ⟨s, b, rfl, hs, hb⟩

theorem step_ne_zero {M : Type} (σ : Scheme n M) (i : Fin n)
    (φ : Bool → (Fin n → M) → ℝ≥0) (w : Bool) (s : Fin n → M) (b : Bool)
    (hs : σ w s ≠ 0) (hb : coin (φ w s) b ≠ 0) : step σ i φ w (embed i s b) ≠ 0 := by
  have : embed i s b ∈ (step σ i φ w).support := by
    rw [step, PMF.mem_support_bind_iff]
    exact ⟨s, (PMF.mem_support_iff _ _).mpr hs,
      (PMF.mem_support_map_iff _ _ _).mpr ⟨b, (PMF.mem_support_iff _ _).mpr hb, rfl⟩⟩
  exact this

/-- Bayes' rule from the two state masses. -/
noncomputable def post (μ : ℝ) (a b : ℝ≥0∞) : ℝ :=
  μ * a.toReal / (μ * a.toReal + (1 - μ) * b.toReal)

theorem posterior_eq_post {M : Type} (σ : Scheme n M) (i : Fin n) (s : Fin n → M) :
    posterior I σ i s = post I.prior (observationMass I σ true i (observe I i s))
      (observationMass I σ false i (observe I i s)) := rfl

theorem post_smul (μ : ℝ) (a b c : ℝ≥0∞) (hc : c ≠ 0) (hc' : c ≠ ⊤) :
    post μ (c * a) (c * b) = post μ a b := by
  unfold post
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  have hc0 : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hc, hc'⟩
  rw [show μ * (c.toReal * a.toReal) + (1 - μ) * (c.toReal * b.toReal) =
      c.toReal * (μ * a.toReal + (1 - μ) * b.toReal) by ring,
    show μ * (c.toReal * a.toReal) = c.toReal * (μ * a.toReal) by ring, mul_div_mul_left _ _ hc0]

theorem observationMass_eq {M : Type} (σ : Scheme n M) (w : Bool) (j : Fin n)
    (o : Observation I M j) :
    observationMass I σ w j o = ∑' s, σ w s * (if observe I j s = o then 1 else 0) := by
  unfold observationMass
  congr 1; funext s
  split_ifs <;> simp

theorem posterior_congr {M : Type} (σ : Scheme n M) (j : Fin n) (s t : Fin n → M)
    (h : observe I j s = observe I j t) : posterior I σ j s = posterior I σ j t := by
  rw [posterior_eq_post, posterior_eq_post, h]

theorem post_nonneg (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (a b : ℝ≥0∞) : 0 ≤ post μ a b := by
  unfold post
  apply div_nonneg
  · exact mul_nonneg hμ0.le ENNReal.toReal_nonneg
  · exact add_nonneg (mul_nonneg hμ0.le ENNReal.toReal_nonneg)
      (mul_nonneg (by linarith) ENNReal.toReal_nonneg)

theorem post_le_one (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (a b : ℝ≥0∞) : post μ a b ≤ 1 := by
  unfold post
  apply div_le_one_of_le₀
  · have : 0 ≤ (1 - μ) * b.toReal := mul_nonneg (by linarith) ENNReal.toReal_nonneg
    linarith
  · exact add_nonneg (mul_nonneg hμ0.le ENNReal.toReal_nonneg)
      (mul_nonneg (by linarith) ENNReal.toReal_nonneg)

/-! ## Splitting kernel -/

/-- Largest grid point below `q` (default 0). -/
noncomputable def gLo (T : Finset ℝ) (q : ℝ) : ℝ :=
  if h : (T.filter (· ≤ q)).Nonempty then (T.filter (· ≤ q)).max' h else 0

/-- Smallest grid point above `q` (default 1). -/
noncomputable def gHi (T : Finset ℝ) (q : ℝ) : ℝ :=
  if h : (T.filter (q ≤ ·)).Nonempty then (T.filter (q ≤ ·)).min' h else 1

/-- The splitting kernel for a mass vector `m` on `T` with mean `q` not in `T`. -/
noncomputable def ker (T : Finset ℝ) (m : ℝ → ℝ) (q lo hi : ℝ) (z : ℝ) : ℝ :=
  let D := ∑ x ∈ T.filter (fun x => ¬ x < q), m x * (x - q)
  let L0 := ∑ x ∈ T.filter (· < q), m x
  let H0 := ∑ x ∈ T.filter (fun x => ¬ x < q), m x
  let β := (hi - q) / (hi - lo)
  if z < q then β * (D + (q - lo) * H0) / D else β * (D - (q - lo) * L0) / D

noncomputable def splitK (T : Finset ℝ) (m : ℝ → ℝ) (q : ℝ) : ℝ → ℝ :=
  if q ∈ T then fun _ => 1 else ker T m q (gLo T q) (gHi T q)

noncomputable def Kr (Φ : ℝ → ℝ) (b : Bool) (z : ℝ) : ℝ := if b then Φ z else 1 - Φ z

theorem ker_spec (T : Finset ℝ) (m : ℝ → ℝ) (q lo hi : ℝ) (hqT : q ∉ T) (hlo : lo < q)
    (hhi : q < hi) (hL : ∀ z ∈ T, z < q → z ≤ lo) (hH : ∀ z ∈ T, q < z → hi ≤ z)
    (hm : ∀ z ∈ T, 0 ≤ m z) (hmean : ∑ z ∈ T, m z * (z - q) = 0) :
    (∀ z ∈ T, 0 ≤ ker T m q lo hi z ∧ ker T m q lo hi z ≤ 1) ∧
    ∑ z ∈ T, ker T m q lo hi z * m z * (z - lo) = 0 ∧
    ∑ z ∈ T, (1 - ker T m q lo hi z) * m z * (z - hi) = 0 := by
  set Lo := T.filter (· < q) with hLo
  set Hi := T.filter (fun x => ¬ x < q) with hHi
  set D := ∑ x ∈ Hi, m x * (x - q) with hD
  set L0 := ∑ x ∈ Lo, m x with hL0
  set H0 := ∑ x ∈ Hi, m x with hH0
  set L1 := ∑ x ∈ Lo, m x * (x - q) with hL1
  set β := (hi - q) / (hi - lo) with hβ
  have hHiq : ∀ z ∈ Hi, q < z := by
    intro z hz
    rw [hHi, Finset.mem_filter] at hz
    rcases lt_or_eq_of_le (not_lt.mp hz.2) with h | h
    · exact h
    · exact absurd (h ▸ hz.1) hqT
  have hmean' : L1 + D = 0 := by
    rw [hL1, hD, hLo, hHi, Finset.sum_filter_add_sum_filter_not]; exact hmean
  have hDH : (hi - q) * H0 ≤ D := by
    rw [hH0, hD, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro z hz
    have h1 := hHiq z hz
    have h2 := hH z (Finset.mem_filter.mp hz).1 h1
    have h3 := hm z (Finset.mem_filter.mp hz).1
    nlinarith
  have hDL : (q - lo) * L0 ≤ D := by
    have : (q - lo) * L0 ≤ -L1 := by
      rw [hL0, hL1, Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro z hz
      have h1 := (Finset.mem_filter.mp hz).2
      have h2 := hL z (Finset.mem_filter.mp hz).1 h1
      have h3 := hm z (Finset.mem_filter.mp hz).1
      nlinarith
    linarith
  have hL0n : 0 ≤ L0 := Finset.sum_nonneg (fun z hz => hm z (Finset.mem_filter.mp hz).1)
  have hH0n : 0 ≤ H0 := Finset.sum_nonneg (fun z hz => hm z (Finset.mem_filter.mp hz).1)
  have hβ0 : 0 ≤ β := div_nonneg (by linarith) (by linarith)
  have hβ1 : β ≤ 1 := div_le_one_of_le₀ (by linarith) (by linarith)
  -- sums split
  have hsplit : ∀ f : ℝ → ℝ, ∑ z ∈ T, f z = ∑ z ∈ Lo, f z + ∑ z ∈ Hi, f z := fun f => by
    rw [hLo, hHi, Finset.sum_filter_add_sum_filter_not]
  have hkLo : ∀ z ∈ Lo, ker T m q lo hi z = β * (D + (q - lo) * H0) / D := by
    intro z hz
    simp only [ker]; rw [if_pos (Finset.mem_filter.mp hz).2]
  have hkHi : ∀ z ∈ Hi, ker T m q lo hi z = β * (D - (q - lo) * L0) / D := by
    intro z hz
    simp only [ker]; rw [if_neg (Finset.mem_filter.mp hz).2]
  have hlin : ∀ (S : Finset ℝ) (c : ℝ), ∑ z ∈ S, m z * (z - c) =
      ∑ z ∈ S, m z * (z - q) + (q - c) * ∑ z ∈ S, m z := by
    intro S c
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  have e1 : ∑ z ∈ Lo, m z * (z - lo) = L1 + (q - lo) * L0 := hlin Lo lo
  have e2 : ∑ z ∈ Hi, m z * (z - lo) = D + (q - lo) * H0 := hlin Hi lo
  have e3 : ∑ z ∈ Lo, m z * (z - hi) = L1 + (q - hi) * L0 := hlin Lo hi
  have e4 : ∑ z ∈ Hi, m z * (z - hi) = D + (q - hi) * H0 := hlin Hi hi
  rcases eq_or_lt_of_le (le_trans (mul_nonneg (by linarith) hL0n) hDL) with hD0 | hDpos
  · -- D = 0: all masses vanish
    have hH00 : H0 = 0 := by
      have : (hi - q) * H0 ≤ 0 := hD0 ▸ hDH
      have : H0 ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      linarith
    have hL00 : L0 = 0 := by
      have : (q - lo) * L0 ≤ 0 := hD0 ▸ hDL
      have : L0 ≤ 0 := by
        by_contra hc; push Not at hc; nlinarith
      linarith
    have hk0 : ∀ z, ker T m q lo hi z = 0 := by
      intro z; simp only [ker]; rw [← hD, ← hD0]; split_ifs <;> simp
    refine ⟨fun z _ => by rw [hk0]; norm_num, ?_, ?_⟩
    · simp [hk0]
    · simp only [hk0, sub_zero, one_mul]
      rw [hsplit, e3, e4, hL00, hH00, ← hD0]
      linarith
  · have hDne : D ≠ 0 := hDpos.ne'
    refine ⟨fun z hz => ?_, ?_, ?_⟩
    · by_cases hzq : z < q
      · have hz' : z ∈ Lo := Finset.mem_filter.mpr ⟨hz, hzq⟩
        rw [hkLo z hz']
        constructor
        · apply div_nonneg _ hDpos.le
          exact mul_nonneg hβ0 (add_nonneg hDpos.le (mul_nonneg (by linarith) hH0n))
        · rw [div_le_one hDpos, hβ, div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
          nlinarith
      · have hz' : z ∈ Hi := Finset.mem_filter.mpr ⟨hz, hzq⟩
        rw [hkHi z hz']
        constructor
        · apply div_nonneg _ hDpos.le
          exact mul_nonneg hβ0 (by linarith)
        · rw [div_le_one hDpos]
          have : D - (q - lo) * L0 ≤ D := by nlinarith
          calc β * (D - (q - lo) * L0) ≤ 1 * D := by
                apply mul_le_mul hβ1 this (by linarith) (by norm_num)
            _ = D := one_mul D
    · have sL : ∑ z ∈ Lo, ker T m q lo hi z * m z * (z - lo) =
          β * (D + (q - lo) * H0) / D * ∑ z ∈ Lo, m z * (z - lo) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z hz => by rw [hkLo z hz, mul_assoc])
      have sH : ∑ z ∈ Hi, ker T m q lo hi z * m z * (z - lo) =
          β * (D - (q - lo) * L0) / D * ∑ z ∈ Hi, m z * (z - lo) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z hz => by rw [hkHi z hz, mul_assoc])
      rw [hsplit, sL, sH, e1, e2]
      have : L1 = -D := by linarith
      rw [this]; ring
    · have sL : ∑ z ∈ Lo, (1 - ker T m q lo hi z) * m z * (z - hi) =
          (1 - β * (D + (q - lo) * H0) / D) * ∑ z ∈ Lo, m z * (z - hi) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z hz => by rw [hkLo z hz, mul_assoc])
      have sH : ∑ z ∈ Hi, (1 - ker T m q lo hi z) * m z * (z - hi) =
          (1 - β * (D - (q - lo) * L0) / D) * ∑ z ∈ Hi, m z * (z - hi) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun z hz => by rw [hkHi z hz, mul_assoc])
      rw [hsplit, sL, sH, e3, e4]
      have : L1 = -D := by linarith
      rw [this, hβ]
      have : hi - lo ≠ 0 := by linarith
      field_simp
      ring

theorem gLo_spec (T : Finset ℝ) (q : ℝ) (h0 : (0:ℝ) ∈ T) (hq0 : 0 ≤ q) :
    gLo T q ∈ T ∧ gLo T q ≤ q ∧ ∀ z ∈ T, z ≤ q → z ≤ gLo T q := by
  have hne : (T.filter (· ≤ q)).Nonempty := ⟨0, Finset.mem_filter.mpr ⟨h0, hq0⟩⟩
  have hm := Finset.max'_mem _ hne
  unfold gLo; rw [dif_pos hne]
  refine ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, fun z hz hzq => ?_⟩
  exact Finset.le_max' _ z (Finset.mem_filter.mpr ⟨hz, hzq⟩)

theorem gHi_spec (T : Finset ℝ) (q : ℝ) (h1 : (1:ℝ) ∈ T) (hq1 : q ≤ 1) :
    gHi T q ∈ T ∧ q ≤ gHi T q ∧ ∀ z ∈ T, q ≤ z → gHi T q ≤ z := by
  have hne : (T.filter (q ≤ ·)).Nonempty := ⟨1, Finset.mem_filter.mpr ⟨h1, hq1⟩⟩
  have hm := Finset.min'_mem _ hne
  unfold gHi; rw [dif_pos hne]
  refine ⟨(Finset.mem_filter.mp hm).1, (Finset.mem_filter.mp hm).2, fun z hz hzq => ?_⟩
  exact Finset.min'_le _ z (Finset.mem_filter.mpr ⟨hz, hzq⟩)

theorem splitK_spec (T : Finset ℝ) (m : ℝ → ℝ) (q : ℝ) (h0 : (0:ℝ) ∈ T) (h1 : (1:ℝ) ∈ T)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hm : ∀ z ∈ T, 0 ≤ m z)
    (hmean : ∑ z ∈ T, m z * (z - q) = 0) :
    (∀ z ∈ T, 0 ≤ splitK T m q z ∧ splitK T m q z ≤ 1) ∧
    ∀ b : Bool, ∃ c ∈ T, (∀ t ∈ T, t ≤ q → t ≤ c) ∧
      ∑ z ∈ T, Kr (splitK T m q) b z * m z * z = c * ∑ z ∈ T, Kr (splitK T m q) b z * m z := by
  by_cases hqT : q ∈ T
  · have hK : splitK T m q = fun _ => 1 := by unfold splitK; rw [if_pos hqT]
    have hzm : ∑ z ∈ T, m z * z = q * ∑ z ∈ T, m z := by
      rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← hmean]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    refine ⟨fun z _ => by rw [hK]; norm_num, fun b => ⟨q, hqT, fun t _ h => h, ?_⟩⟩
    cases b <;> simp only [Kr, hK, if_true, Bool.false_eq_true, if_false, sub_self, zero_mul,
      Finset.sum_const_zero, mul_zero, one_mul]
    exact hzm
  · have hK : splitK T m q = ker T m q (gLo T q) (gHi T q) := by unfold splitK; rw [if_neg hqT]
    obtain ⟨hloT, hloq, hloM⟩ := gLo_spec T q h0 hq0
    obtain ⟨hhiT, hhiq, hhiM⟩ := gHi_spec T q h1 hq1
    have hlo : gLo T q < q := lt_of_le_of_ne hloq (fun h => hqT (h ▸ hloT))
    have hhi : q < gHi T q := lt_of_le_of_ne hhiq (fun h => hqT (h ▸ hhiT))
    obtain ⟨hb, e1, e2⟩ := ker_spec T m q (gLo T q) (gHi T q) hqT hlo hhi
      (fun z hz hzq => hloM z hz hzq.le) (fun z hz hzq => hhiM z hz hzq.le) hm hmean
    rw [hK]
    refine ⟨hb, fun b => ?_⟩
    cases b
    · refine ⟨gHi T q, hhiT, fun t _ h => h.trans hhiq, ?_⟩
      simp only [Kr, Bool.false_eq_true, if_false]
      rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← e2]
      exact Finset.sum_congr rfl (fun z _ => by ring)
    · refine ⟨gLo T q, hloT, fun t ht h => hloM t ht h, ?_⟩
      simp only [Kr, if_true]
      rw [Finset.mul_sum, ← sub_eq_zero, ← Finset.sum_sub_distrib, ← e1]
      exact Finset.sum_congr rfl (fun z _ => by ring)

/-! ## Masses under the refinement -/

theorem coin_toReal (x : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (b : Bool) :
    (coin x.toNNReal b).toReal = if b then x else 1 - x := by
  have hle : x.toNNReal ≤ 1 := Real.toNNReal_le_one.mpr h1
  rw [coin_apply, min_eq_left hle]
  cases b
  · simp only [Bool.false_eq_true, if_false, ENNReal.coe_toReal]
    rw [NNReal.coe_sub hle, Real.coe_toNNReal _ h0, NNReal.coe_one]
  · simp only [if_true, ENNReal.coe_toReal, Real.coe_toNNReal _ h0]

theorem obs_embed {M : Type} (i j : Fin n) (s t : Fin n → M) (b b' : Bool) :
    observe I j (embed i t b') = observe I j (embed i s b) ↔
      observe I j t = observe I j s ∧ (i ∈ I.hierarchy.descendants j → b' = b) := by
  constructor
  · intro h
    refine ⟨funext fun k => ?_, fun hi => ?_⟩
    · have := congrFun h k
      simp only [observe, embed, Prod.mk.injEq] at this
      exact this.1
    · have := congrFun h ⟨i, hi⟩
      simp only [observe, embed, Prod.mk.injEq, if_true] at this
      exact this.2
  · rintro ⟨h1, h2⟩
    funext k
    have hk := congrFun h1 k
    simp only [observe] at hk
    simp only [observe, embed, hk]
    by_cases hki : k.val = i
    · have : i ∈ I.hierarchy.descendants j := hki ▸ k.2
      simp [hki, h2 this]
    · simp [hki]

theorem massStep {M : Type} (σ : Scheme n M) (i j : Fin n) (φ : Bool → (Fin n → M) → ℝ≥0)
    (w : Bool) (s : Fin n → M) (b : Bool) :
    observationMass I (step σ i φ) w j (observe I j (embed i s b)) =
      ∑' t, σ w t * ∑' b', coin (φ w t) b' *
        (if observe I j (embed i t b') = observe I j (embed i s b) then 1 else 0) := by
  rw [observationMass_eq, tsum_step]
  refine tsum_congr (fun t => ?_)
  congr 1
  refine tsum_congr (fun b' => ?_)
  congr 1
  split_ifs <;> rfl

theorem massStep_nmem {M : Type} (σ : Scheme n M) (i j : Fin n) (φ : Bool → (Fin n → M) → ℝ≥0)
    (w : Bool) (s : Fin n → M) (b : Bool) (hj : i ∉ I.hierarchy.descendants j) :
    observationMass I (step σ i φ) w j (observe I j (embed i s b)) =
      observationMass I σ w j (observe I j s) := by
  rw [massStep, observationMass_eq]
  refine tsum_congr (fun t => ?_)
  congr 1
  simp_rw [obs_embed, hj, false_imp_iff, and_true]
  rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]

theorem massStep_mem {M : Type} (σ : Scheme n M) (i j : Fin n) (φ : Bool → (Fin n → M) → ℝ≥0)
    (w : Bool) (s : Fin n → M) (b : Bool) (hj : i ∈ I.hierarchy.descendants j) :
    observationMass I (step σ i φ) w j (observe I j (embed i s b)) =
      ∑' t, (if observe I j t = observe I j s then σ w t else 0) * coin (φ w t) b := by
  rw [massStep]
  refine tsum_congr (fun t => ?_)
  simp_rw [obs_embed, hj, true_imp_iff]
  by_cases h : observe I j t = observe I j s
  · simp only [h, true_and, if_true]
    rw [tsum_fintype, Fintype.sum_bool]
    cases b <;> simp
  · simp [h]

theorem mass_le_one {M : Type} (σ : Scheme n M) (w : Bool) (j : Fin n) (o : Observation I M j) :
    observationMass I σ w j o ≤ 1 := by
  unfold observationMass
  calc ∑' s, (if observe I j s = o then σ w s else 0) ≤ ∑' s, σ w s :=
        ENNReal.tsum_le_tsum (fun s => by split_ifs <;> simp)
    _ = 1 := PMF.tsum_coe _

theorem mass_ne_top {M : Type} (σ : Scheme n M) (w : Bool) (j : Fin n) (o : Observation I M j) :
    observationMass I σ w j o ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mass_le_one I σ w j o)

theorem denom_pos {M : Type} (σ : Scheme n M) (hμ0 : 0 < I.prior) (hμ1 : I.prior < 1)
    (w : Bool) (j : Fin n) (s : Fin n → M) (hs : σ w s ≠ 0) :
    0 < I.prior * (observationMass I σ true j (observe I j s)).toReal +
      (1 - I.prior) * (observationMass I σ false j (observe I j s)).toReal := by
  have hge : σ w s ≤ observationMass I σ w j (observe I j s) := by
    unfold observationMass
    calc σ w s = if observe I j s = observe I j s then σ w s else 0 := by simp
      _ ≤ _ := ENNReal.le_tsum (f := fun t => if observe I j t = observe I j s then σ w t else 0) s
  have hpos : 0 < (observationMass I σ w j (observe I j s)).toReal :=
    ENNReal.toReal_pos (ne_of_gt (lt_of_lt_of_le (pos_iff_ne_zero.mpr hs) hge))
      (mass_ne_top I σ w j _)
  have h1 := ENNReal.toReal_nonneg (a := observationMass I σ true j (observe I j s))
  have h2 := ENNReal.toReal_nonneg (a := observationMass I σ false j (observe I j s))
  cases w
  · have : 0 < (1 - I.prior) * (observationMass I σ false j (observe I j s)).toReal :=
      mul_pos (by linarith) hpos
    nlinarith
  · have : 0 < I.prior * (observationMass I σ true j (observe I j s)).toReal :=
      mul_pos hμ0 hpos
    nlinarith

/-! ## Grid and adoption facts -/

theorem theta_bounds (hI : I.Valid) (z : ℝ) (hz : z ∈ theta I) : 0 ≤ z ∧ z ≤ 1 := by
  unfold theta at hz
  rw [Finset.mem_insert, Finset.mem_insert, Finset.mem_image] at hz
  rcases hz with rfl | rfl | ⟨j, -, rfl⟩
  · norm_num
  · norm_num
  · obtain ⟨hA, hB⟩ := hI.2.2.2 j
    unfold threshold
    simp only
    have hB' : 0 < I.receiverUtility j false false - I.receiverUtility j false true := by linarith
    constructor
    · exact div_nonneg hB'.le (by linarith)
    · exact div_le_one_of_le₀ (by linarith) (by linarith)

theorem zero_mem_theta : (0 : ℝ) ∈ theta I := by unfold theta; simp
theorem one_mem_theta : (1 : ℝ) ∈ theta I := by unfold theta; simp
theorem threshold_mem_theta (j : Fin n) : threshold I j ∈ theta I := by unfold theta; simp

theorem adopts_iff (hI : I.Valid) (j : Fin n) (p : ℝ) : adopts I j p ↔ threshold I j ≤ p := by
  obtain ⟨hA, hB⟩ := hI.2.2.2 j
  unfold adopts threshold
  simp only
  have hpos : 0 < I.receiverUtility j true true - I.receiverUtility j true false +
      (I.receiverUtility j false false - I.receiverUtility j false true) := by linarith
  rw [div_le_iff₀ hpos]
  constructor <;> intro h <;> nlinarith

/-! ## Descendant sets -/

theorem desc_sub {a b : Fin n} (h : Relation.ReflTransGen I.hierarchy.Edge a b) :
    I.hierarchy.descendants b ⊆ I.hierarchy.descendants a := by
  intro k hk
  unfold Hierarchy.descendants at hk ⊢
  rw [Finset.mem_filter] at hk ⊢
  exact ⟨hk.1, h.trans hk.2⟩

theorem obs_restrict {M : Type} {a b : Fin n}
    (hsub : I.hierarchy.descendants a ⊆ I.hierarchy.descendants b) {s t : Fin n → M}
    (h : observe I b t = observe I b s) : observe I a t = observe I a s :=
  funext fun k => congrFun h ⟨k.1, hsub k.2⟩

/-! ## The fiber identity and the tower property -/

theorem fiber {M : Type} (σ : Scheme n M) (w : Bool) (j : Fin n) (F : Observation I M j → Prop) :
    ∑' t, (if F (observe I j t) then σ w t else 0) =
      ∑' o', if F o' then observationMass I σ w j o' else 0 := by
  have : ∀ o', (if F o' then observationMass I σ w j o' else 0) =
      ∑' t, if observe I j t = o' then (if F o' then σ w t else 0) else 0 := by
    intro o'
    unfold observationMass
    by_cases hF : F o' <;> simp [hF]
  rw [tsum_congr this, ENNReal.tsum_comm]
  refine tsum_congr (fun t => ?_)
  rw [tsum_eq_single (observe I j t)]
  · simp
  · intro o' ho'; rw [if_neg (Ne.symm ho')]

theorem post_tower (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (a b : ℝ≥0∞) (z : ℝ)
    (h : post μ a b = z) : (1 - z) * (μ * a.toReal) = z * ((1 - μ) * b.toReal) := by
  unfold post at h
  have hx : 0 ≤ μ * a.toReal := mul_nonneg hμ0.le ENNReal.toReal_nonneg
  have hy : 0 ≤ (1 - μ) * b.toReal := mul_nonneg (by linarith) ENNReal.toReal_nonneg
  by_cases hd : μ * a.toReal + (1 - μ) * b.toReal = 0
  · have h1 : μ * a.toReal = 0 := by linarith
    have h2 : (1 - μ) * b.toReal = 0 := by linarith
    rw [h1, h2]; ring
  · rw [← h]
    field_simp
    ring

theorem post_tower' (μ : ℝ) (hμ0 : 0 < μ) (hμ1 : μ < 1) (a b : ℝ≥0∞) (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) (h : post μ a b = z) :
    ENNReal.ofReal ((1 - z) * μ) * a = ENNReal.ofReal (z * (1 - μ)) * b := by
  rw [← ENNReal.toReal_eq_toReal_iff' (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb), ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (mul_nonneg (by linarith) hμ0.le),
    ENNReal.toReal_ofReal (mul_nonneg hz0 (by linarith))]
  have := post_tower μ hμ0 hμ1 a b z h
  linarith

/-! ## The refinement at receiver `i` -/

section Refine

variable {M : Type} (σ : Scheme n M) (i : Fin n)

/-- The grid-valued statistic that receiver `i`'s new signal may depend on: the state at a
root, the parent's posterior otherwise. -/
noncomputable def Yf (w : Bool) (t : Fin n → M) : ℝ :=
  (I.hierarchy.parent i).elim (if w then 1 else 0) (fun p => posterior I σ p t)

theorem Yf_some {p : Fin n} (h : I.hierarchy.parent i = some p) (w : Bool) (t : Fin n → M) :
    Yf I σ i w t = posterior I σ p t := by
  simp [Yf, h]

theorem Yf_none (h : I.hierarchy.parent i = none) (w : Bool) (t : Fin n → M) :
    Yf I σ i w t = if w then 1 else 0 := by
  simp [Yf, h]

noncomputable def Am (w : Bool) (o : Observation I M i) (z : ℝ) : ℝ≥0∞ :=
  ∑' t, if observe I i t = o ∧ Yf I σ i w t = z then σ w t else 0

noncomputable def mz (o : Observation I M i) (z : ℝ) : ℝ :=
  I.prior * (Am I σ i true o z).toReal + (1 - I.prior) * (Am I σ i false o z).toReal

noncomputable def qo (o : Observation I M i) : ℝ :=
  post I.prior (observationMass I σ true i o) (observationMass I σ false i o)

noncomputable def phiK (w : Bool) (t : Fin n → M) : ℝ≥0 :=
  (splitK (theta I) (mz I σ i (observe I i t)) (qo I σ i (observe I i t)) (Yf I σ i w t)).toNNReal

theorem Am_ne_top (w : Bool) (o : Observation I M i) (z : ℝ) : Am I σ i w o z ≠ ⊤ := by
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  unfold Am
  calc ∑' t, (if observe I i t = o ∧ Yf I σ i w t = z then σ w t else 0) ≤ ∑' t, σ w t :=
        ENNReal.tsum_le_tsum (fun s => by split_ifs <;> simp)
    _ = 1 := PMF.tsum_coe _

theorem decomp (w : Bool) (hY : ∀ t, σ w t ≠ 0 → Yf I σ i w t ∈ theta I) (o : Observation I M i)
    (g : (Fin n → M) → ℝ≥0∞) (G : ℝ → ℝ≥0∞)
    (hg : ∀ t, observe I i t = o → g t = G (Yf I σ i w t)) :
    ∑' t, (if observe I i t = o then σ w t else 0) * g t =
      ∑ z ∈ theta I, Am I σ i w o z * G z := by
  have key : ∀ t, (if observe I i t = o then σ w t else 0) * g t =
      ∑ z ∈ theta I, (if observe I i t = o ∧ Yf I σ i w t = z then σ w t else 0) * G z := by
    intro t
    by_cases hσ : σ w t = 0
    · simp [hσ]
    by_cases ho : observe I i t = o
    · rw [if_pos ho, hg t ho, Finset.sum_eq_single (Yf I σ i w t)]
      · simp [ho]
      · intro z _ hz
        rw [if_neg (fun h => hz h.2.symm), zero_mul]
      · intro h; exact absurd (hY t hσ) h
    · simp [ho]
  rw [tsum_congr key, Summable.tsum_finsetSum (fun _ _ => ENNReal.summable)]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Am, ENNReal.tsum_mul_right]

theorem mass_decomp (w : Bool) (hY : ∀ t, σ w t ≠ 0 → Yf I σ i w t ∈ theta I)
    (o : Observation I M i) :
    observationMass I σ w i o = ∑ z ∈ theta I, Am I σ i w o z := by
  have := decomp I σ i w hY o (fun _ => 1) (fun _ => 1) (fun _ _ => rfl)
  simp only [mul_one] at this
  rw [← this]; rfl

theorem tower (hI : I.Valid) (o : Observation I M i) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    (1 - z) * (I.prior * (Am I σ i true o z).toReal) =
      z * ((1 - I.prior) * (Am I σ i false o z).toReal) := by
  have hμ0 := hI.2.1
  have hμ1 := hI.2.2.1
  cases hpar : I.hierarchy.parent i with
  | none =>
    have hA : ∀ w, Am I σ i w o z = ∑' t, if observe I i t = o ∧ (if w then (1:ℝ) else 0) = z
        then σ w t else 0 := by
      intro w; unfold Am; simp_rw [Yf_none I σ i hpar]
    by_cases h1 : z = 1
    · have : Am I σ i false o z = 0 := by
        rw [hA, h1]; simp
      rw [this, h1]; simp
    · have : Am I σ i true o z = 0 := by
        rw [hA]; simp [Ne.symm h1]
      rw [this]
      by_cases h0 : z = 0
      · rw [h0]; simp
      · have : Am I σ i false o z = 0 := by
          rw [hA]; simp [Ne.symm h0]
        rw [this]; simp
  | some p =>
    have hedge : I.hierarchy.Edge p i := hpar
    have hsub : I.hierarchy.descendants i ⊆ I.hierarchy.descendants p :=
      desc_sub I (Relation.ReflTransGen.single hedge)
    let F : Observation I M p → Prop := fun o' =>
      (fun k : {j // j ∈ I.hierarchy.descendants i} => o' ⟨k.1, hsub k.2⟩) = o ∧
        post I.prior (observationMass I σ true p o') (observationMass I σ false p o') = z
    have hA : ∀ w, Am I σ i w o z = ∑' o', if F o' then observationMass I σ w p o' else 0 := by
      intro w
      refine Eq.trans ?_ ((fiber I σ w p F).trans (tsum_congr (fun o' => ?_)))
      · unfold Am
        refine tsum_congr (fun t => ?_)
        rw [Yf_some I σ i hpar]
        split_ifs with h1 h2 h2 <;> first | rfl | exact absurd h1 h2 | exact absurd h2 h1
      · split_ifs <;> rfl
    have hE : ENNReal.ofReal ((1 - z) * I.prior) * Am I σ i true o z =
        ENNReal.ofReal (z * (1 - I.prior)) * Am I σ i false o z := by
      rw [hA, hA, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
      refine tsum_congr (fun o' => ?_)
      by_cases hF : F o'
      · rw [if_pos hF, if_pos hF]
        exact post_tower' _ hμ0 hμ1 _ _ (mass_ne_top I σ true p o') (mass_ne_top I σ false p o')
          z hz0 hz1 hF.2
      · rw [if_neg hF, if_neg hF]; simp
    have := congrArg ENNReal.toReal hE
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (mul_nonneg (by linarith) hμ0.le),
      ENNReal.toReal_ofReal (mul_nonneg hz0 (by linarith))] at this
    linarith

theorem tower' (hI : I.Valid) (o : Observation I M i) (z : ℝ) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    I.prior * (Am I σ i true o z).toReal = z * mz I σ i o z := by
  have := tower I σ i hI o z hz0 hz1
  unfold mz
  linarith

theorem mz_nonneg (hI : I.Valid) (o : Observation I M i) (z : ℝ) : 0 ≤ mz I σ i o z := by
  unfold mz
  have := hI.2.1; have := hI.2.2.1
  exact add_nonneg (mul_nonneg (by linarith) ENNReal.toReal_nonneg)
    (mul_nonneg (by linarith) ENNReal.toReal_nonneg)

theorem mean_zero (hI : I.Valid) (hY : ∀ w t, σ w t ≠ 0 → Yf I σ i w t ∈ theta I)
    (o : Observation I M i) :
    ∑ z ∈ theta I, mz I σ i o z * (z - qo I σ i o) = 0 := by
  have hm1 := mass_decomp I σ i true (hY true) o
  have hm0 := mass_decomp I σ i false (hY false) o
  set a := observationMass I σ true i o
  set b := observationMass I σ false i o
  have hnum : ∑ z ∈ theta I, mz I σ i o z * z = I.prior * a.toReal := by
    rw [hm1, ENNReal.toReal_sum (fun z _ => Am_ne_top I σ i true o z), Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    obtain ⟨h0, h1⟩ := theta_bounds I hI z hz
    rw [tower' I σ i hI o z h0 h1]; ring
  have hden : ∑ z ∈ theta I, mz I σ i o z =
      I.prior * a.toReal + (1 - I.prior) * b.toReal := by
    rw [hm1, hm0, ENNReal.toReal_sum (fun z _ => Am_ne_top I σ i true o z),
      ENNReal.toReal_sum (fun z _ => Am_ne_top I σ i false o z), Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib]
    rfl
  have hsplit : ∑ z ∈ theta I, mz I σ i o z * (z - qo I σ i o) =
      ∑ z ∈ theta I, mz I σ i o z * z - qo I σ i o * ∑ z ∈ theta I, mz I σ i o z := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun z _ => by ring)
  rw [hsplit, hnum, hden]
  unfold qo post
  have hx : 0 ≤ I.prior * a.toReal := mul_nonneg hI.2.1.le ENNReal.toReal_nonneg
  have hy : 0 ≤ (1 - I.prior) * b.toReal :=
    mul_nonneg (by linarith [hI.2.2.1]) ENNReal.toReal_nonneg
  by_cases hd : I.prior * a.toReal + (1 - I.prior) * b.toReal = 0
  · have : I.prior * a.toReal = 0 := by linarith
    rw [hd, this]; simp
  · rw [div_mul_cancel₀ _ hd]; ring

theorem self_mem_desc (j : Fin n) : j ∈ I.hierarchy.descendants j := by
  unfold Hierarchy.descendants
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩

theorem masses_i (hY : ∀ w t, σ w t ≠ 0 → Yf I σ i w t ∈ theta I) (w : Bool) (s : Fin n → M)
    (b : Bool) :
    observationMass I (step σ i (phiK I σ i)) w i (observe I i (embed i s b)) =
      ∑ z ∈ theta I, Am I σ i w (observe I i s) z *
        coin ((splitK (theta I) (mz I σ i (observe I i s)) (qo I σ i (observe I i s)) z).toNNReal)
          b := by
  rw [massStep_mem I σ i i _ w s b (self_mem_desc I i)]
  exact decomp I σ i w (hY w) (observe I i s) _ _ (fun t ht => by unfold phiK; rw [ht])

theorem post_i (hI : I.Valid) (hY : ∀ w t, σ w t ≠ 0 → Yf I σ i w t ∈ theta I) (w : Bool)
    (s : Fin n → M) (b : Bool) (hs : σ w s ≠ 0) (hb : coin (phiK I σ i w s) b ≠ 0) :
    ∃ c ∈ theta I, (∀ t ∈ theta I, t ≤ posterior I σ i s → t ≤ c) ∧
      posterior I (step σ i (phiK I σ i)) i (embed i s b) = c := by
  have hμ0 := hI.2.1
  have hμ1 := hI.2.2.1
  obtain ⟨hΦ, hc⟩ := splitK_spec (theta I) (mz I σ i (observe I i s)) (qo I σ i (observe I i s))
    (zero_mem_theta I) (one_mem_theta I) (post_nonneg _ hμ0 hμ1 _ _) (post_le_one _ hμ0 hμ1 _ _)
    (fun z _ => mz_nonneg I σ i hI _ z) (mean_zero I σ i hI hY _)
  obtain ⟨c, hcT, hcle, hceq⟩ := hc b
  refine ⟨c, hcT, hcle, ?_⟩
  have hreal : ∀ w', (observationMass I (step σ i (phiK I σ i)) w' i
      (observe I i (embed i s b))).toReal =
      ∑ z ∈ theta I, (Am I σ i w' (observe I i s) z).toReal *
        Kr (splitK (theta I) (mz I σ i (observe I i s)) (qo I σ i (observe I i s))) b z := by
    intro w'
    rw [masses_i I σ i hY w' s b, ENNReal.toReal_sum (fun z _ =>
      ENNReal.mul_ne_top (Am_ne_top I σ i w' _ z) (PMF.apply_ne_top _ _))]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    rw [ENNReal.toReal_mul, coin_toReal _ (hΦ z hz).1 (hΦ z hz).2]
    rfl
  have hnum : I.prior * (observationMass I (step σ i (phiK I σ i)) true i
      (observe I i (embed i s b))).toReal =
      ∑ z ∈ theta I, Kr (splitK (theta I) (mz I σ i (observe I i s)) (qo I σ i (observe I i s))) b z *
        mz I σ i (observe I i s) z * z := by
    rw [hreal, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z hz => ?_)
    obtain ⟨h0, h1⟩ := theta_bounds I hI z hz
    have := tower' I σ i hI (observe I i s) z h0 h1
    calc I.prior * ((Am I σ i true (observe I i s) z).toReal *
          Kr (splitK (theta I) (mz I σ i (observe I i s)) (qo I σ i (observe I i s))) b z)
        = Kr (splitK (theta I) (mz I σ i (observe I i s)) (qo I σ i (observe I i s))) b z *
          (I.prior * (Am I σ i true (observe I i s) z).toReal) := by ring
      _ = _ := by rw [this]; ring
  have hden : I.prior * (observationMass I (step σ i (phiK I σ i)) true i
      (observe I i (embed i s b))).toReal + (1 - I.prior) *
      (observationMass I (step σ i (phiK I σ i)) false i (observe I i (embed i s b))).toReal =
      ∑ z ∈ theta I, Kr (splitK (theta I) (mz I σ i (observe I i s)) (qo I σ i (observe I i s))) b z *
        mz I σ i (observe I i s) z := by
    rw [hreal, hreal, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    unfold mz; ring
  have hpos := denom_pos I (step σ i (phiK I σ i)) hμ0 hμ1 w i (embed i s b)
    (step_ne_zero σ i _ w s b hs hb)
  rw [hden] at hpos
  rw [posterior_eq_post]
  unfold post
  rw [hden, hnum, hceq, mul_div_assoc, div_self hpos.ne', mul_one]

theorem phiK_const {c : Fin n} (hpar : I.hierarchy.parent i = some c) {j : Fin n}
    (hcj : I.hierarchy.descendants c ⊆ I.hierarchy.descendants j) {s t : Fin n → M}
    (hobs : observe I j t = observe I j s) (w w' : Bool) : phiK I σ i w' t = phiK I σ i w s := by
  have hic : I.hierarchy.descendants i ⊆ I.hierarchy.descendants c :=
    desc_sub I (Relation.ReflTransGen.single hpar)
  unfold phiK
  rw [Yf_some I σ i hpar, Yf_some I σ i hpar, obs_restrict I (hic.trans hcj) hobs,
    posterior_congr I σ c t s (obs_restrict I hcj hobs)]

theorem post_j (w : Bool) (s : Fin n → M) (b : Bool) (hb : coin (phiK I σ i w s) b ≠ 0)
    (j : Fin n) (hj : j ≠ i) :
    posterior I (step σ i (phiK I σ i)) j (embed i s b) = posterior I σ j s := by
  rw [posterior_eq_post, posterior_eq_post]
  by_cases hmem : i ∈ I.hierarchy.descendants j
  · have hrt : Relation.ReflTransGen I.hierarchy.Edge j i := (Finset.mem_filter.mp hmem).2
    rcases hrt.cases_tail with h | ⟨c, hjc, hci⟩
    · exact absurd h.symm hj
    · have hpar : I.hierarchy.parent i = some c := hci
      have hcj := desc_sub I hjc
      have hm : ∀ w', observationMass I (step σ i (phiK I σ i)) w' j (observe I j (embed i s b)) =
          coin (phiK I σ i w s) b * observationMass I σ w' j (observe I j s) := by
        intro w'
        rw [massStep_mem I σ i j _ w' s b hmem, observationMass, ← ENNReal.tsum_mul_left]
        refine tsum_congr (fun t => ?_)
        by_cases ht : observe I j t = observe I j s
        · rw [if_pos ht, phiK_const I σ i hpar hcj ht w w', mul_comm]
        · rw [if_neg ht]; simp
      rw [hm, hm, post_smul _ _ _ _ hb (PMF.apply_ne_top _ _)]
  · rw [massStep_nmem I σ i j _ true s b hmem, massStep_nmem I σ i j _ false s b hmem]

end Refine

/-! ## Value monotonicity -/

theorem value_le (hI : I.Valid) (u : SenderUtility n) {M : Type} (σ : Scheme n M) (i : Fin n)
    (φ : Bool → (Fin n → M) → ℝ≥0)
    (hle : ∀ w s b, σ w s ≠ 0 → coin (φ w s) b ≠ 0 →
      u (adopters I σ s) ≤ u (adopters I (step σ i φ) (embed i s b))) :
    value I u σ ≤ value I u (step σ i φ) := by
  have hsv : ∀ w, stateValue I u σ w ≤ stateValue I u (step σ i φ) w := by
    intro w
    unfold stateValue
    have huC : ∀ S, (u S : ℝ≥0∞) ≤ ((∑ S : Finset (Fin n), u S : ℝ≥0) : ℝ≥0∞) := fun S =>
      ENNReal.coe_le_coe.mpr (Finset.single_le_sum (fun _ _ => zero_le) (Finset.mem_univ S))
    apply ENNReal.toReal_mono
    · refine ne_top_of_le_ne_top (ENNReal.coe_ne_top (r := ∑ S, u S)) ?_
      calc ∑' s', step σ i φ w s' * (u (adopters I (step σ i φ) s') : ℝ≥0∞)
          ≤ ∑' s', step σ i φ w s' * ((∑ S : Finset (Fin n), u S : ℝ≥0) : ℝ≥0∞) :=
            ENNReal.tsum_le_tsum (fun s' => mul_le_mul_right (huC _) _)
        _ = _ := by rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
    · rw [tsum_step σ i φ w (fun s' => (u (adopters I (step σ i φ) s') : ℝ≥0∞))]
      refine ENNReal.tsum_le_tsum (fun s => ?_)
      by_cases hs : σ w s = 0
      · simp [hs]
      · refine mul_le_mul_right ?_ _
        calc (u (adopters I σ s) : ℝ≥0∞) = ∑' b, coin (φ w s) b * (u (adopters I σ s) : ℝ≥0∞) := by
              rw [ENNReal.tsum_mul_right, PMF.tsum_coe, one_mul]
          _ ≤ _ := ENNReal.tsum_le_tsum (fun b => by
              by_cases hb : coin (φ w s) b = 0
              · simp [hb]
              · exact mul_le_mul_right (ENNReal.coe_le_coe.mpr (hle w s b hs hb)) _)
  unfold value
  have := hI.2.1
  have := hI.2.2.1
  have h1 := hsv true
  have h0 := hsv false
  nlinarith

/-! ## One refinement step -/

theorem step_main {M : Type} (σ : Scheme n M) (i : Fin n) (hI : I.Valid) (u : SenderUtility n)
    (hu : MonotoneUtility u) (hY : ∀ w t, σ w t ≠ 0 → Yf I σ i w t ∈ theta I) :
    (∀ w s', step σ i (phiK I σ i) w s' ≠ 0 →
      posterior I (step σ i (phiK I σ i)) i s' ∈ theta I) ∧
    (∀ w s b, coin (phiK I σ i w s) b ≠ 0 → ∀ j, j ≠ i →
      posterior I (step σ i (phiK I σ i)) j (embed i s b) = posterior I σ j s) ∧
    value I u σ ≤ value I u (step σ i (phiK I σ i)) := by
  refine ⟨?_, fun w s b hb j hj => post_j I σ i w s b hb j hj, ?_⟩
  · intro w s' hs'
    obtain ⟨s, b, rfl, hs, hb⟩ := step_support σ i _ w s' hs'
    obtain ⟨c, hcT, -, hc⟩ := post_i I σ i hI hY w s b hs hb
    rw [hc]; exact hcT
  · apply value_le I hI u σ i
    intro w s b hs hb
    apply hu
    intro j hj
    unfold adopters at hj ⊢
    rw [Finset.mem_filter] at hj ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [adopts_iff I hI] at hj ⊢
    by_cases hji : j = i
    · rw [hji] at hj ⊢
      obtain ⟨c, -, hcle, hc⟩ := post_i I σ i hI hY w s b hs hb
      rw [hc]
      exact hcle _ (threshold_mem_theta I i) hj.2
    · rw [post_j I σ i w s b hb j hji]
      exact hj.2

/-! ## Induction over ancestor-closed sets -/

def GS {M : Type} (σ : Scheme n M) (A : Finset (Fin n)) : Prop :=
  ∀ w s, σ w s ≠ 0 → ∀ j ∈ A, posterior I σ j s ∈ theta I

def Closed (A : Finset (Fin n)) : Prop :=
  ∀ j ∈ A, ∀ p, I.hierarchy.parent j = some p → p ∈ A

noncomputable def depth (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun k => Relation.TransGen I.hierarchy.Edge k j)).card

theorem depth_lt (hI : I.Valid) {i j : Fin n} (h : I.hierarchy.parent j = some i) :
    depth I i < depth I j := by
  have hE : I.hierarchy.Edge i j := h
  have hsub : Finset.univ.filter (fun k => Relation.TransGen I.hierarchy.Edge k i) ⊆
      Finset.univ.filter (fun k => Relation.TransGen I.hierarchy.Edge k j) := by
    intro k hk
    rw [Finset.mem_filter] at hk ⊢
    exact ⟨hk.1, hk.2.tail hE⟩
  have hin : i ∈ Finset.univ.filter (fun k => Relation.TransGen I.hierarchy.Edge k j) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Relation.TransGen.single hE⟩
  have hout : i ∉ Finset.univ.filter (fun k => Relation.TransGen I.hierarchy.Edge k i) := by
    rw [Finset.mem_filter]
    rintro ⟨-, hii⟩
    exact (WellFounded.transGen hI.1).irrefl.irrefl i hii
  exact Finset.card_lt_card ((Finset.ssubset_iff_of_subset hsub).mpr ⟨i, hin, hout⟩)

theorem parent_ne_self (hI : I.Valid) {i : Fin n} : I.hierarchy.parent i ≠ some i := by
  intro h
  have hE : I.hierarchy.Edge i i := h
  exact hI.1.irrefl.irrefl i hE

theorem exists_leaf (hI : I.Valid) (A : Finset (Fin n)) (hA : A.Nonempty) :
    ∃ i ∈ A, ∀ j ∈ A, I.hierarchy.parent j ≠ some i := by
  obtain ⟨i, hiA, hmax⟩ := Finset.exists_max_image A (depth I) hA
  refine ⟨i, hiA, fun j hj hji => ?_⟩
  have := depth_lt I hI hji
  have := hmax j hj
  omega

theorem grid_on (hI : I.Valid) (u : SenderUtility n) (hu : MonotoneUtility u) {M : Type}
    (σ : Scheme n M) : ∀ (k : ℕ) (A : Finset (Fin n)), A.card = k → Closed I A →
      ∃ (M' : Type) (σ' : Scheme n M'), GS I σ' A ∧ value I u σ ≤ value I u σ' := by
  intro k
  induction k with
  | zero =>
    intro A hA _
    refine ⟨M, σ, ?_, le_rfl⟩
    rw [Finset.card_eq_zero] at hA
    subst hA
    intro w s _ j hj
    simp at hj
  | succ k ih =>
    intro A hA hcl
    have hne : A.Nonempty := by rw [← Finset.card_pos, hA]; omega
    obtain ⟨i, hiA, hleaf⟩ := exists_leaf I hI A hne
    have hcl' : Closed I (A.erase i) := by
      intro j hj p hp
      rw [Finset.mem_erase] at hj ⊢
      refine ⟨?_, hcl j hj.2 p hp⟩
      rintro rfl
      exact hleaf j hj.2 hp
    obtain ⟨M1, σ1, hgs, hv⟩ := ih (A.erase i) (by rw [Finset.card_erase_of_mem hiA, hA]; rfl) hcl'
    have hY : ∀ w t, σ1 w t ≠ 0 → Yf I σ1 i w t ∈ theta I := by
      intro w t ht
      cases hpar : I.hierarchy.parent i with
      | none =>
        rw [Yf_none I σ1 i hpar]
        cases w
        · simp only [Bool.false_eq_true, if_false]; exact zero_mem_theta I
        · simp only [if_true]; exact one_mem_theta I
      | some p =>
        rw [Yf_some I σ1 i hpar]
        apply hgs w t ht p
        rw [Finset.mem_erase]
        refine ⟨?_, hcl i hiA p hpar⟩
        rintro rfl
        exact parent_ne_self I hI hpar
    obtain ⟨hgi, hgj, hval⟩ := step_main I σ1 i hI u hu hY
    refine ⟨M1 × Bool, step σ1 i (phiK I σ1 i), ?_, hv.trans hval⟩
    intro w s' hs' j hj
    by_cases hji : j = i
    · rw [hji]; exact hgi w s' hs'
    · obtain ⟨s, b, rfl, hs, hb⟩ := step_support σ1 i _ w s' hs'
      rw [hgj w s b hb j hji]
      exact hgs w s hs j (Finset.mem_erase.mpr ⟨hji, hj⟩)

end ForestPersuasion.L2Aux

open ForestPersuasion.Symmetric ForestPersuasion.L2Aux in
theorem solution {n : ℕ} (I : Model n) (hI : I.Valid) (u : SenderUtility n)
    (hu : MonotoneUtility u) {M : Type} (σ : Scheme n M) :
    ∃ (M' : Type) (σ' : Scheme n M'), GridSupported I σ' ∧ value I u σ ≤ value I u σ' := by
  obtain ⟨M', σ', hgs, hv⟩ :=
    grid_on I hI u hu σ _ Finset.univ rfl (fun _ _ _ _ => Finset.mem_univ _)
  exact ⟨M', σ', fun w s hs j => hgs w s hs j (Finset.mem_univ j), hv⟩
