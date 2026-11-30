-- Prove2me | solution 1 for LowRandomnessDP.KNorm.lemma_2_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T05:57:42.403053+00:00
-- url     : https://prove2.me/submissions/f812b526-bac0-4318-9190-cd47da862ac9

import Definitions.hex_d6.hex_84.Def_LowRandomnessDP_KNorm_Sampling

open MeasureTheory
open scoped ENNReal Pointwise

set_option autoImplicit false

open LowRandomnessDP.KNorm

namespace LRDP_NET

theorem upper {d : ℕ} (n : Seminorm ℝ (Vec d)) : ∃ C : ℝ, 0 < C ∧ ∀ x, n x ≤ C * ‖x‖ := by
  refine ⟨1 + ∑ i, n (Pi.single i 1), by
    have : 0 ≤ ∑ i, n (Pi.single i (1 : ℝ) : Vec d) := Finset.sum_nonneg (fun i _ => apply_nonneg n _)
    linarith, ?_⟩
  intro x
  have hx : x = ∑ i, x i • (Pi.single i (1 : ℝ) : Vec d) := by
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  have h1 : n x ≤ ∑ i, n (x i • (Pi.single i (1 : ℝ) : Vec d)) := by
    conv_lhs => rw [hx]
    exact Finset.le_sum_of_subadditive n (map_zero n).le (map_add_le_add n) _ _
  have h2 : ∀ i, n (x i • (Pi.single i (1 : ℝ) : Vec d)) ≤ ‖x‖ * n (Pi.single i 1) := by
    intro i
    rw [map_smul_eq_mul]
    exact mul_le_mul_of_nonneg_right (norm_le_pi_norm x i) (apply_nonneg n _)
  have h3 := le_trans h1 (Finset.sum_le_sum (fun i _ => h2 i))
  rw [← Finset.mul_sum] at h3
  have : 0 ≤ ‖x‖ := norm_nonneg _
  nlinarith

theorem cont {d : ℕ} (n : Seminorm ℝ (Vec d)) : Continuous n := by
  obtain ⟨C, hC, h⟩ := upper n
  have : LipschitzWith (Real.toNNReal C) n := by
    refine LipschitzWith.of_dist_le_mul (fun x y => ?_)
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal _ hC.le]
    exact le_trans (abs_sub_map_le_sub n x y) (h _)
  exact this.continuous

theorem lower {d : ℕ} (n : Seminorm ℝ (Vec d)) (h0 : ∀ x, n x = 0 → x = 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ x, c * ‖x‖ ≤ n x := by
  by_cases hS : (Metric.sphere (0 : Vec d) 1).Nonempty
  · obtain ⟨x0, hx0, hmin⟩ := (isCompact_sphere (0 : Vec d) 1).exists_isMinOn hS
      (cont n).continuousOn
    have hx0n : ‖x0‖ = 1 := by simpa using hx0
    have hpos : 0 < n x0 := by
      rcases (apply_nonneg n x0).lt_or_eq with h | h
      · exact h
      · have := h0 x0 h.symm
        rw [this, norm_zero] at hx0n
        norm_num at hx0n
    refine ⟨n x0, hpos, fun x => ?_⟩
    by_cases hx : x = 0
    · subst hx; simp
    · have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      have hy : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Vec d) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
      have := hmin hy
      simp only [Set.mem_ofPred_eq] at this
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_norm] at this
      have h2 := mul_le_mul_of_nonneg_left this hnx.le
      rw [← mul_assoc, mul_inv_cancel₀ hnx.ne', one_mul] at h2
      linarith
  · refine ⟨1, one_pos, fun x => ?_⟩
    have : x = 0 := by
      by_contra hx
      apply hS
      refine ⟨‖x‖⁻¹ • x, ?_⟩
      have hnx : 0 < ‖x‖ := norm_pos_iff.2 hx
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnx.ne']
    subst this; simp

theorem ball_eq {d : ℕ} (n : Seminorm ℝ (Vec d)) (r : ℝ) (hr : 0 < r) :
    {x | n x ≤ r} = r • {x | n x ≤ 1} := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  simp only [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hr]
  rw [inv_mul_le_iff₀ hr, mul_one]

theorem vol_ball {d : ℕ} (n : Seminorm ℝ (Vec d)) (a : Vec d) (r : ℝ) (hr : 0 < r) :
    volume {z | n (z - a) ≤ r} = ENNReal.ofReal (r ^ d) * volume {x | n x ≤ 1} := by
  have : {z | n (z - a) ≤ r} = (fun z => z + (-a)) ⁻¹' {x | n x ≤ r} := by
    ext z; simp [sub_eq_add_neg]
  rw [this, measure_preimage_add_right, ball_eq n r hr, Measure.addHaar_smul,
    Module.finrank_fin_fun, abs_of_nonneg (pow_nonneg hr.le _)]

theorem vol_pos_fin {d : ℕ} (n : Seminorm ℝ (Vec d)) (h0 : ∀ x, n x = 0 → x = 0) :
    0 < volume {x | n x ≤ 1} ∧ volume {x | n x ≤ 1} < ⊤ := by
  obtain ⟨C, hC, hup⟩ := upper n
  obtain ⟨c, hc, hlo⟩ := lower n h0
  constructor
  · have hsub : Metric.closedBall (0 : Vec d) (1 / C) ⊆ {x | n x ≤ 1} := by
      intro x hx
      rw [mem_closedBall_zero_iff] at hx
      simp only [Set.mem_ofPred_eq]
      have := hup x
      have : C * ‖x‖ ≤ C * (1 / C) := mul_le_mul_of_nonneg_left hx hC.le
      rw [mul_one_div_cancel hC.ne'] at this
      linarith
    exact lt_of_lt_of_le (Metric.measure_closedBall_pos volume _ (by positivity))
      (measure_mono hsub)
  · have hb : Bornology.IsBounded {x : Vec d | n x ≤ 1} := by
      rw [Metric.isBounded_iff_subset_closedBall 0]
      refine ⟨1 / c, fun x hx => ?_⟩
      rw [mem_closedBall_zero_iff, le_div_iff₀ hc]
      have := hlo x
      simp only [Set.mem_ofPred_eq] at hx
      linarith
    have hcl : IsClosed {x : Vec d | n x ≤ 1} := isClosed_le (cont n) continuous_const
    exact (Metric.isCompact_of_isClosed_isBounded hcl hb).measure_lt_top

theorem le_of_incl {d : ℕ} (n₁ n₂ : Seminorm ℝ (Vec d)) (h₂ : ∀ x, n₂ x = 0 → x = 0)
    (hincl : {x | n₂ x ≤ 1} ⊆ {x | n₁ x ≤ 1}) (x : Vec d) : n₁ x ≤ n₂ x := by
  rcases (apply_nonneg n₂ x).lt_or_eq with h | h
  · have hy : n₂ ((n₂ x)⁻¹ • x) ≤ 1 := by
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos h, inv_mul_cancel₀ h.ne']
    have := hincl hy
    simp only [Set.mem_ofPred_eq, map_smul_eq_mul, Real.norm_eq_abs, abs_inv, abs_of_pos h] at this
    rwa [inv_mul_le_iff₀ h, mul_one] at this
  · rw [h₂ x h.symm]; simp

def Sep {d : ℕ} (n₁ n₂ : Seminorm ℝ (Vec d)) (δ : ℝ) (A : Finset (Vec d)) : Prop :=
  (∀ a ∈ A, n₁ a ≤ 1) ∧ ∀ a ∈ A, ∀ b ∈ A, a ≠ b → δ < n₂ (a - b)

theorem card_bound {d : ℕ} (n₁ n₂ : Seminorm ℝ (Vec d)) (h₂ : ∀ x, n₂ x = 0 → x = 0)
    (hincl : {x | n₂ x ≤ 1} ⊆ {x | n₁ x ≤ 1}) (δ : ℝ) (hδ : 0 < δ) (A : Finset (Vec d))
    (hA : Sep n₁ n₂ δ A) :
    (A.card : ℝ≥0∞) * (ENNReal.ofReal ((δ / 2) ^ d) * volume {x | n₂ x ≤ 1}) ≤
      ENNReal.ofReal ((1 + δ / 2) ^ d) * volume {x | n₁ x ≤ 1} := by
  have hmeas : ∀ a : Vec d, MeasurableSet {z | n₂ (z - a) ≤ δ / 2} := fun a =>
    (isClosed_le ((cont n₂).comp (continuous_id.sub continuous_const)) continuous_const).measurableSet
  have hdisj : Set.PairwiseDisjoint (↑A : Set (Vec d)) (fun a => {z | n₂ (z - a) ≤ δ / 2}) := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_left]
    intro z hza hzb
    simp only [Set.mem_ofPred_eq] at hza hzb
    have h1 := hA.2 a ha b hb hab
    have h2 : n₂ (a - b) ≤ n₂ (z - a) + n₂ (z - b) := by
      have : a - b = -(z - a) + (z - b) := by abel
      rw [this]
      exact le_trans (map_add_le_add n₂ _ _) (by rw [map_neg_eq_map])
    linarith
  have hU : volume (⋃ a ∈ A, {z | n₂ (z - a) ≤ δ / 2}) =
      ∑ a ∈ A, volume {z | n₂ (z - a) ≤ δ / 2} :=
    measure_biUnion_finset hdisj (fun a _ => hmeas a)
  have hsub : (⋃ a ∈ A, {z | n₂ (z - a) ≤ δ / 2}) ⊆ {x | n₁ x ≤ 1 + δ / 2} := by
    intro z hz
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hz ⊢
    obtain ⟨a, ha, hz⟩ := hz
    have h1 := hA.1 a ha
    have h2 := le_of_incl n₁ n₂ h₂ hincl (z - a)
    have : z = a + (z - a) := by abel
    rw [this]
    exact le_trans (map_add_le_add n₁ _ _) (by linarith)
  have := measure_mono (μ := volume) hsub
  have hb1 : volume {x | n₁ x ≤ 1 + δ / 2} =
      ENNReal.ofReal ((1 + δ / 2) ^ d) * volume {x | n₁ x ≤ 1} := by
    simpa using vol_ball n₁ 0 (1 + δ / 2) (by positivity)
  rw [hU, hb1] at this
  simp only [vol_ball n₂ _ (δ / 2) (by positivity), Finset.sum_const, nsmul_eq_mul] at this
  exact this

end LRDP_NET

open LRDP_NET in
theorem solution (d : ℕ) (n₁ n₂ : Seminorm ℝ (Vec d))
    (h₁ : ∀ x, n₁ x = 0 → x = 0) (h₂ : ∀ x, n₂ x = 0 → x = 0)
    (hincl : {x | n₂ x ≤ 1} ⊆ {x | n₁ x ≤ 1})
    (δ : ℝ) (hδ : 0 < δ) :
    0 < volume {x | n₁ x ≤ 1} ∧ volume {x | n₁ x ≤ 1} < ⊤ ∧
    0 < volume {x | n₂ x ≤ 1} ∧ volume {x | n₂ x ≤ 1} < ⊤ ∧
    ∃ A : Finset (Vec d),
      (∀ y ∈ A, n₁ y ≤ 1) ∧
      (∀ x, n₁ x ≤ 1 → ∃ y ∈ A, n₂ (x - y) ≤ δ) ∧
      (A.card : ℝ≥0∞) ≤ ENNReal.ofReal ((1 + 2 / δ) ^ d) *
        volume {x | n₁ x ≤ 1} / volume {x | n₂ x ≤ 1} := by
  classical
  obtain ⟨hv1p, hv1t⟩ := vol_pos_fin n₁ h₁
  obtain ⟨hv2p, hv2t⟩ := vol_pos_fin n₂ h₂
  refine ⟨hv1p, hv1t, hv2p, hv2t, ?_⟩
  set v1 := volume {x | n₁ x ≤ 1}
  set v2 := volume {x | n₂ x ≤ 1}
  set q := ENNReal.ofReal ((δ / 2) ^ d)
  set R := ENNReal.ofReal ((1 + 2 / δ) ^ d)
  have hq0 : q ≠ 0 := by
    simp only [q, ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
  have hQ : ENNReal.ofReal ((1 + δ / 2) ^ d) = q * R := by
    simp only [q, R]
    rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow]
    congr 2
    field_simp
    ring
  -- every separated set satisfies card * v2 ≤ R * v1
  have hcard : ∀ A, Sep n₁ n₂ δ A → (A.card : ℝ≥0∞) * v2 ≤ R * v1 := by
    intro A hA
    have h := card_bound n₁ n₂ h₂ hincl δ hδ A hA
    rw [hQ] at h
    have h' : q * ((A.card : ℝ≥0∞) * v2) ≤ q * (R * v1) := by
      calc q * ((A.card : ℝ≥0∞) * v2) = (A.card : ℝ≥0∞) * (q * v2) := by ring
        _ ≤ q * R * v1 := h
        _ = q * (R * v1) := by ring
    exact (ENNReal.mul_le_mul_iff_right hq0 hqt).1 h'
  have hRv1 : R * v1 ≠ ⊤ := ENNReal.mul_ne_top ENNReal.ofReal_ne_top hv1t.ne
  set N : ℕ := ⌈(R * v1 / v2).toReal⌉₊
  have hcardN : ∀ A, Sep n₁ n₂ δ A → A.card ≤ N := by
    intro A hA
    have h1 : (A.card : ℝ≥0∞) ≤ R * v1 / v2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hv2p.ne') (Or.inl hv2t.ne)]
      exact hcard A hA
    have hfin : R * v1 / v2 ≠ ⊤ := ENNReal.div_ne_top hRv1 hv2p.ne'
    have h2 : (A.card : ℝ) ≤ (R * v1 / v2).toReal := by
      have := ENNReal.toReal_mono hfin h1
      simpa using this
    exact_mod_cast le_trans h2 (Nat.le_ceil _)
  let Pr : ℕ → Prop := fun m => ∃ A, Sep n₁ n₂ δ A ∧ A.card = m
  have hP0 : Pr 0 := ⟨∅, ⟨by simp, by simp⟩, rfl⟩
  obtain ⟨A, hA, hAc⟩ := Nat.findGreatest_spec (P := Pr) (Nat.zero_le N) hP0
  have hmax : ∀ B, Sep n₁ n₂ δ B → B.card ≤ A.card := by
    intro B hB
    rw [hAc]
    exact Nat.le_findGreatest (hcardN B hB) ⟨B, hB, rfl⟩
  refine ⟨A, hA.1, ?_, ?_⟩
  · intro x hx
    by_contra hne
    push Not at hne
    have hxA : x ∉ A := by
      intro hxA
      have := hne x hxA
      rw [sub_self, map_zero] at this
      linarith
    have hsep : Sep n₁ n₂ δ (insert x A) := by
      refine ⟨?_, ?_⟩
      · intro a ha
        rcases Finset.mem_insert.1 ha with rfl | ha
        · exact hx
        · exact hA.1 a ha
      · intro a ha b hb hab
        rcases Finset.mem_insert.1 ha with hax | ha' <;>
          rcases Finset.mem_insert.1 hb with hbx | hb'
        · exact absurd (hax.trans hbx.symm) hab
        · rw [hax]; exact hne b hb'
        · rw [hbx, map_sub_rev]; exact hne a ha'
        · exact hA.2 a ha' b hb' hab
    have := hmax _ hsep
    rw [Finset.card_insert_of_notMem hxA] at this
    omega
  · rw [ENNReal.le_div_iff_mul_le (Or.inl hv2p.ne') (Or.inl hv2t.ne)]
    exact hcard A hA
