-- Prove2me | solution 1 for ScalableMARL.lemma_18_shifted_azuma
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T05:43:32.21887+00:00
-- url     : https://prove2.me/submissions/d2d4e04c-02e8-424a-b90f-56cbc31686aa

import Mathlib

open MeasureTheory

private lemma azuma_hoeffding_step (c lam z : ℝ) (hc : 0 ≤ c) (hz : |z| ≤ c) :
    Real.exp (lam * z) ≤
      Real.cosh (lam * c) + z * ((Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)) := by
  rcases eq_or_lt_of_le hc with rfl | hcpos
  · have hz0 : z = 0 := abs_eq_zero.mp (le_antisymm hz (abs_nonneg _))
    subst hz0
    simp
  · have hz_bd : -c ≤ z ∧ z ≤ c := abs_le.mp hz
    let t : ℝ := (z + c) / (2 * c)
    have ht0 : 0 ≤ t := div_nonneg (by linarith [hz_bd.1]) (by positivity)
    have ht1 : 0 ≤ 1 - t := by
      have ht_le1 : t ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hz_bd.2])
      linarith
    have hsum : (1 - t) + t = 1 := by ring
    have hcvx := convexOn_exp.2 (Set.mem_univ (-lam * c)) (Set.mem_univ (lam * c)) ht1 ht0 hsum
    have harg : (1 - t) • (-lam * c) + t • (lam * c) = lam * z := by
      simp only [smul_eq_mul, t]
      field_simp [hcpos.ne']
      ring
    rw [harg] at hcvx
    calc Real.exp (lam * z)
        ≤ (1 - t) * Real.exp (-lam * c) + t * Real.exp (lam * c) := by simpa [smul_eq_mul] using hcvx
      _ = (Real.exp (lam * c) + Real.exp (-lam * c)) / 2 +
            z * ((Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)) := by
          dsimp [t]
          field_simp [hcpos.ne']
          ring
      _ = Real.cosh (lam * c) + z * ((Real.exp (lam * c) - Real.exp (-lam * c)) / (2 * c)) := by
          rw [Real.cosh_eq, neg_mul, add_comm]

private lemma azuma_class_mgf {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (Xbar : ℕ → ℝ) (τ r : ℕ)
    (hr : r < τ)
    (hmd : ∀ t, τ ≤ t → μ[X t | ℱ (t - τ)] =ᵐ[μ] 0)
    (hmd0 : ∀ t, t < τ → ∫ ω, X t ω ∂μ = 0)
    (hXbar_nn : ∀ k, 0 ≤ Xbar k)
    (X' : ℕ → Ω → ℝ)
    (hX'_smeas : ∀ k, StronglyMeasurable[ℱ k] (X' k))
    (hX'_bd : ∀ k ω, |X' k ω| ≤ Xbar k)
    (hX'_ae : ∀ k, X' k =ᵐ[μ] X k)
    (lam : ℝ) (n : ℕ) :
    ∫ ω, Real.exp (lam * ∑ j ∈ Finset.range n, X' (r + j * τ) ω) ∂μ ≤
      Real.exp (lam ^ 2 / 2 * ∑ j ∈ Finset.range n, Xbar (r + j * τ) ^ 2) := by
  have hX'_int : ∀ k, Integrable (X' k) μ := fun k =>
    Integrable.of_bound ((hX'_smeas k).mono (ℱ.le k)).aestronglyMeasurable (Xbar k)
      (Filter.Eventually.of_forall fun ω => by rw [Real.norm_eq_abs]; exact hX'_bd k ω)
  have hX_int : ∀ k, Integrable (X k) μ := fun k =>
    (hX'_int k).congr (hX'_ae k)
  induction n with
  | zero => simp
  | succ n ih =>
    let k : ℕ := r + n * τ
    let Z : Ω → ℝ := fun ω => Real.exp (lam * ∑ j ∈ Finset.range n, X' (r + j * τ) ω)
    have hZ_bd : ∀ ω, ‖Z ω‖ ≤ Real.exp (|lam| * ∑ j ∈ Finset.range n, Xbar (r + j * τ)) := fun ω => by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc lam * ∑ j ∈ Finset.range n, X' (r + j * τ) ω
          ≤ |lam * ∑ j ∈ Finset.range n, X' (r + j * τ) ω| := le_abs_self _
        _ = |lam| * |∑ j ∈ Finset.range n, X' (r + j * τ) ω| := abs_mul _ _
        _ ≤ |lam| * ∑ j ∈ Finset.range n, |X' (r + j * τ) ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ ≤ |lam| * ∑ j ∈ Finset.range n, Xbar (r + j * τ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hX'_bd _ ω) (abs_nonneg _)
    have hZ_meas0 : Measurable Z := by
      refine Real.continuous_exp.measurable.comp ((Finset.measurable_sum _ fun j _ =>
        ((hX'_smeas (r + j * τ)).mono (ℱ.le _)).measurable).const_mul lam)
    have hZ_int : Integrable Z μ :=
      Integrable.of_bound hZ_meas0.aestronglyMeasurable _ (Filter.Eventually.of_forall hZ_bd)
    have hZX'_int : Integrable (fun ω => Z ω * X' k ω) μ :=
      (hX'_int k).bdd_mul hZ_meas0.aestronglyMeasurable (Filter.Eventually.of_forall hZ_bd)
    have hZX_int : Integrable (fun ω => Z ω * X k ω) μ :=
      (hX_int k).bdd_mul hZ_meas0.aestronglyMeasurable (Filter.Eventually.of_forall hZ_bd)
    have hlhs_meas : Measurable (fun ω => Real.exp (lam * ∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω)) :=
      Real.continuous_exp.measurable.comp ((Finset.measurable_sum _ fun j _ =>
        ((hX'_smeas (r + j * τ)).mono (ℱ.le _)).measurable).const_mul lam)
    have hlhs_int : Integrable (fun ω => Real.exp (lam * ∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω)) μ := by
      refine Integrable.of_bound hlhs_meas.aestronglyMeasurable
        (Real.exp (|lam| * ∑ j ∈ Finset.range (n + 1), Xbar (r + j * τ)))
        (Filter.Eventually.of_forall fun ω => ?_)
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine Real.exp_le_exp.mpr ?_
      calc lam * ∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω
          ≤ |lam * ∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω| := le_abs_self _
        _ = |lam| * |∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω| := abs_mul _ _
        _ ≤ |lam| * ∑ j ∈ Finset.range (n + 1), |X' (r + j * τ) ω| :=
            mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (abs_nonneg _)
        _ ≤ |lam| * ∑ j ∈ Finset.range (n + 1), Xbar (r + j * τ) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hX'_bd _ ω) (abs_nonneg _)
    let d : ℝ := (Real.exp (lam * Xbar k) - Real.exp (-lam * Xbar k)) / (2 * Xbar k)
    have hpt : ∫ ω, Real.exp (lam * ∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω) ∂μ ≤
        ∫ ω, (Real.cosh (lam * Xbar k) * Z ω + d * (Z ω * X' k ω)) ∂μ := by
      refine integral_mono hlhs_int ((hZ_int.const_mul _).add (hZX'_int.const_mul d)) fun ω => ?_
      have hZnn : 0 ≤ Z ω := (Real.exp_pos _).le
      calc Real.exp (lam * ∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω)
          = Z ω * Real.exp (lam * X' k ω) := by
            rw [Finset.sum_range_succ, mul_add, Real.exp_add]
        _ ≤ Z ω * (Real.cosh (lam * Xbar k) + X' k ω * d) :=
            mul_le_mul_of_nonneg_left (azuma_hoeffding_step (Xbar k) lam (X' k ω) (hXbar_nn k) (hX'_bd k ω)) hZnn
        _ = Real.cosh (lam * Xbar k) * Z ω + d * (Z ω * X' k ω) := by ring
    have hZX'_zero : ∫ ω, Z ω * X' k ω ∂μ = 0 := by
      cases n with
      | zero =>
        have hZ1 : ∀ ω, Z ω = 1 := fun ω => by simp [Z]
        simp_rw [hZ1, one_mul]
        calc ∫ ω, X' (r + 0 * τ) ω ∂μ = ∫ ω, X (r + 0 * τ) ω ∂μ := integral_congr_ae (hX'_ae _)
          _ = 0 := hmd0 (r + 0 * τ) (by simpa using hr)
      | succ m =>
        have hk_ge : τ ≤ k := by dsimp [k]; nlinarith [Nat.zero_le m]
        have hk_sub : k - τ = r + m * τ := by
          dsimp [k]
          rw [Nat.succ_mul, ← Nat.add_assoc, Nat.add_sub_cancel]
        have hZ_smeas : StronglyMeasurable[ℱ (k - τ)] Z := by
          have hsum : Measurable[ℱ (k - τ)] (fun ω => ∑ j ∈ Finset.range (m + 1), X' (r + j * τ) ω) := by
            refine Finset.measurable_sum _ fun j hj => ?_
            have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            have hle : r + j * τ ≤ k - τ := by
              rw [hk_sub]
              exact Nat.add_le_add_left (Nat.mul_le_mul_right τ hjm) r
            exact ((hX'_smeas _).mono (ℱ.mono hle)).measurable
          exact (Real.continuous_exp.measurable.comp (hsum.const_mul lam)).stronglyMeasurable
        have hcongr : ∫ ω, Z ω * X' k ω ∂μ = ∫ ω, Z ω * X k ω ∂μ := by
          refine integral_congr_ae ?_
          filter_upwards [hX'_ae k] with ω hω
          rw [hω]
        have hpull := condExp_mul_of_stronglyMeasurable_left (m := ℱ (k - τ)) hZ_smeas hZX_int (hX_int k)
        calc ∫ ω, Z ω * X' k ω ∂μ = ∫ ω, (Z * X k) ω ∂μ := hcongr
          _ = ∫ ω, μ[Z * X k | ℱ (k - τ)] ω ∂μ := (integral_condExp (ℱ.le _)).symm
          _ = ∫ ω, (Z * μ[X k | ℱ (k - τ)]) ω ∂μ := integral_congr_ae hpull
          _ = ∫ ω, (0 : ℝ) ∂μ := by
              refine integral_congr_ae ?_
              filter_upwards [hmd k hk_ge] with ω hω
              simp [Pi.mul_apply, hω]
          _ = 0 := integral_zero _ _
    have hcosh : Real.cosh (lam * Xbar k) ≤ Real.exp (lam ^ 2 / 2 * Xbar k ^ 2) := by
      have h := Real.cosh_le_exp_half_sq (lam * Xbar k)
      have heq : (lam * Xbar k) ^ 2 / 2 = lam ^ 2 / 2 * Xbar k ^ 2 := by ring
      rwa [heq] at h
    calc ∫ ω, Real.exp (lam * ∑ j ∈ Finset.range (n + 1), X' (r + j * τ) ω) ∂μ
        ≤ ∫ ω, (Real.cosh (lam * Xbar k) * Z ω + d * (Z ω * X' k ω)) ∂μ := hpt
      _ = Real.cosh (lam * Xbar k) * ∫ ω, Z ω ∂μ + d * ∫ ω, Z ω * X' k ω ∂μ := by
          rw [integral_add (hZ_int.const_mul _) (hZX'_int.const_mul _),
            integral_const_mul, integral_const_mul]
      _ = Real.cosh (lam * Xbar k) * ∫ ω, Z ω ∂μ := by rw [hZX'_zero, mul_zero, add_zero]
      _ ≤ Real.exp (lam ^ 2 / 2 * Xbar k ^ 2) *
            Real.exp (lam ^ 2 / 2 * ∑ j ∈ Finset.range n, Xbar (r + j * τ) ^ 2) :=
          mul_le_mul hcosh ih (integral_nonneg fun ω => (Real.exp_pos _).le) (Real.exp_pos _).le
      _ = Real.exp (lam ^ 2 / 2 * ∑ j ∈ Finset.range (n + 1), Xbar (r + j * τ) ^ 2) := by
          rw [← Real.exp_add, Finset.sum_range_succ, mul_add, add_comm]

theorem solution {Ω : Type*} {m0 : MeasurableSpace Ω} (μ : Measure Ω)
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ m0) (X : ℕ → Ω → ℝ) (Xbar : ℕ → ℝ) (τ : ℕ)
    (hτ : 1 ≤ τ) (hadapt : Adapted ℱ X)
    (hmd : ∀ t, τ ≤ t → μ[X t | ℱ (t - τ)] =ᵐ[μ] 0)
    (hmd0 : ∀ t, t < τ → ∫ ω, X t ω ∂μ = 0)
    (hbd : ∀ t, ∀ᵐ ω ∂μ, |X t ω| ≤ Xbar t) (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) (t : ℕ) :
    ENNReal.ofReal (1 - δ) ≤
      μ {ω | |∑ k ∈ Finset.range (t + 1), X k ω| ≤
        Real.sqrt (2 * τ * (∑ k ∈ Finset.range (t + 1), Xbar k ^ 2) * Real.log (2 * τ / δ))} := by
  have hXbar_nn : ∀ k, 0 ≤ Xbar k := fun k => by
    obtain ⟨ω, hω⟩ := (hbd k).exists
    exact (abs_nonneg (X k ω)).trans hω
  let X' : ℕ → Ω → ℝ := fun k ω => max (-Xbar k) (min (Xbar k) (X k ω))
  have hX'_smeas : ∀ k, StronglyMeasurable[ℱ k] (X' k) := fun k => by
    have hcont : Continuous (fun z : ℝ => max (-Xbar k) (min (Xbar k) z)) :=
      continuous_const.max (continuous_const.min continuous_id)
    exact (hcont.measurable.comp (hadapt k)).stronglyMeasurable
  have hX'_bd : ∀ k ω, |X' k ω| ≤ Xbar k := fun k ω => by
    dsimp [X']
    rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [hXbar_nn k]) (min_le_left _ _)⟩
  have hX'_ae : ∀ k, X' k =ᵐ[μ] X k := fun k => by
    filter_upwards [hbd k] with ω hω
    have h := abs_le.mp hω
    dsimp [X']
    rw [min_eq_right h.2, max_eq_right h.1]
  have hτ_pos : (0 : ℝ) < τ := Nat.cast_pos.mpr hτ
  have hτ_ge1 : (1 : ℝ) ≤ τ := by exact_mod_cast hτ
  let L : ℝ := Real.log (2 * τ / δ)
  have hL_pos : 0 < L := by
    refine Real.log_pos ?_
    rw [one_lt_div hδ0]
    linarith [hτ_ge1]
  let m_r : ℕ → ℕ := fun r => (t + 1 - r + τ - 1) / τ
  have h_bij : ∀ r < τ,
      (Finset.range (t + 1)).filter (fun k => k % τ = r) =
        (Finset.range (m_r r)).image (fun j => r + j * τ) := by
    intro r hr
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hk, hmod⟩
      refine ⟨k / τ, ?_, ?_⟩
      · dsimp [m_r]
        have hk_div : r + (k / τ) * τ = k := by
          have h := Nat.div_add_mod k τ
          rw [hmod, Nat.mul_comm, Nat.add_comm] at h
          exact h
        have hmul : (k / τ + 1) * τ ≤ t + 1 - r + τ - 1 := by
          rw [Nat.succ_mul]
          omega
        exact Nat.succ_le_iff.mp ((Nat.le_div_iff_mul_le hτ).mpr hmul)
      · have h := Nat.div_add_mod k τ
        rw [hmod, Nat.mul_comm, Nat.add_comm] at h
        exact h
    · rintro ⟨j, hj, rfl⟩
      have hmod : (r + j * τ) % τ = r := by
        rw [Nat.add_mul_mod_self_right]
        exact Nat.mod_eq_of_lt hr
      have hlt : r + j * τ < t + 1 := by
        dsimp [m_r] at hj
        have hmul : (j + 1) * τ ≤ m_r r * τ := Nat.mul_le_mul_right τ hj
        have hdiv : m_r r * τ ≤ t + 1 - r + τ - 1 := Nat.div_mul_le_self _ τ
        have hle := hmul.trans hdiv
        rw [Nat.succ_mul] at hle
        omega
      exact ⟨hlt, hmod⟩
  have h_inj : ∀ r, Function.Injective (fun j : ℕ => r + j * τ) := by
    intro r j₁ j₂ hj
    dsimp only at hj
    have hmul : j₁ * τ = j₂ * τ := Nat.add_left_cancel hj
    exact Nat.eq_of_mul_eq_mul_right hτ hmul
  let Y : ℕ → Ω → ℝ := fun r ω => ∑ j ∈ Finset.range (m_r r), X (r + j * τ) ω
  let Y' : ℕ → Ω → ℝ := fun r ω => ∑ j ∈ Finset.range (m_r r), X' (r + j * τ) ω
  let V : ℕ → ℝ := fun r => ∑ j ∈ Finset.range (m_r r), Xbar (r + j * τ) ^ 2
  have hY_sum : ∀ ω, ∑ k ∈ Finset.range (t + 1), X k ω = ∑ r ∈ Finset.range τ, Y r ω := by
    intro ω
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.range (t + 1))
      (t := Finset.range τ) (g := fun k => k % τ)
      (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hτ)) (fun k => X k ω)).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [h_bij r (Finset.mem_range.mp hr), Finset.sum_image (fun j₁ _ j₂ _ h => h_inj r h)]
  have hV_sum : ∑ k ∈ Finset.range (t + 1), Xbar k ^ 2 = ∑ r ∈ Finset.range τ, V r := by
    have hpart := (Finset.sum_fiberwise_of_maps_to (s := Finset.range (t + 1))
      (t := Finset.range τ) (g := fun k => k % τ)
      (fun k _ => Finset.mem_range.mpr (Nat.mod_lt k hτ)) (fun k => Xbar k ^ 2)).symm
    rw [hpart]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [h_bij r (Finset.mem_range.mp hr), Finset.sum_image (fun j₁ _ j₂ _ h => h_inj r h)]
  have h_class_tail : ∀ r ∈ Finset.range τ,
      μ {ω | Real.sqrt (2 * V r * L) < |Y r ω|} ≤ ENNReal.ofReal (δ / τ) := by
    intro r hr
    have hr_lt : r < τ := Finset.mem_range.mp hr
    have hV_nn : 0 ≤ V r := Finset.sum_nonneg fun j _ => sq_nonneg _
    have hY_ae : Y' r =ᵐ[μ] Y r := by
      have hall : ∀ᵐ ω ∂μ, ∀ j ∈ Finset.range (m_r r), X' (r + j * τ) ω = X (r + j * τ) ω :=
        (Filter.eventually_all_finset (Finset.range (m_r r))).mpr fun j _ => hX'_ae _
      filter_upwards [hall] with ω hω
      exact Finset.sum_congr rfl hω
    rcases eq_or_lt_of_le hV_nn with hV0 | hVpos
    · have hXbar0 : ∀ j ∈ Finset.range (m_r r), Xbar (r + j * τ) = 0 := by
        intro j hj
        have hsq0 : Xbar (r + j * τ) ^ 2 = 0 := by
          have h1 : 0 ≤ Xbar (r + j * τ) ^ 2 := sq_nonneg _
          have h2 : Xbar (r + j * τ) ^ 2 ≤ V r :=
            Finset.single_le_sum (f := fun j => Xbar (r + j * τ) ^ 2) (fun _ _ => sq_nonneg _) hj
          linarith
        exact sq_eq_zero_iff.mp hsq0
      have hY'_zero : ∀ ω, Y' r ω = 0 := fun ω => by
        refine Finset.sum_eq_zero fun j hj => ?_
        have hbd0 := hX'_bd (r + j * τ) ω
        rw [hXbar0 j hj] at hbd0
        exact abs_eq_zero.mp (le_antisymm hbd0 (abs_nonneg _))
      have hY0 : ∀ᵐ ω ∂μ, Y r ω = 0 := by
        filter_upwards [hY_ae] with ω hω
        rw [← hω, hY'_zero ω]
      have hnull : μ {ω | Real.sqrt (2 * V r * L) < |Y r ω|} ≤ μ (∅ : Set Ω) := by
        refine measure_mono_ae ?_
        filter_upwards [hY0] with ω hω
        intro hlt
        change Real.sqrt (2 * V r * L) < |Y r ω| at hlt
        rw [hω, abs_zero, ← hV0] at hlt
        simp at hlt
      exact (hnull.trans_eq measure_empty).trans zero_le
    · have hone_side : ∀ (s : ℝ), s = 1 ∨ s = -1 →
          μ {ω | Real.sqrt (2 * V r * L) < s * Y r ω} ≤ ENNReal.ofReal (δ / (2 * τ)) := by
        intro s hs
        have hs2 : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        let lam : ℝ := s * Real.sqrt (2 * L / V r)
        have hlam2 : lam ^ 2 * V r / 2 = L := by
          dsimp [lam]
          rw [mul_pow, hs2, one_mul, Real.sq_sqrt (by positivity)]
          field_simp [hVpos.ne']
        have hmgf : ∫ ω, Real.exp (lam * Y' r ω) ∂μ ≤ Real.exp L := by
          have h := azuma_class_mgf μ ℱ X Xbar τ r hr_lt hmd hmd0 hXbar_nn X' hX'_smeas hX'_bd hX'_ae
            lam (m_r r)
          change ∫ ω, Real.exp (lam * Y' r ω) ∂μ ≤ Real.exp (lam ^ 2 / 2 * V r) at h
          have heq : lam ^ 2 / 2 * V r = L := by linarith [hlam2]
          rwa [heq] at h
        have hY'_meas : Measurable (Y' r) :=
          Finset.measurable_sum _ fun j _ => ((hX'_smeas _).mono (ℱ.le _)).measurable
        have hY'_bd : ∀ ω, |Y' r ω| ≤ ∑ j ∈ Finset.range (m_r r), Xbar (r + j * τ) := fun ω =>
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => hX'_bd _ ω)
        have hexp_int : Integrable (fun ω => Real.exp (lam * Y' r ω)) μ := by
          refine Integrable.of_bound (Real.continuous_exp.measurable.comp (hY'_meas.const_mul lam)).aestronglyMeasurable
            (Real.exp (|lam| * ∑ j ∈ Finset.range (m_r r), Xbar (r + j * τ)))
            (Filter.Eventually.of_forall fun ω => ?_)
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          refine Real.exp_le_exp.mpr ?_
          calc lam * Y' r ω ≤ |lam * Y' r ω| := le_abs_self _
            _ = |lam| * |Y' r ω| := abs_mul _ _
            _ ≤ |lam| * ∑ j ∈ Finset.range (m_r r), Xbar (r + j * τ) :=
                mul_le_mul_of_nonneg_left (hY'_bd ω) (abs_nonneg _)
        have h_prod : Real.sqrt (2 * L / V r) * Real.sqrt (2 * V r * L) = 2 * L := by
          rw [← Real.sqrt_mul (by positivity),
            show (2 * L / V r) * (2 * V r * L) = (2 * L) ^ 2 by field_simp [hVpos.ne'],
            Real.sqrt_sq (by positivity)]
        have hmeas_ae : μ {ω | Real.sqrt (2 * V r * L) < s * Y r ω} ≤
            μ {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)} := by
          refine measure_mono_ae ?_
          filter_upwards [hY_ae] with ω hω
          intro hlt
          change Real.sqrt (2 * V r * L) < s * Y r ω at hlt
          change Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)
          rw [← hω] at hlt
          have hlam_eq : lam * Y' r ω = Real.sqrt (2 * L / V r) * (s * Y' r ω) := by
            dsimp [lam]; ring
          calc Real.exp (2 * L)
              = Real.exp (Real.sqrt (2 * L / V r) * Real.sqrt (2 * V r * L)) := by rw [h_prod]
            _ ≤ Real.exp (Real.sqrt (2 * L / V r) * (s * Y' r ω)) :=
                Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlt.le (Real.sqrt_nonneg _))
            _ = Real.exp (lam * Y' r ω) := by rw [hlam_eq]
        have hcheb : Real.exp (2 * L) * μ.real {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)} ≤
            Real.exp L :=
          (mul_meas_ge_le_integral_of_nonneg
            (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le) hexp_int (Real.exp (2 * L))).trans
            hmgf
        have hreal_le : μ.real {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)} ≤ δ / (2 * τ) := by
          have hmul := mul_le_mul_of_nonneg_left hcheb (Real.exp_pos (-(2 * L))).le
          have hcancel : Real.exp (-(2 * L)) *
                (Real.exp (2 * L) * μ.real {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)}) =
              μ.real {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)} := by
            rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
          have hrhs : Real.exp (-(2 * L)) * Real.exp L = δ / (2 * τ) := by
            rw [← Real.exp_add, show -(2 * L) + L = -L by ring, Real.exp_neg]
            dsimp [L]
            rw [Real.exp_log (by positivity), inv_div]
          linarith
        have hbound : μ {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)} ≤
            ENNReal.ofReal (δ / (2 * τ)) := by
          have hcoe : μ {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)} =
              ENNReal.ofReal (μ.real {ω | Real.exp (2 * L) ≤ Real.exp (lam * Y' r ω)}) := by
            rw [Measure.real, ENNReal.ofReal_toReal (measure_ne_top μ _)]
          rw [hcoe]
          exact ENNReal.ofReal_le_ofReal hreal_le
        exact hmeas_ae.trans hbound
      have hpos_side := hone_side 1 (Or.inl rfl)
      have hneg_side := hone_side (-1) (Or.inr rfl)
      have hsub : {ω | Real.sqrt (2 * V r * L) < |Y r ω|} ⊆
          {ω | Real.sqrt (2 * V r * L) < 1 * Y r ω} ∪
            {ω | Real.sqrt (2 * V r * L) < (-1) * Y r ω} := by
        intro ω hω
        change Real.sqrt (2 * V r * L) < |Y r ω| at hω
        rcases le_or_gt 0 (Y r ω) with h0 | h0
        · left; change Real.sqrt (2 * V r * L) < 1 * Y r ω
          rwa [one_mul, ← abs_of_nonneg h0]
        · right; change Real.sqrt (2 * V r * L) < (-1) * Y r ω
          rwa [neg_one_mul, ← abs_of_neg h0]
      calc μ {ω | Real.sqrt (2 * V r * L) < |Y r ω|}
          ≤ μ ({ω | Real.sqrt (2 * V r * L) < 1 * Y r ω} ∪
                {ω | Real.sqrt (2 * V r * L) < (-1) * Y r ω}) := measure_mono hsub
        _ ≤ μ {ω | Real.sqrt (2 * V r * L) < 1 * Y r ω} +
              μ {ω | Real.sqrt (2 * V r * L) < (-1) * Y r ω} := measure_union_le _ _
        _ ≤ ENNReal.ofReal (δ / (2 * τ)) + ENNReal.ofReal (δ / (2 * τ)) := add_le_add hpos_side hneg_side
        _ = ENNReal.ofReal (δ / τ) := by
            rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
            congr 1
            ring
  let Bad : Set Ω := ⋃ r ∈ Finset.range τ, {ω | Real.sqrt (2 * V r * L) < |Y r ω|}
  have hBad_meas : μ Bad ≤ ENNReal.ofReal δ := by
    calc μ Bad ≤ ∑ r ∈ Finset.range τ, μ {ω | Real.sqrt (2 * V r * L) < |Y r ω|} :=
          measure_biUnion_finset_le _ _
      _ ≤ ∑ _r ∈ Finset.range τ, ENNReal.ofReal (δ / τ) := Finset.sum_le_sum h_class_tail
      _ = (τ : ENNReal) * ENNReal.ofReal (δ / τ) := by simp
      _ = ENNReal.ofReal (τ * (δ / τ)) := by
          rw [← ENNReal.ofReal_natCast τ, ← ENNReal.ofReal_mul (Nat.cast_nonneg τ)]
      _ = ENNReal.ofReal δ := by rw [mul_div_cancel₀ _ hτ_pos.ne']
  let Good : Set Ω := {ω | |∑ k ∈ Finset.range (t + 1), X k ω| ≤
    Real.sqrt (2 * τ * (∑ k ∈ Finset.range (t + 1), Xbar k ^ 2) * L)}
  have hcompl_sub : Badᶜ ⊆ Good := by
    intro ω hω
    change |∑ k ∈ Finset.range (t + 1), X k ω| ≤
      Real.sqrt (2 * τ * (∑ k ∈ Finset.range (t + 1), Xbar k ^ 2) * L)
    have hnot : ∀ r ∈ Finset.range τ, |Y r ω| ≤ Real.sqrt (2 * V r * L) := by
      intro r hr
      by_contra hlt
      push Not at hlt
      exact hω (Set.mem_biUnion hr hlt)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.range τ)
      (fun _ => (1 : ℝ)) (fun r => Real.sqrt (2 * V r * L))
    have hcs_simp : (∑ r ∈ Finset.range τ, Real.sqrt (2 * V r * L)) ^ 2 ≤
        2 * τ * (∑ k ∈ Finset.range (t + 1), Xbar k ^ 2) * L := by
      have h1 : (∑ _r ∈ Finset.range τ, (1 : ℝ) ^ 2) = τ := by simp
      have h2 : ∑ r ∈ Finset.range τ, (Real.sqrt (2 * V r * L)) ^ 2 =
          2 * (∑ r ∈ Finset.range τ, V r) * L := by
        have hV_nn : ∀ r, 0 ≤ V r := fun r => Finset.sum_nonneg fun _ _ => sq_nonneg _
        calc ∑ r ∈ Finset.range τ, (Real.sqrt (2 * V r * L)) ^ 2
            = ∑ r ∈ Finset.range τ, (2 * V r * L) := by
              refine Finset.sum_congr rfl fun r _ => Real.sq_sqrt (by positivity)
          _ = 2 * (∑ r ∈ Finset.range τ, V r) * L := by
              rw [← Finset.sum_mul, ← Finset.mul_sum]
      simp only [one_mul] at hcs
      rw [h1, h2, ← hV_sum] at hcs
      linarith
    have hsum_le : |∑ k ∈ Finset.range (t + 1), X k ω| ≤ ∑ r ∈ Finset.range τ, Real.sqrt (2 * V r * L) := by
      calc |∑ k ∈ Finset.range (t + 1), X k ω|
          = |∑ r ∈ Finset.range τ, Y r ω| := by rw [hY_sum]
        _ ≤ ∑ r ∈ Finset.range τ, |Y r ω| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ r ∈ Finset.range τ, Real.sqrt (2 * V r * L) := Finset.sum_le_sum hnot
    exact hsum_le.trans (Real.le_sqrt_of_sq_le hcs_simp)
  have hBad_meas_set : MeasurableSet Bad := by
    refine Finset.measurableSet_biUnion _ fun r _ => ?_
    have hY_meas : Measurable (Y r) :=
      Finset.measurable_sum _ fun j _ => (hadapt _).mono (ℱ.le _) le_rfl
    exact measurableSet_lt measurable_const hY_meas.abs
  have hprob : ENNReal.ofReal (1 - δ) ≤ μ Badᶜ := by
    rw [prob_compl_eq_one_sub hBad_meas_set]
    rw [ENNReal.ofReal_sub _ hδ0.le, ENNReal.ofReal_one]
    exact tsub_le_tsub_left hBad_meas 1
  exact hprob.trans (measure_mono hcompl_sub)
