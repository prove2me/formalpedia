-- Prove2me | solution 1 for ListHashFurstenberg.Main.Supplement.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @OvermanOu
-- created : 2026-11-30T07:25:50.905594+00:00
-- url     : https://prove2.me/submissions/76a64299-3054-4f1b-a3eb-1287e5195d71

import Mathlib

open MeasureTheory

private lemma rpow_le_young {q a b : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (ha : 0 ≤ a) (hb : 0 < b) :
    a ^ q ≤ q * b ^ (q - 1) * a + (1 - q) * b ^ q := by
  have h1q : 0 ≤ 1 - q := sub_nonneg.mpr hq1.le
  have hw : q + (1 - q) = 1 := by ring
  have hgm := Real.geom_mean_le_arith_mean2_weighted hq0.le h1q (div_nonneg ha hb.le) zero_le_one hw
  rw [Real.one_rpow, mul_one, mul_one] at hgm
  have hmul : (a / b) ^ q * b ^ q = a ^ q := by
    rw [← Real.mul_rpow (div_nonneg ha hb.le) hb.le, div_mul_cancel₀ a hb.ne']
  have hrhs : (q * (a / b) + (1 - q)) * b ^ q =
      q * b ^ (q - 1) * a + (1 - q) * b ^ q := by
    have hb_eq : b ^ q * b⁻¹ = b ^ (q - 1) := by
      rw [sub_eq_add_neg, Real.rpow_add hb, Real.rpow_neg_one]
    calc (q * (a / b) + (1 - q)) * b ^ q
        = q * a * (b ^ q * b⁻¹) + (1 - q) * b ^ q := by ring
      _ = q * b ^ (q - 1) * a + (1 - q) * b ^ q := by rw [hb_eq]; ring
  calc a ^ q = (a / b) ^ q * b ^ q := hmul.symm
    _ ≤ (q * (a / b) + (1 - q)) * b ^ q :=
        mul_le_mul_of_nonneg_right hgm (Real.rpow_nonneg hb.le q)
    _ = q * b ^ (q - 1) * a + (1 - q) * b ^ q := hrhs

private lemma rpow_add_le {q x δ : ℝ} (hq1 : q ≤ 1) (hx : 0 ≤ x) (hδ : 0 < δ) :
    (x + δ) ^ q ≤ x ^ q + δ ^ q := by
  have hxd : 0 < x + δ := by linarith
  have h1 : x / (x + δ) ≤ (x / (x + δ)) ^ q := by
    have hle1 : x / (x + δ) ≤ 1 := (div_le_one hxd).mpr (by linarith)
    exact Real.self_le_rpow_of_le_one (div_nonneg hx hxd.le) hle1 hq1
  have h2 : δ / (x + δ) ≤ (δ / (x + δ)) ^ q := by
    have hle1 : δ / (x + δ) ≤ 1 := (div_le_one hxd).mpr (by linarith)
    exact Real.self_le_rpow_of_le_one (div_nonneg hδ.le hxd.le) hle1 hq1
  have hsum1 : x / (x + δ) + δ / (x + δ) = 1 := by
    field_simp [hxd.ne']
  have hsum_rpow : 1 ≤ (x / (x + δ)) ^ q + (δ / (x + δ)) ^ q := by linarith
  have hmul := mul_le_mul_of_nonneg_right hsum_rpow (Real.rpow_nonneg hxd.le q)
  rw [one_mul, add_mul, ← Real.mul_rpow (div_nonneg hx hxd.le) hxd.le,
    ← Real.mul_rpow (div_nonneg hδ.le hxd.le) hxd.le,
    div_mul_cancel₀ x hxd.ne', div_mul_cancel₀ δ hxd.ne'] at hmul
  exact hmul

private lemma two_rpow_le_one_add {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ ≤ 1) :
    (2 : ℝ) ^ θ ≤ 1 + θ := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (Real.log 2))
    (sub_nonneg.mpr hθ1) hθ0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hconv
  have hlhs : Real.exp (θ * Real.log 2) = (2 : ℝ) ^ θ := by
    rw [Real.rpow_def_of_pos (by norm_num), mul_comm]
  rw [hlhs] at hconv
  linarith

theorem solution {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (k : ℕ) (α : ℕ → Ω → ℝ) (α₀ : ℝ)
    (hα₀ : 0 < α₀ ∧ α₀ < 1)
    (hzero : α 0 = fun _ => α₀)
    (hmeas : ∀ i ≤ k, Measurable (α i))
    (hstep : ∀ i < k, ∀ᵐ ω ∂μ, 0 ≤ α (i + 1) ω ∧ α (i + 1) ω ≤ α i ω)
    (hcond : ∀ i < k,
      (μ[α (i + 1) | ⨆ j : Fin i, MeasurableSpace.comap (α (j.val + 1)) (borel ℝ)])
        ≤ᵐ[μ] (fun ω => (α i ω) ^ 2))
    (t : ℝ) (ht : 0 < t ∧ t < 1) :
    μ.real {ω | t ≤ α k ω} ≤
      Real.rpow α₀ ((k : ℝ) - Real.logb 2 (Real.logb 2 (1 / t)) +
        Real.logb 2 (Real.logb 2 (1 / α₀))) := by
  let r : ℝ := Real.logb 2 (Real.logb 2 (1 / t)) - Real.logb 2 (Real.logb 2 (1 / α₀))
  have hexp_eq : (k : ℝ) - Real.logb 2 (Real.logb 2 (1 / t)) +
      Real.logb 2 (Real.logb 2 (1 / α₀)) = (k : ℝ) - r := by
    dsimp [r]; ring
  rw [hexp_eq]
  change μ.real {ω | t ≤ α k ω} ≤ α₀ ^ ((k : ℝ) - r)
  have hα_ae : ∀ i ≤ k, ∀ᵐ ω ∂μ, 0 ≤ α i ω ∧ α i ω ≤ α₀ := by
    intro i hi
    induction i with
    | zero =>
      filter_upwards with ω
      rw [hzero]
      exact ⟨hα₀.1.le, le_rfl⟩
    | succ i ih =>
      have ih_i := ih (Nat.le_of_succ_le hi)
      filter_upwards [ih_i, hstep i hi] with ω h1 h2
      exact ⟨h2.1, h2.2.trans h1.2⟩
  rcases le_or_gt (k : ℝ) r with hkr | hkr
  · have hle0 : (k : ℝ) - r ≤ 0 := sub_nonpos.mpr hkr
    have hrhs : 1 ≤ α₀ ^ ((k : ℝ) - r) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hα₀.1 hα₀.2.le hle0
    exact measureReal_le_one.trans hrhs
  rcases lt_or_ge r 0 with hr0 | hr0
  · have hinv_t : 1 < 1 / t := one_lt_one_div ht.1 ht.2
    have hinv_a : 1 < 1 / α₀ := one_lt_one_div hα₀.1 hα₀.2
    have hlt_log2 : Real.logb 2 (Real.logb 2 (1 / t)) < Real.logb 2 (Real.logb 2 (1 / α₀)) :=
      sub_neg.mp hr0
    have hlt_log1 : Real.logb 2 (1 / t) < Real.logb 2 (1 / α₀) :=
      (Real.logb_lt_logb_iff (by norm_num) (Real.logb_pos (by norm_num) hinv_t)
        (Real.logb_pos (by norm_num) hinv_a)).mp hlt_log2
    have hlt_inv : 1 / t < 1 / α₀ :=
      (Real.logb_lt_logb_iff (by norm_num) (one_div_pos.mpr ht.1) (one_div_pos.mpr hα₀.1)).mp hlt_log1
    have hα_lt_t : α₀ < t := by
      rw [one_div, one_div, inv_lt_inv₀ ht.1 hα₀.1] at hlt_inv
      exact hlt_inv
    have hnull : μ {ω | t ≤ α k ω} = 0 := by
      rw [measure_eq_zero_iff_ae_notMem]
      filter_upwards [hα_ae k le_rfl] with ω hω
      simp only [not_le]
      exact hω.2.trans_lt hα_lt_t
    have hreal0 : μ.real {ω | t ≤ α k ω} = 0 := by simp [measureReal_def, hnull]
    rw [hreal0]
    exact Real.rpow_nonneg hα₀.1.le _
  · let m : ℕ := Nat.floor r
    have hm_le : (m : ℝ) ≤ r := Nat.floor_le hr0
    have hm_lt : (m : ℝ) < k := hm_le.trans_lt hkr
    have hm_nat : m < k := by exact_mod_cast hm_lt
    let θ : ℝ := r - m
    have hθ0 : 0 ≤ θ := sub_nonneg.mpr hm_le
    have hθ1 : θ < 1 := by
      dsimp [θ]
      linarith [Nat.lt_floor_add_one r]
    have hinv_t : 1 < 1 / t := one_lt_one_div ht.1 ht.2
    have hinv_a : 1 < 1 / α₀ := one_lt_one_div hα₀.1 hα₀.2
    have hl1t : 0 < Real.logb 2 (1 / t) := Real.logb_pos (by norm_num) hinv_t
    have hl1a : 0 < Real.logb 2 (1 / α₀) := Real.logb_pos (by norm_num) hinv_a
    have h2r : (2 : ℝ) ^ r = Real.logb 2 (1 / t) / Real.logb 2 (1 / α₀) := by
      dsimp [r]
      rw [Real.rpow_sub (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hl1t,
        Real.rpow_logb (by norm_num) (by norm_num) hl1a]
    have h2r_log : (2 : ℝ) ^ r = Real.log t / Real.log α₀ := by
      rw [h2r, Real.logb, Real.logb, div_div_div_cancel_right₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne',
        one_div, one_div, Real.log_inv, Real.log_inv, neg_div_neg_eq]
    have ht_eq : t = α₀ ^ ((2 : ℝ) ^ r) := by
      rw [Real.rpow_def_of_pos hα₀.1 ((2 : ℝ) ^ r), h2r_log,
        mul_div_cancel₀ _ (Real.log_neg hα₀.1 hα₀.2).ne, Real.exp_log ht.1]
    have ht_m_eq : t ^ ((2 : ℝ) ^ (-(m : ℝ))) = α₀ ^ ((2 : ℝ) ^ θ) := by
      rw [ht_eq, ← Real.rpow_mul hα₀.1.le, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
      rfl
    let 𝒢 : ℕ → MeasurableSpace Ω := fun i =>
      ⨆ j : Fin i, MeasurableSpace.comap (α (j.val + 1)) (borel ℝ)
    have h𝒢_le : ∀ i ≤ k, 𝒢 i ≤ ‹MeasurableSpace Ω› := fun i hi => by
      refine iSup_le fun j => ?_
      have hj : j.val + 1 ≤ k := Nat.le_trans j.isLt hi
      have hm := hmeas (j.val + 1) hj
      have hborel : (borel ℝ : MeasurableSpace ℝ) = Real.measurableSpace := rfl
      rw [hborel]
      exact hm.comap_le
    have hα_𝒢 : ∀ i < k, StronglyMeasurable[𝒢 i] (α i) := fun i _ => by
      cases i with
      | zero =>
        rw [hzero]
        exact stronglyMeasurable_const
      | succ n =>
        refine Measurable.stronglyMeasurable ?_
        have hle : MeasurableSpace.comap (α (n + 1)) Real.measurableSpace ≤ 𝒢 (n + 1) := by
          have hborel : Real.measurableSpace = (borel ℝ : MeasurableSpace ℝ) := rfl
          rw [hborel]
          exact le_iSup (fun j : Fin (n + 1) => MeasurableSpace.comap (α (j.val + 1)) (borel ℝ))
            ⟨n, Nat.lt_succ_self n⟩
        exact (comap_measurable (α (n + 1))).mono hle le_rfl
    have hα_int : ∀ i ≤ k, Integrable (α i) μ := fun i hi =>
      Integrable.of_mem_Icc 0 α₀ (hmeas i hi).aemeasurable (hα_ae i hi)
    have hα_rpow_int : ∀ i ≤ k, ∀ p : ℝ, 0 < p →
        Integrable (fun ω => α i ω ^ p) μ := fun i hi p hp => by
      have hm : Measurable (fun ω => α i ω ^ p) :=
        (Real.continuous_rpow_const hp.le).measurable.comp (hmeas i hi)
      refine Integrable.of_mem_Icc 0 (α₀ ^ p) hm.aemeasurable ?_
      filter_upwards [hα_ae i hi] with ω hω
      exact ⟨Real.rpow_nonneg hω.1 p, Real.rpow_le_rpow hω.1 hω.2 hp.le⟩
    have hstep_A : ∀ j ≤ k - m, ∫ ω, α j ω ∂μ ≤ α₀ ^ (j + 1) := by
      intro j hj
      induction j with
      | zero =>
        simp [hzero]
      | succ j ih =>
        have hj_lt : j < k := by omega
        have hj_le : j ≤ k - m := Nat.le_of_succ_le hj
        have ih_j := ih hj_le
        have hce_int : ∫ ω, α (j + 1) ω ∂μ = ∫ ω, (μ[α (j + 1) | 𝒢 j]) ω ∂μ :=
          (integral_condExp (h𝒢_le j hj_lt.le)).symm
        have hα2_int : Integrable (fun ω => (α j ω) ^ 2) μ := by
          simpa [Real.rpow_two] using hα_rpow_int j hj_lt.le 2 (by norm_num)
        have hαj_le : ∀ᵐ ω ∂μ, (α j ω) ^ 2 ≤ α₀ * α j ω := by
          filter_upwards [hα_ae j hj_lt.le] with ω hω
          calc (α j ω) ^ 2 = α j ω * α j ω := sq _
            _ ≤ α₀ * α j ω := mul_le_mul_of_nonneg_right hω.2 hω.1
        calc ∫ ω, α (j + 1) ω ∂μ
            = ∫ ω, (μ[α (j + 1) | 𝒢 j]) ω ∂μ := hce_int
          _ ≤ ∫ ω, (α j ω) ^ 2 ∂μ := integral_mono_ae integrable_condExp hα2_int (hcond j hj_lt)
          _ ≤ ∫ ω, α₀ * α j ω ∂μ := integral_mono_ae hα2_int ((hα_int j hj_lt.le).const_mul α₀) hαj_le
          _ = α₀ * ∫ ω, α j ω ∂μ := integral_const_mul α₀ _
          _ ≤ α₀ * α₀ ^ (j + 1) := mul_le_mul_of_nonneg_left ih_j hα₀.1.le
          _ = α₀ ^ (j + 2) := by ring
    have moment_step : ∀ j < k, ∀ q : ℝ, 0 < q → q < 1 →
        ∫ ω, α (j + 1) ω ^ q ∂μ ≤ ∫ ω, α j ω ^ (2 * q) ∂μ := by
      intro j hj q hq0 hq1
      let L : ℝ := ∫ ω, α (j + 1) ω ^ q ∂μ
      let R : ℝ := ∫ ω, α j ω ^ (2 * q) ∂μ
      by_contra! hgt
      have hdiff : 0 < (L - R) / 2 := div_pos (sub_pos.mpr hgt) (by norm_num)
      let δ : ℝ := ((L - R) / 2) ^ (1 / q)
      have hδ : 0 < δ := Real.rpow_pos_of_pos hdiff (1 / q)
      have hδq : δ ^ q = (L - R) / 2 := by
        dsimp [δ]
        rw [← Real.rpow_mul hdiff.le, one_div_mul_cancel hq0.ne', Real.rpow_one]
      let g : Ω → ℝ := fun ω => q * Real.exp ((q - 1) * Real.log ((α j ω) ^ 2 + δ))
      have hg_eq : ∀ ω, g ω = q * ((α j ω) ^ 2 + δ) ^ (q - 1) := fun ω => by
        dsimp [g]
        rw [Real.rpow_def_of_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ), mul_comm (q - 1)]
      have hg_smeas : StronglyMeasurable[𝒢 j] g :=
        (measurable_const.mul (Real.continuous_exp.measurable.comp (measurable_const.mul
          (Real.measurable_log.comp (((hα_𝒢 j hj).measurable.pow_const 2).add_const δ))))).stronglyMeasurable
      have hg_bound : ∀ ω, ‖g ω‖ ≤ q * δ ^ (q - 1) := fun ω => by
        rw [hg_eq]
        have hpos_base : δ ≤ (α j ω) ^ 2 + δ := le_add_of_nonneg_left (sq_nonneg _)
        have hg_nonneg : 0 ≤ q * ((α j ω) ^ 2 + δ) ^ (q - 1) :=
          mul_nonneg hq0.le (Real.rpow_nonneg (by linarith) _)
        rw [Real.norm_eq_abs, abs_of_nonneg hg_nonneg]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hδ hpos_base (by linarith)) hq0.le
      have hg_nonneg : ∀ ω, 0 ≤ g ω := fun ω => by
        rw [hg_eq]
        exact mul_nonneg hq0.le (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.le) _)
      have hgα_int : Integrable (fun ω => g ω * α (j + 1) ω) μ :=
        (hα_int (j + 1) hj).bdd_mul (hg_smeas.mono (h𝒢_le j hj.le)).aestronglyMeasurable
          (Filter.Eventually.of_forall hg_bound)
      have hgα2_int : Integrable (fun ω => g ω * (α j ω) ^ 2) μ := by
        have h2 : Integrable (fun ω => (α j ω) ^ 2) μ := by
          simpa [Real.rpow_two] using hα_rpow_int j hj.le 2 (by norm_num)
        exact h2.bdd_mul (hg_smeas.mono (h𝒢_le j hj.le)).aestronglyMeasurable
          (Filter.Eventually.of_forall hg_bound)
      have hce_g : ∫ ω, g ω * α (j + 1) ω ∂μ ≤ ∫ ω, g ω * (α j ω) ^ 2 ∂μ := by
        have hce := condExp_mul_of_stronglyMeasurable_left hg_smeas hgα_int (hα_int (j + 1) hj)
        calc ∫ ω, g ω * α (j + 1) ω ∂μ
            = ∫ ω, (μ[fun ω => g ω * α (j + 1) ω | 𝒢 j]) ω ∂μ :=
                (integral_condExp (h𝒢_le j hj.le)).symm
          _ = ∫ ω, g ω * (μ[α (j + 1) | 𝒢 j]) ω ∂μ := integral_congr_ae hce
          _ ≤ ∫ ω, g ω * (α j ω) ^ 2 ∂μ := by
              refine integral_mono_ae ?_ hgα2_int ?_
              · exact integrable_condExp.congr (by filter_upwards [hce] with ω hω; exact hω)
              · filter_upwards [hcond j hj] with ω hω
                exact mul_le_mul_of_nonneg_left hω (hg_nonneg ω)
      let term2 : Ω → ℝ := fun ω => (1 - q) * ((α j ω) ^ 2 + δ) ^ q
      have hterm2_int : Integrable term2 μ := by
        have hm2 : Measurable term2 :=
          measurable_const.mul ((Real.continuous_rpow_const hq0.le).measurable.comp
            (((hmeas j hj.le).pow_const 2).add_const δ))
        refine Integrable.of_bound hm2.aestronglyMeasurable ((1 - q) * (α₀ ^ 2 + δ) ^ q) ?_
        filter_upwards [hα_ae j hj.le] with ω hω
        have hnonneg : 0 ≤ term2 ω := mul_nonneg (sub_nonneg.mpr hq1.le)
          (Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.le) q)
        rw [Real.norm_eq_abs, abs_of_nonneg hnonneg]
        exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hδ.le)
          (add_le_add (pow_le_pow_left₀ hω.1 hω.2 2) le_rfl) hq0.le) (sub_nonneg.mpr hq1.le)
      have hpoint_young : ∀ᵐ ω ∂μ, α (j + 1) ω ^ q ≤ g ω * α (j + 1) ω + term2 ω := by
        filter_upwards [hα_ae (j + 1) hj] with ω hω
        rw [hg_eq]
        exact rpow_le_young hq0 hq1 hω.1 (add_pos_of_nonneg_of_pos (sq_nonneg _) hδ)
      have hid_term : ∀ ω, g ω * (α j ω) ^ 2 + term2 ω ≤ ((α j ω) ^ 2 + δ) ^ q := fun ω => by
        rw [hg_eq]
        have hbpos : 0 < (α j ω) ^ 2 + δ := add_pos_of_nonneg_of_pos (sq_nonneg _) hδ
        have hrel : ((α j ω) ^ 2 + δ) ^ (q - 1) * ((α j ω) ^ 2 + δ) = ((α j ω) ^ 2 + δ) ^ q := by
          rw [sub_eq_add_neg, Real.rpow_add hbpos, Real.rpow_neg_one, mul_assoc,
            inv_mul_cancel₀ hbpos.ne', mul_one]
        calc q * ((α j ω) ^ 2 + δ) ^ (q - 1) * (α j ω) ^ 2 + (1 - q) * ((α j ω) ^ 2 + δ) ^ q
            = q * ((α j ω) ^ 2 + δ) ^ (q - 1) * ((α j ω) ^ 2 + δ - δ) +
                (1 - q) * ((α j ω) ^ 2 + δ) ^ q := by ring_nf
          _ = q * (((α j ω) ^ 2 + δ) ^ (q - 1) * ((α j ω) ^ 2 + δ)) -
                q * ((α j ω) ^ 2 + δ) ^ (q - 1) * δ +
                (1 - q) * ((α j ω) ^ 2 + δ) ^ q := by ring
          _ ≤ q * ((α j ω) ^ 2 + δ) ^ q + (1 - q) * ((α j ω) ^ 2 + δ) ^ q := by
                rw [hrel]
                linarith [mul_nonneg (mul_nonneg hq0.le (Real.rpow_nonneg hbpos.le (q - 1))) hδ.le]
          _ = ((α j ω) ^ 2 + δ) ^ q := by ring
      have hrpow_shift_int : Integrable (fun ω => ((α j ω) ^ 2 + δ) ^ q) μ := by
        have hm2 : Measurable (fun ω => ((α j ω) ^ 2 + δ) ^ q) :=
          (Real.continuous_rpow_const hq0.le).measurable.comp (((hmeas j hj.le).pow_const 2).add_const δ)
        refine Integrable.of_bound hm2.aestronglyMeasurable ((α₀ ^ 2 + δ) ^ q) ?_
        filter_upwards [hα_ae j hj.le] with ω hω
        have hnn : 0 ≤ ((α j ω) ^ 2 + δ) ^ q := Real.rpow_nonneg (add_nonneg (sq_nonneg _) hδ.le) q
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        exact Real.rpow_le_rpow (add_nonneg (sq_nonneg _) hδ.le)
          (add_le_add (pow_le_pow_left₀ hω.1 hω.2 2) le_rfl) hq0.le
      have hpoint_add : ∀ᵐ ω ∂μ, ((α j ω) ^ 2 + δ) ^ q ≤ α j ω ^ (2 * q) + δ ^ q := by
        filter_upwards [hα_ae j hj.le] with ω hω
        have h1 := rpow_add_le hq1.le (sq_nonneg (α j ω)) hδ
        have h2 : ((α j ω) ^ 2) ^ q = α j ω ^ (2 * q) := by
          rw [← Real.rpow_natCast (α j ω) 2, ← Real.rpow_mul hω.1]
          norm_num
        linarith
      have hL_le : L ≤ R + δ ^ q := by
        calc L ≤ ∫ ω, (g ω * α (j + 1) ω + term2 ω) ∂μ :=
              integral_mono_ae (hα_rpow_int (j + 1) hj q hq0) (hgα_int.add hterm2_int) hpoint_young
          _ = ∫ ω, g ω * α (j + 1) ω ∂μ + ∫ ω, term2 ω ∂μ := integral_add hgα_int hterm2_int
          _ ≤ ∫ ω, g ω * (α j ω) ^ 2 ∂μ + ∫ ω, term2 ω ∂μ := add_le_add hce_g le_rfl
          _ = ∫ ω, (g ω * (α j ω) ^ 2 + term2 ω) ∂μ := (integral_add hgα2_int hterm2_int).symm
          _ ≤ ∫ ω, ((α j ω) ^ 2 + δ) ^ q ∂μ :=
              integral_mono_ae (hgα2_int.add hterm2_int) hrpow_shift_int (Filter.Eventually.of_forall hid_term)
          _ ≤ ∫ ω, (α j ω ^ (2 * q) + δ ^ q) ∂μ :=
              integral_mono_ae hrpow_shift_int ((hα_rpow_int j hj.le (2 * q) (by positivity)).add (integrable_const _)) hpoint_add
          _ = ∫ ω, α j ω ^ (2 * q) ∂μ + ∫ _ : Ω, δ ^ q ∂μ :=
              integral_add (hα_rpow_int j hj.le (2 * q) (by positivity)) (integrable_const _)
          _ = R + δ ^ q := by simp [R]
      linarith
    have hstep_B : ∀ u ≤ m, ∫ ω, α (k - m + u) ω ^ ((2 : ℝ) ^ (-(u : ℝ))) ∂μ ≤
        α₀ ^ (k - m + 1) := by
      intro u hu
      induction u with
      | zero =>
        simp only [Nat.add_zero, Nat.cast_zero, neg_zero, Real.rpow_zero, Real.rpow_one]
        exact hstep_A (k - m) le_rfl
      | succ u ih =>
        have hu_le : u ≤ m := Nat.le_of_succ_le hu
        have ih_u := ih hu_le
        have hjk : k - m + u < k := by omega
        let q : ℝ := (2 : ℝ) ^ (-((u + 1 : ℕ) : ℝ))
        have hq0 : 0 < q := Real.rpow_pos_of_pos (by norm_num) _
        have hq1 : q < 1 :=
          Real.rpow_lt_one_of_one_lt_of_neg (by norm_num : (1 : ℝ) < 2)
            (neg_neg_of_pos (Nat.cast_pos.mpr (Nat.succ_pos u)))
        have h2q : 2 * q = (2 : ℝ) ^ (-(u : ℝ)) := by
          dsimp [q]
          calc (2 : ℝ) * (2 : ℝ) ^ (-((u + 1 : ℕ) : ℝ))
              = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-((u + 1 : ℕ) : ℝ)) := by rw [Real.rpow_one]
            _ = (2 : ℝ) ^ (1 + (-((u + 1 : ℕ) : ℝ))) :=
                (Real.rpow_add (by norm_num : (0 : ℝ) < 2) 1 (-((u + 1 : ℕ) : ℝ))).symm
            _ = (2 : ℝ) ^ (-(u : ℝ)) := by congr 1; push_cast; ring
        have hms := moment_step (k - m + u) hjk q hq0 hq1
        rw [h2q] at hms
        have hidx : k - m + (u + 1) = k - m + u + 1 := by omega
        have h_exp : (2 : ℝ) ^ (-((u + 1 : ℕ) : ℝ)) = q := rfl
        rw [hidx, h_exp]
        exact hms.trans ih_u
    have hfinal_int : ∫ ω, α k ω ^ ((2 : ℝ) ^ (-(m : ℝ))) ∂μ ≤ α₀ ^ (k - m + 1) := by
      have hB := hstep_B m le_rfl
      have hkm : k - m + m = k := Nat.sub_add_cancel hm_nat.le
      rwa [hkm] at hB
    let qm : ℝ := (2 : ℝ) ^ (-(m : ℝ))
    have hqm_pos : 0 < qm := Real.rpow_pos_of_pos (by norm_num) _
    have hnonneg_qm : 0 ≤ᵐ[μ] fun ω => α k ω ^ qm := by
      filter_upwards [hα_ae k le_rfl] with ω hω
      exact Real.rpow_nonneg hω.1 qm
    have hmarkov := mul_meas_ge_le_integral_of_nonneg hnonneg_qm (hα_rpow_int k le_rfl qm hqm_pos)
      (α₀ ^ ((2 : ℝ) ^ θ))
    have hset_sub : {ω | t ≤ α k ω} ⊆ {ω | α₀ ^ ((2 : ℝ) ^ θ) ≤ α k ω ^ qm} := by
      intro ω hω
      rw [← ht_m_eq]
      exact Real.rpow_le_rpow ht.1.le hω hqm_pos.le
    have hmeas_le : μ.real {ω | t ≤ α k ω} ≤ μ.real {ω | α₀ ^ ((2 : ℝ) ^ θ) ≤ α k ω ^ qm} :=
      measureReal_mono hset_sub
    have hden_pos : 0 < α₀ ^ ((2 : ℝ) ^ θ) := Real.rpow_pos_of_pos hα₀.1 _
    have hprob_le : μ.real {ω | t ≤ α k ω} ≤ α₀ ^ (k - m + 1) / α₀ ^ ((2 : ℝ) ^ θ) := by
      have h1 : α₀ ^ ((2 : ℝ) ^ θ) * μ.real {ω | t ≤ α k ω} ≤ α₀ ^ (k - m + 1) :=
        calc α₀ ^ ((2 : ℝ) ^ θ) * μ.real {ω | t ≤ α k ω}
            ≤ α₀ ^ ((2 : ℝ) ^ θ) *
                μ.real {ω | α₀ ^ ((2 : ℝ) ^ θ) ≤ α k ω ^ qm} :=
              mul_le_mul_of_nonneg_left hmeas_le hden_pos.le
          _ ≤ ∫ ω, α k ω ^ qm ∂μ := hmarkov
          _ ≤ α₀ ^ (k - m + 1) := hfinal_int
      exact (le_div_iff₀ hden_pos).mpr (by rwa [mul_comm])
    have hdiv_eq : α₀ ^ (k - m + 1) / α₀ ^ ((2 : ℝ) ^ θ) =
        α₀ ^ ((k : ℝ) - (m : ℝ) + 1 - (2 : ℝ) ^ θ) := by
      rw [← Real.rpow_natCast α₀ (k - m + 1), ← Real.rpow_sub hα₀.1]
      congr 1
      have hcast : ((k - m + 1 : ℕ) : ℝ) = (k : ℝ) - (m : ℝ) + 1 := by
        rw [Nat.cast_add, Nat.cast_sub hm_nat.le, Nat.cast_one]
      rw [hcast]
    have h2θ : (2 : ℝ) ^ θ ≤ 1 + θ := two_rpow_le_one_add hθ0 hθ1.le
    have hexp_ge : (k : ℝ) - r ≤ (k : ℝ) - (m : ℝ) + 1 - (2 : ℝ) ^ θ := by
      dsimp [θ] at h2θ ⊢
      linarith
    have hpow_mono : α₀ ^ ((k : ℝ) - (m : ℝ) + 1 - (2 : ℝ) ^ θ) ≤ α₀ ^ ((k : ℝ) - r) :=
      Real.rpow_le_rpow_of_exponent_ge hα₀.1 hα₀.2.le hexp_ge
    exact hprob_le.trans (hdiv_eq ▸ hpow_mono)
