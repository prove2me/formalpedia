-- Prove2me | solution 1 for BanditGD.Regret.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-02T21:00:01.809559+00:00
-- url     : https://prove2.me/submissions/cc6ffb24-47b8-4336-9b8b-7dc2523a1c51

import Mathlib
import Definitions.hex_47.hex_9f.Def_RegretBandits_Nonlinear_OSGD
import Definitions.hex_e9.hex_62.Def_BanditGD_Regret_Setting
open MeasureTheory

lemma bgd_proj_le {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))} (hS : Convex ℝ S)
    {z p y : EuclideanSpace ℝ (Fin d)} (hp : RegretBandits.Nonlinear.IsNearestPoint S z p)
    (hy : y ∈ S) : ‖p - y‖ ^ 2 ≤ ‖z - y‖ ^ 2 := by
  obtain ⟨hpS, hmin⟩ := hp
  have : Nonempty S := ⟨⟨p, hpS⟩⟩
  have heq : ‖z - p‖ = ⨅ w : S, ‖z - w‖ := by
    apply le_antisymm
    · refine le_ciInf fun w => ?_
      have := hmin w.1 w.2
      rwa [norm_sub_rev p z, norm_sub_rev w.1 z] at this
    · have hb : BddBelow (Set.range fun w : S => ‖z - (w : EuclideanSpace ℝ (Fin d))‖) :=
        ⟨0, by rintro _ ⟨w, rfl⟩; exact norm_nonneg _⟩
      exact ciInf_le hb (⟨p, hpS⟩ : S)
  have hinner := (norm_eq_iInf_iff_real_inner_le_zero hS hpS).1 heq y hy
  have h1 : z - y = (z - p) + (p - y) := by abel
  have h2 : inner ℝ (z - p) (p - y) = - inner ℝ (z - p) (y - p) := by
    rw [← inner_neg_right, neg_sub]
  rw [h1, norm_add_sq_real, h2]
  nlinarith [sq_nonneg ‖z - p‖]

lemma bgd_grad_ineq {d : ℕ} {S : Set (EuclideanSpace ℝ (Fin d))}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {gf a b : EuclideanSpace ℝ (Fin d)}
    (hf : ConvexOn ℝ S f) (ha : a ∈ S) (hb : b ∈ S) (hg : HasGradientAt f gf a) :
    f a - f b ≤ inner ℝ (a - b) gf := by
  set L : ℝ →ᵃ[ℝ] EuclideanSpace ℝ (Fin d) := AffineMap.lineMap a b
  have hc : ConvexOn ℝ (L ⁻¹' S) (f ∘ L) := hf.comp_affineMap L
  have h0 : (0:ℝ) ∈ L ⁻¹' S := by simp [L, ha]
  have h1 : (1:ℝ) ∈ L ⁻¹' S := by simp [L, hb]
  have hd : HasDerivAt (f ∘ L) (inner ℝ gf (b - a)) 0 := by
    have hF : HasFDerivAt f (InnerProductSpace.toDual ℝ _ gf) (L 0) := by
      simpa [L] using hg.hasFDerivAt
    have := hF.comp_hasDerivAt (0:ℝ) (AffineMap.hasDerivAt_lineMap (a := a) (b := b) (x := 0))
    simpa using this
  have := hc.le_slope_of_hasDerivAt h0 h1 zero_lt_one hd
  rw [slope_def_field] at this
  simp [L] at this
  have h3 : inner ℝ (a - b) gf = - inner ℝ gf (b - a) := by
    rw [real_inner_comm, ← inner_neg_right, neg_sub]
  linarith

theorem solution {d : ℕ} (S : Set (EuclideanSpace ℝ (Fin d))) (hSconv : Convex ℝ S) (hSclosed : IsClosed S)
    (R : ℝ) (hR : 0 < R) (h0S : (0 : EuclideanSpace ℝ (Fin d)) ∈ S) (hSR : S ⊆ Metric.closedBall 0 R)
    (c : ℕ → EuclideanSpace ℝ (Fin d) → ℝ) (gc : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hcconv : ∀ t, ConvexOn ℝ S (c t)) (hcgrad : ∀ t, ∀ x ∈ S, HasGradientAt (c t) (gc t x) x)
    (n : ℕ) (hn : 1 ≤ n) (G η : ℝ) (hG : 0 < G) (hη : η = R / (G * Real.sqrt n))
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (g x : ℕ → Ω → EuclideanSpace ℝ (Fin d)) (hgm : ∀ t, Measurable (g t)) (hxm : ∀ t, Measurable (x t))
    (hgG : ∀ t ω, ‖g t ω‖ ≤ G)
    (hrun : ∀ ω, BanditGD.Regret.IsExpectedGDRun S η (fun t => g t ω) (fun t => x t ω))
    (hunb : ∀ t, 1 ≤ t →
      P[g t | MeasurableSpace.comap (x t) inferInstance] =ᵐ[P] fun ω => gc t (x t ω)) :
    RegretBandits.Nonlinear.pseudoRegret S c P x n ≤ R * G * Real.sqrt n := by
  classical
  have hxS : ∀ ω, ∀ t, 1 ≤ t → x t ω ∈ S := by
    intro ω t ht
    induction t, ht using Nat.le_induction with
    | base => have h := (hrun ω).1; simp only at h; rw [h]; exact h0S
    | succ k hk _ => exact ((hrun ω).2 k hk).1
  have hnormS : ∀ z ∈ S, ‖z‖ ≤ R := fun z hz => by simpa using hSR hz
  have hsqrt : 0 < Real.sqrt n := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hηpos : 0 < η := by rw [hη]; positivity
  -- deterministic Zinkevich bound, pointwise in ω
  have hdet : ∀ ω, ∀ y ∈ S,
      ∑ t ∈ Finset.Icc 1 n, inner ℝ (x t ω - y) (g t ω) ≤ R * G * Real.sqrt n := by
    intro ω y hy
    have step : ∀ t, 1 ≤ t → 2 * η * inner ℝ (x t ω - y) (g t ω)
        ≤ ‖x t ω - y‖ ^ 2 - ‖x (t+1) ω - y‖ ^ 2 + η ^ 2 * G ^ 2 := by
      intro t ht
      have h1 := bgd_proj_le hSconv ((hrun ω).2 t ht) hy
      simp only at h1
      have h2 : x t ω - η • g t ω - y = (x t ω - y) - η • g t ω := by abel
      rw [h2, norm_sub_sq_real (x t ω - y), inner_smul_right, norm_smul, Real.norm_eq_abs,
        abs_of_pos hηpos] at h1
      have h3 : ‖g t ω‖ ^ 2 ≤ G ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hgG t ω) 2
      nlinarith [mul_le_mul_of_nonneg_left h3 (sq_nonneg η)]
    have tele : ∀ m : ℕ, 2 * η * ∑ t ∈ Finset.Icc 1 m, inner ℝ (x t ω - y) (g t ω)
        ≤ ‖x 1 ω - y‖ ^ 2 - ‖x (m+1) ω - y‖ ^ 2 + m * (η ^ 2 * G ^ 2) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_Icc_succ_top (by omega), mul_add]
        have := step (m+1) (by omega)
        push_cast
        linarith
    have h := tele n
    have h1 := (hrun ω).1
    simp only at h1
    rw [h1, zero_sub, norm_neg] at h
    have hy2 : ‖y‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (hnormS y hy) 2
    have hid : 2 * η * (R * G * Real.sqrt n) = R ^ 2 + n * (η ^ 2 * G ^ 2) := by
      rw [hη]
      have hs : Real.sqrt n ^ 2 = n := Real.sq_sqrt (by positivity)
      field_simp
      rw [hs]
      ring
    have key : 2 * η * ∑ t ∈ Finset.Icc 1 n, inner ℝ (x t ω - y) (g t ω)
        ≤ 2 * η * (R * G * Real.sqrt n) := by
      nlinarith [sq_nonneg ‖x (n+1) ω - y‖]
    exact le_of_mul_le_mul_left key (by positivity)
  have hm : ∀ t, MeasurableSpace.comap (x t) inferInstance ≤ (inferInstance : MeasurableSpace Ω) :=
    fun t => (hxm t).comap_le
  have hgint : ∀ t, Integrable (g t) P := fun t =>
    Integrable.of_bound (hgm t).aestronglyMeasurable G (ae_of_all _ (hgG t))
  have hexp : ∀ y ∈ S, ∀ t, 1 ≤ t →
      Integrable (fun ω => inner ℝ (x t ω - y) (g t ω)) P ∧
      Integrable (fun ω => inner ℝ (x t ω - y) (gc t (x t ω))) P ∧
      ∫ ω, inner ℝ (x t ω - y) (gc t (x t ω)) ∂P = ∫ ω, inner ℝ (x t ω - y) (g t ω) ∂P := by
    intro y hy t ht
    have hfm : StronglyMeasurable[MeasurableSpace.comap (x t) inferInstance]
        (fun ω => x t ω - y) :=
      ((comap_measurable (x t)).sub_const y).stronglyMeasurable
    have hfg : Integrable (fun ω => innerSL ℝ (x t ω - y) (g t ω)) P := by
      refine Integrable.of_bound ?_ (2 * R * G) (ae_of_all _ fun ω => ?_)
      · simp only [innerSL_apply_apply]
        exact (((hxm t).sub_const y).inner (hgm t)).aestronglyMeasurable
      · simp only [innerSL_apply_apply]
        have hx' := hnormS _ (hxS ω t ht)
        have hy' := hnormS y hy
        calc ‖inner ℝ (x t ω - y) (g t ω)‖ ≤ ‖x t ω - y‖ * ‖g t ω‖ := by
              rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _
          _ ≤ (2 * R) * G := mul_le_mul (by linarith [norm_sub_le (x t ω) y]) (hgG t ω)
              (norm_nonneg _) (by linarith)
          _ = 2 * R * G := by ring
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hfm hfg (hgint t)
    have hae : (fun ω => inner ℝ (x t ω - y) (gc t (x t ω))) =ᵐ[P]
        P[fun ω => innerSL ℝ (x t ω - y) (g t ω) | MeasurableSpace.comap (x t) inferInstance] := by
      filter_upwards [hpull, hunb t ht] with ω h1 h2
      rw [h1, innerSL_apply_apply, h2]
    simp only [innerSL_apply_apply] at hfg hae
    refine ⟨hfg, integrable_condExp.congr hae.symm, ?_⟩
    rw [integral_congr_ae hae, integral_condExp (hm t)]
  have hScomp : IsCompact S :=
    Metric.isCompact_of_isClosed_isBounded hSclosed (Metric.isBounded_closedBall.subset hSR)
  have hcint : ∀ t, 1 ≤ t → Integrable (fun ω => c t (x t ω)) P := by
    intro t ht
    have hcont : ContinuousOn (c t) S := fun z hz =>
      (hcgrad t z hz).differentiableAt.continuousAt.continuousWithinAt
    obtain ⟨C, hC⟩ := hScomp.exists_bound_of_continuousOn hcont
    have hmeas : Measurable (fun ω => c t (x t ω)) := by
      have : (fun ω => c t (x t ω)) = S.domRestrict (c t) ∘ (fun ω => (⟨x t ω, hxS ω t ht⟩ : S)) :=
        rfl
      rw [this]
      exact hcont.domRestrict.measurable.comp (hxm t).subtype_mk
    exact Integrable.of_bound hmeas.aestronglyMeasurable C (ae_of_all _ fun ω => hC _ (hxS ω t ht))
  unfold RegretBandits.Nonlinear.pseudoRegret
  have : Nonempty S := ⟨⟨0, h0S⟩⟩
  have hfin : ∀ y ∈ S, ∫ ω, ∑ t ∈ Finset.Icc 1 n, c t (x t ω) ∂P - R * G * Real.sqrt n
      ≤ ∑ t ∈ Finset.Icc 1 n, c t y := by
    intro y hy
    have hE : ∫ ω, ∑ t ∈ Finset.Icc 1 n, c t (x t ω) ∂P
        ≤ ∑ t ∈ Finset.Icc 1 n, c t y
          + ∫ ω, ∑ t ∈ Finset.Icc 1 n, inner ℝ (x t ω - y) (g t ω) ∂P := by
      rw [integral_finsetSum _ (fun t ht => hcint t (Finset.mem_Icc.1 ht).1),
        integral_finsetSum _ (fun t ht => (hexp y hy t (Finset.mem_Icc.1 ht).1).1),
        ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun t ht => ?_
      have ht1 := (Finset.mem_Icc.1 ht).1
      obtain ⟨_, hI, hEq⟩ := hexp y hy t ht1
      calc ∫ ω, c t (x t ω) ∂P
          ≤ ∫ ω, (c t y + inner ℝ (x t ω - y) (gc t (x t ω))) ∂P :=
            integral_mono (hcint t ht1) ((integrable_const _).add hI) fun ω => by
              have := bgd_grad_ineq (hcconv t) (hxS ω t ht1) hy (hcgrad t _ (hxS ω t ht1))
              linarith
        _ = c t y + ∫ ω, inner ℝ (x t ω - y) (gc t (x t ω)) ∂P := by
            rw [integral_add (integrable_const _) hI]; simp
        _ = c t y + ∫ ω, inner ℝ (x t ω - y) (g t ω) ∂P := by rw [hEq]
    have hH : ∫ ω, ∑ t ∈ Finset.Icc 1 n, inner ℝ (x t ω - y) (g t ω) ∂P
        ≤ R * G * Real.sqrt n := by
      have hint : Integrable (fun ω => ∑ t ∈ Finset.Icc 1 n, inner ℝ (x t ω - y) (g t ω)) P :=
        integrable_finsetSum _ (fun t ht => (hexp y hy t (Finset.mem_Icc.1 ht).1).1)
      calc _ ≤ ∫ _ω, R * G * Real.sqrt n ∂P :=
            integral_mono hint (integrable_const _) fun ω => hdet ω y hy
        _ = R * G * Real.sqrt n := by simp
    linarith
  have := le_ciInf fun (y : S) => hfin y.1 y.2
  linarith
