-- Prove2me | solution 1 for OTSensitivity.MaxFun.Supplement.lsc_convex
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:12:25.391272+00:00
-- url     : https://prove2.me/submissions/3092f020-da81-423d-8667-4f26c2c5b07c

import Mathlib
import Definitions.hex_75.hex_a7.Def_RWPI_SqrtLasso_transportCost
import Definitions.hex_99.hex_d2.Def_OTSensitivity_MaxFun_Setting
import Definitions.hex_7c.hex_40.Def_OTSensitivity_MaxFun_Supplement_Entropic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

open OTSensitivity
open OTSensitivity.MaxFun
open OTSensitivity.MaxFun.Supplement

/-- Proof of Theorem 11, p. 37: `K_ε(ν, ·)` is lower semicontinuous under weak convergence of
probability measures (tested against every bounded continuous `φ`) and convex,
`K_ε(ν, (1 − t)ν₁ + tν₂) ≤ (1 − t)K_ε(ν, ν₁) + tK_ε(ν, ν₂)` for `t ∈ [0, 1]`, for every `ε ≥ 0`. -/
theorem solution {𝒴 : Type*} [TopologicalSpace 𝒴] [PolishSpace 𝒴] [MeasurableSpace 𝒴]
    [BorelSpace 𝒴] (k : 𝒴 → 𝒴 → ℝ≥0∞) (hk : OTSensitivity.MaxFun.IsCost k) (ε : ℝ≥0)
    (ν : Measure 𝒴) [IsProbabilityMeasure ν] :
    (∀ (νs : ℕ → Measure 𝒴) (ν' : Measure 𝒴), (∀ n, IsProbabilityMeasure (νs n)) →
        IsProbabilityMeasure ν' →
        (∀ φ : 𝒴 →ᵇ ℝ, Tendsto (fun n => ∫ y, φ y ∂(νs n)) atTop (𝓝 (∫ y, φ y ∂ν'))) →
        entropicTransportCost k ε ν ν' ≤ liminf (fun n => entropicTransportCost k ε ν (νs n)) atTop) ∧
      (∀ (ν₁ ν₂ : Measure 𝒴), IsProbabilityMeasure ν₁ → IsProbabilityMeasure ν₂ →
        ∀ t ∈ Set.Icc (0 : ℝ) 1,
          entropicTransportCost k ε ν (ENNReal.ofReal (1 - t) • ν₁ + ENNReal.ofReal t • ν₂) ≤
            ENNReal.ofReal (1 - t) * entropicTransportCost k ε ν ν₁ +
              ENNReal.ofReal t * entropicTransportCost k ε ν ν₂) := by
                have fenchel : ∀ x p : ℝ, 0 ≤ x → x * p - (Real.exp p - 1) ≤ InformationTheory.klFun x := by
                  intro x p hx
                  rw [InformationTheory.klFun_apply]
                  rcases hx.eq_or_lt with h | h
                  · rw [← h]; have := Real.exp_pos p; simp; linarith
                  · have h1 : Real.exp p = x * Real.exp (p - Real.log x) := by
                      rw [Real.exp_sub, Real.exp_log h]; field_simp
                    have h2 := Real.add_one_le_exp (p - Real.log x)
                    have h3 := mul_le_mul_of_nonneg_left h2 hx
                    rw [h1]; nlinarith

                have upper
                   : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (φ : (𝒴 × 𝒴) →ᵇ ℝ),
                   ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) ≤ InformationTheory.klDiv μ ν := by
                  intro μ ν _ _ φ
                  by_cases hac : μ ≪ ν
                  swap
                  · rw [InformationTheory.klDiv_of_not_ac hac]; exact le_top
                  by_cases hint : Integrable (llr μ ν) μ
                  swap
                  · rw [InformationTheory.klDiv_of_not_integrable hint]; exact le_top
                  have hk := (InformationTheory.integrable_klFun_rnDeriv_iff hac).2 hint
                  rw [InformationTheory.klDiv_eq_integral_klFun, if_pos ⟨hac, hint⟩]
                  apply ENNReal.ofReal_le_ofReal
                  have hφ : Integrable (fun z => φ z) μ := φ.integrable μ
                  have hexp : Integrable (fun z => Real.exp (φ z) - 1) ν := by
                    refine Integrable.of_bound (C := Real.exp ‖φ‖ + 1) (by fun_prop) (ae_of_all _ fun z => ?_)
                    have h1 : φ z ≤ ‖φ‖ := (le_abs_self _).trans (φ.norm_coe_le_norm z)
                    have h2 := Real.exp_le_exp.2 h1
                    have h3 := Real.exp_pos (φ z)
                    rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos ‖φ‖]
                  have hmul : Integrable (fun z => (μ.rnDeriv ν z).toReal * φ z) ν := by
                    have := (integrable_rnDeriv_smul_iff (E := ℝ) (f := fun z => φ z) hac).2 hφ
                    simpa [smul_eq_mul] using this
                  have he : ∫ z, φ z ∂μ = ∫ z, (μ.rnDeriv ν z).toReal * φ z ∂ν := by
                    have := integral_rnDeriv_smul (f := fun z => φ z) hac
                    simpa [smul_eq_mul] using this.symm
                  rw [he, ← integral_sub hmul hexp]
                  exact integral_mono (hmul.sub hexp) hk fun z => fenchel _ _ ENNReal.toReal_nonneg

                have approx
                   : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : ℝ≥0∞),
                   (∀ φ : (𝒴 × 𝒴) →ᵇ ℝ, ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) ≤ S) →
                   ∀ (f : (𝒴 × 𝒴) → ℝ) (C : ℝ), 0 ≤ C → Measurable f → (∀ z, |f z| ≤ C) →
                   ENNReal.ofReal (∫ z, f z ∂μ - ∫ z, (Real.exp (f z) - 1) ∂ν) ≤ S := by
                  intro μ ν _ _ S hS f C hC hf hfC
                  let _ := TopologicalSpace.upgradeIsCompletelyMetrizable (𝒴 × 𝒴)
                  have key : ∀ ε : ℝ, 0 < ε → ∃ g : (𝒴 × 𝒴) →ᵇ ℝ,
                      ∫ z, f z ∂μ - ∫ z, (Real.exp (f z) - 1) ∂ν ≤
                      (∫ z, g z ∂μ - ∫ z, (Real.exp (g z) - 1) ∂ν) + (1 + Real.exp C) * ε := by
                    intro ε hε
                    have hfi : Integrable f (μ + ν) :=
                      Integrable.of_bound (C := C) hf.aestronglyMeasurable (ae_of_all _ hfC)
                    obtain ⟨g0, hg0, hg0i⟩ := hfi.exists_boundedContinuous_integral_sub_le hε
                    let g : (𝒴 × 𝒴) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
                      (fun z => max (-C) (min C (g0 z))) (by fun_prop) C (by
                        intro z
                        rw [Real.norm_eq_abs, abs_le]
                        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩)
                    have hgz : ∀ z, g z = max (-C) (min C (g0 z)) := fun z => rfl
                    have hgC : ∀ z, |g z| ≤ C := by
                        intro z
                        rw [hgz, abs_le]
                        exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
                    have hfg : ∀ z, |f z - g z| ≤ |f z - g0 z| := by
                      intro z
                      have hh := abs_le.1 (hfC z)
                      have h2 : f z = max (-C) (min C (f z)) := by rw [min_eq_right hh.2, max_eq_right hh.1]
                      rw [hgz]
                      conv_lhs => rw [h2]
                      exact (abs_max_sub_max_le_max _ _ _ _).trans (by
                        simp only [sub_self, abs_zero]
                        refine max_le (abs_nonneg _) ((abs_min_sub_min_le_max _ _ _ _).trans ?_)
                        simp)
                    have hexpC : ∀ a b : ℝ, |a| ≤ C → |b| ≤ C → Real.exp b - Real.exp a ≤ Real.exp C * |a - b| := by
                      intro a b ha hb
                      have h1 := Real.add_one_le_exp (a - b)
                      have h2 : Real.exp a = Real.exp b * Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
                      have h3 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos b).le
                      have h4 : Real.exp b ≤ Real.exp C := Real.exp_le_exp.2 ((le_abs_self _).trans hb)
                      have h5 : b - a ≤ |a - b| := by rw [abs_sub_comm]; exact le_abs_self _
                      have h6 := mul_le_mul_of_nonneg_left h5 (Real.exp_pos b).le
                      have h7 := mul_le_mul_of_nonneg_right h4 (abs_nonneg (a-b))
                      nlinarith
                    have hd : Integrable (fun z => |f z - g z|) (μ + ν) := (hfi.sub (g.integrable _)).abs
                    have hdle : ∫ z, |f z - g z| ∂(μ+ν) ≤ ε := by
                      refine le_trans ?_ hg0
                      exact integral_mono hd (hfi.sub hg0i).norm hfg
                    have hdμ : Integrable (fun z => |f z - g z|) μ := hd.left_of_add_measure
                    have hdν : Integrable (fun z => |f z - g z|) ν := hd.right_of_add_measure
                    rw [integral_add_measure hdμ hdν] at hdle
                    have p1 : 0 ≤ ∫ z, |f z - g z| ∂μ := integral_nonneg fun _ => abs_nonneg _
                    have p2 : 0 ≤ ∫ z, |f z - g z| ∂ν := integral_nonneg fun _ => abs_nonneg _
                    have hei : ∀ h : (𝒴 × 𝒴) → ℝ, Measurable h → (∀ z, |h z| ≤ C) → Integrable (fun z => Real.exp (h z) - 1) ν := by
                      intro h hm hb
                      refine Integrable.of_bound (C := Real.exp C + 1)
                        (Measurable.aestronglyMeasurable (by fun_prop)) (ae_of_all _ fun z => ?_)
                      have h1 : h z ≤ C := (le_abs_self _).trans (hb z)
                      have h2 := Real.exp_le_exp.2 h1
                      have h3 := Real.exp_pos (h z)
                      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos C]
                    have q1 : ∫ z, f z ∂μ - ∫ z, g z ∂μ ≤ ∫ z, |f z - g z| ∂μ := by
                      rw [← integral_sub hfi.left_of_add_measure (g.integrable _)]
                      exact integral_mono (hfi.left_of_add_measure.sub (g.integrable _)) hdμ fun z => le_abs_self _
                    have hgm : Measurable (fun z => g z) := g.continuous.measurable
                    have q2 : ∫ z, (Real.exp (g z) - 1) ∂ν - ∫ z, (Real.exp (f z) - 1) ∂ν ≤
                        Real.exp C * ∫ z, |f z - g z| ∂ν := by
                      rw [← integral_sub (hei _ hgm hgC) (hei _ hf hfC), ← integral_const_mul]
                      refine integral_mono ((hei _ hgm hgC).sub (hei _ hf hfC)) (hdν.const_mul _) fun z => ?_
                      have := hexpC _ _ (hfC z) (hgC z)
                      simp only
                      linarith
                    refine ⟨g, ?_⟩
                    have := Real.exp_pos C
                    nlinarith
                  refine ENNReal.le_of_forall_pos_le_add ?_
                  intro δ hδ _
                  have hD : 0 < 1 + Real.exp C := by positivity
                  obtain ⟨g, hg⟩ := key (δ / (1 + Real.exp C)) (by positivity)
                  rw [mul_div_cancel₀ _ hD.ne'] at hg
                  refine (ENNReal.ofReal_le_ofReal hg).trans (ENNReal.ofReal_add_le.trans ?_)
                  rw [ENNReal.ofReal_coe_nnreal]
                  gcongr
                  exact hS g

                have lower
                   : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν] (S : ℝ≥0∞),
                   (∀ φ : (𝒴 × 𝒴) →ᵇ ℝ, ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) ≤ S) →
                   InformationTheory.klDiv μ ν ≤ S := by
                  intro μ ν _ _ S hS
                  have H := approx μ ν S hS
                  by_cases hac : μ ≪ ν
                  swap
                  · have : ∃ A, MeasurableSet A ∧ ν A = 0 ∧ μ A ≠ 0 := by
                      by_contra hcon
                      push Not at hcon
                      exact hac (Measure.AbsolutelyContinuous.mk fun s hs h => hcon s hs h)
                    obtain ⟨A, hA, hν, hμ⟩ := this
                    have hpos : 0 < μ.real A := ENNReal.toReal_pos hμ (measure_ne_top _ _)
                    have hb : ∀ n : ℕ, ENNReal.ofReal (n * μ.real A) ≤ S := by
                      intro n
                      have := H (A.indicator fun _ => (n : ℝ)) n (by positivity) (measurable_const.indicator hA) (by
                        intro z
                        by_cases hz : z ∈ A <;> simp [hz])
                      rw [integral_indicator_const _ hA] at this
                      have h0 : ∫ z, (Real.exp (A.indicator (fun _ => (n : ℝ)) z) - 1) ∂ν = 0 := by
                        rw [integral_eq_zero_of_ae]
                        have : ∀ᵐ z ∂ν, z ∉ A := measure_eq_zero_iff_ae_notMem.1 hν
                        filter_upwards [this] with z hz
                        simp [hz]
                      rw [h0, sub_zero, smul_eq_mul, mul_comm] at this
                      exact this
                    have : S = ⊤ := by
                      by_contra hne
                      obtain ⟨n, hn⟩ := exists_nat_gt (S.toReal / μ.real A)
                      have h1 := hb n
                      rw [ENNReal.ofReal_le_iff_le_toReal hne] at h1
                      rw [div_lt_iff₀ hpos] at hn
                      linarith
                    rw [this]; exact le_top
                  · rw [InformationTheory.klDiv_eq_lintegral_klFun_of_ac hac]
                    set F : (𝒴 × 𝒴) → ℝ := fun z => (μ.rnDeriv ν z).toReal with hF
                    have hFm : Measurable F := by fun_prop
                    have hF0 : ∀ z, 0 ≤ F z := fun z => ENNReal.toReal_nonneg
                    have hFi : Integrable F ν := Measure.integrable_toReal_rnDeriv
                    let u : ℕ → ℝ → ℝ := fun n x => max (1 / ((n:ℝ) + 1)) (min ((n:ℝ) + 1) x)
                    have hn1 : ∀ n : ℕ, (1 : ℝ) ≤ (n : ℝ) + 1 := fun n => by
                      have : (0:ℝ) ≤ n := Nat.cast_nonneg n
                      linarith
                    have hn2 : ∀ n : ℕ, 1 / ((n:ℝ) + 1) ≤ 1 := fun n => by
                      rw [div_le_one (by linarith [hn1 n])]; exact hn1 n
                    have hn3 : ∀ n : ℕ, 0 < 1 / ((n:ℝ) + 1) := fun n => by
                      have := hn1 n
                      positivity
                    have hu1 : ∀ (n:ℕ) (x:ℝ), 1 / ((n:ℝ) + 1) ≤ u n x := fun (n:ℕ) (x:ℝ) => le_max_left _ _
                    have hu2 : ∀ (n:ℕ) (x:ℝ), u n x ≤ (n:ℝ) + 1 := fun n x => max_le ((hn2 n).trans (hn1 n)) (min_le_left _ _)
                    have hu0 : ∀ (n:ℕ) (x:ℝ), 0 < u n x := fun n x => (hn3 n).trans_le (hu1 n x)
                    have hum : ∀ n, Measurable (u n) := fun n => by fun_prop
                    let G : ℕ → ℝ → ℝ := fun n x => x * Real.log (u n x) - (u n x - 1)
                    have hG0 : ∀ (n:ℕ) (x:ℝ), 0 ≤ x → 0 ≤ G n x := by
                      intro n x hx
                      have h1 := InformationTheory.klFun_nonneg (hu0 n x).le
                      rw [InformationTheory.klFun_apply] at h1
                      have h2 : 0 ≤ (x - u n x) * Real.log (u n x) := by
                        rcases lt_trichotomy x (u n x) with h | h | h
                        · have : u n x ≤ 1 := by
                            by_contra hc
                            push Not at hc
                            have h3 : u n x ≤ x := by
                              have h4 : u n x = min ((n:ℝ)+1) x := by
                                rcases max_choice (1 / ((n:ℝ) + 1)) (min ((n:ℝ) + 1) x) with h | h
                                · exfalso
                                  have : u n x = 1 / ((n:ℝ)+1) := h
                                  linarith [hn2 n]
                                · exact h
                              rw [h4]; exact min_le_right _ _
                            linarith
                          have := Real.log_nonpos (hu0 n x).le this
                          nlinarith
                        · rw [← h]; simp
                        · have : 1 ≤ u n x := by
                            by_contra hc
                            push Not at hc
                            have h3 : min ((n:ℝ)+1) x ≤ u n x := le_max_right _ _
                            rcases min_choice ((n:ℝ)+1) x with h' | h'
                            · rw [h'] at h3; linarith [hn1 n]
                            · rw [h'] at h3; linarith
                          have := Real.log_nonneg this
                          nlinarith
                      show 0 ≤ x * Real.log (u n x) - (u n x - 1)
                      nlinarith
                    have hGt : ∀ x, 0 ≤ x → Tendsto (fun n => G n x) atTop (𝓝 (InformationTheory.klFun x)) := by
                      intro x hx
                      rcases hx.eq_or_lt with h | h
                      · have : ∀ n, G n x = 1 - 1 / ((n:ℝ) + 1) := by
                          intro n
                          have h1 : u n x = 1 / ((n:ℝ) + 1) := by
                            show max _ _ = _
                            rw [← h, min_eq_right (by linarith [hn1 n]), max_eq_left (hn3 n).le]
                          show x * Real.log (u n x) - (u n x - 1) = _
                          rw [h1, ← h]; ring
                        simp_rw [this]
                        rw [← h, InformationTheory.klFun_zero]
                        simpa using (tendsto_const_nhds (x := (1:ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat
                      · apply tendsto_const_nhds.congr'
                        have e1 : ∀ᶠ n : ℕ in atTop, 1 / ((n:ℝ) + 1) < x :=
                          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const h
                        have e2 : ∀ᶠ n : ℕ in atTop, x < (n:ℝ) := tendsto_natCast_atTop_atTop.eventually_gt_atTop x
                        filter_upwards [e1, e2] with n h1 h2
                        have h3 : u n x = x := by
                          show max _ _ = _
                          rw [min_eq_right (by linarith), max_eq_right h1.le]
                        show _ = x * Real.log (u n x) - (u n x - 1)
                        rw [h3, InformationTheory.klFun_apply]; ring
                    have hGm : ∀ n, Measurable (G n) := fun n =>
                      (measurable_id.mul (Real.measurable_log.comp (hum n))).sub ((hum n).sub_const 1)
                    have hlim : ∀ z, ENNReal.ofReal (InformationTheory.klFun (F z)) =
                        liminf (fun n => ENNReal.ofReal (G n (F z))) atTop := by
                      intro z
                      exact ((ENNReal.continuous_ofReal.tendsto _).comp (hGt _ (hF0 z))).liminf_eq.symm
                    calc ∫⁻ z, ENNReal.ofReal (InformationTheory.klFun (F z)) ∂ν
                        = ∫⁻ z, liminf (fun n => ENNReal.ofReal (G n (F z))) atTop ∂ν := by simp_rw [hlim]
                      _ ≤ liminf (fun n => ∫⁻ z, ENNReal.ofReal (G n (F z)) ∂ν) atTop :=
                          lintegral_liminf_le fun n => ENNReal.measurable_ofReal.comp ((hGm n).comp hFm)
                      _ ≤ S := by
                        refine liminf_le_of_le (by isBoundedDefault) ?_
                        intro b hb
                        obtain ⟨n, hn⟩ := hb.exists
                        refine hn.trans ?_
                        have hlogb : ∀ z, |Real.log (u n (F z))| ≤ Real.log ((n:ℝ) + 1) := by
                          intro z
                          rw [abs_le]
                          constructor
                          · rw [← Real.log_inv, ← one_div]
                            exact Real.log_le_log (hn3 n) (hu1 _ _)
                          · exact Real.log_le_log (hu0 _ _) (hu2 _ _)
                        have hm : Measurable (fun z => Real.log (u n (F z))) :=
                          Real.measurable_log.comp ((hum n).comp hFm)
                        have h1 := H (fun z => Real.log (u n (F z))) (Real.log ((n:ℝ)+1))
                          (Real.log_nonneg (hn1 n)) hm hlogb
                        have hli : Integrable (fun z => Real.log (u n (F z))) μ :=
                          Integrable.of_bound (C := Real.log ((n:ℝ) + 1)) hm.aestronglyMeasurable (ae_of_all _ hlogb)
                        have hmul : Integrable (fun z => F z * Real.log (u n (F z))) ν := by
                          have := (integrable_rnDeriv_smul_iff (E := ℝ) (f := fun z => Real.log (u n (F z))) hac).2 hli
                          simpa [smul_eq_mul] using this
                        have he : ∫ z, Real.log (u n (F z)) ∂μ = ∫ z, F z * Real.log (u n (F z)) ∂ν := by
                          have := integral_rnDeriv_smul (f := fun z => Real.log (u n (F z))) hac
                          simpa [smul_eq_mul] using this.symm
                        have hui : Integrable (fun z => u n (F z) - 1) ν := by
                          refine Integrable.of_bound (C := (n:ℝ) + 2)
                            (((hum n).comp hFm).sub_const 1).aestronglyMeasurable (ae_of_all _ fun z => ?_)
                          rw [Real.norm_eq_abs, abs_le]
                          have := hu0 n (F z)
                          have := hu2 n (F z)
                          have := hn1 n
                          constructor <;> linarith
                        simp only [Real.exp_log (hu0 _ _)] at h1
                        rw [he, ← integral_sub hmul hui] at h1
                        have h2 := ofReal_integral_eq_lintegral_ofReal (hmul.sub hui) (ae_of_all _ fun z => hG0 n _ (hF0 z))
                        exact h2.symm.le.trans h1
                have dual : ∀ (μ ν : Measure (𝒴 × 𝒴)) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
                    InformationTheory.klDiv μ ν = ⨆ φ : (𝒴 × 𝒴) →ᵇ ℝ,
                      ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν) := by
                  intro μ ν _ _
                  apply le_antisymm
                  · exact lower μ ν _ fun φ => le_iSup (fun φ : (𝒴 × 𝒴) →ᵇ ℝ =>
                      ENNReal.ofReal (∫ z, φ z ∂μ - ∫ z, (Real.exp (φ z) - 1) ∂ν)) φ
                  · exact iSup_le fun φ => upper μ ν φ
                have hkm : Measurable (fun w : 𝒴 × 𝒴 => k w.1 w.2) := hk.1.measurable
                constructor
                · intro νs ν' hνs hν' hconv
                  apply le_of_forall_gt_imp_ge_of_dense
                  intro a ha
                  have hfreq : ∃ᶠ n in atTop, entropicTransportCost k ε ν (νs n) < a :=
                    frequently_lt_of_liminf_lt (by isBoundedDefault) ha
                  let S : Set ℕ := {n | entropicTransportCost k ε ν (νs n) < a}
                  let P : Measure 𝒴 → Measure (𝒴 × 𝒴) → Prop := fun ρ π =>
                    IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = ρ
                  have hex : ∀ n, ∃ π : ProbabilityMeasure (𝒴 × 𝒴), P (νs n) π ∧ (n ∈ S →
                      (∫⁻ w, k w.1 w.2 ∂(π : Measure (𝒴 × 𝒴))) + (ε : ℝ≥0∞) *
                        InformationTheory.klDiv (π : Measure (𝒴 × 𝒴)) (ν.prod (νs n)) < a) := by
                    intro n
                    have := hνs n
                    by_cases hn : n ∈ S
                    · have hn' : entropicTransportCost k ε ν (νs n) < a := hn
                      unfold entropicTransportCost at hn'
                      simp only [iInf_lt_iff] at hn'
                      obtain ⟨π, hπ, hlt⟩ := hn'
                      exact ⟨⟨π, hπ.1⟩, hπ, fun _ => hlt⟩
                    · exact ⟨⟨ν.prod (νs n), inferInstance⟩,
                        ⟨ProbabilityMeasure.instIsProbabilityMeasureToMeasure _, by simp, by simp⟩,
                        fun h => absurd h hn⟩
                  choose π hπ hπa using hex
                  let F : Filter ℕ := atTop ⊓ 𝓟 S
                  have hF : F.NeBot := frequently_mem_iff_neBot.1 hfreq
                  let U : Ultrafilter ℕ := Ultrafilter.of F
                  have hUF : (U : Filter ℕ) ≤ F := Ultrafilter.of_le F
                  have hUtop : (U : Filter ℕ) ≤ atTop := hUF.trans inf_le_left
                  have hUS : ∀ᶠ n in (U : Filter ℕ), n ∈ S :=
                    (hUF.trans inf_le_right) (mem_principal_self S)
                  let N : ℕ → ProbabilityMeasure 𝒴 := fun n => ⟨νs n, hνs n⟩
                  let N' : ProbabilityMeasure 𝒴 := ⟨ν', hν'⟩
                  let V : ProbabilityMeasure 𝒴 := ⟨ν, inferInstance⟩
                  have hN : Tendsto N atTop (𝓝 N') :=
                    ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 hconv
                  -- tightness of marginals
                  have tight2 : IsTightMeasureSet {ρ : Measure 𝒴 | ∃ μ ∈ Set.range N, (μ : Measure 𝒴) = ρ} := by
                    let _ := TopologicalSpace.upgradeIsCompletelyMetrizable 𝒴
                    apply isTightMeasureSet_of_isCompact_closure
                    refine hN.isCompact_insert_range.closure_of_subset ?_
                    exact Set.subset_insert _ _
                  have tight : IsTightMeasureSet {ρ : Measure (𝒴 × 𝒴) | ∃ μ ∈ Set.range π, (μ : Measure (𝒴 × 𝒴)) = ρ} := by
                    apply IsTightMeasureSet.prodMk
                    · refine (isTightMeasureSet_singleton (μ := ν)).subset ?_
                      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
                      exact (hπ n).2.1
                    · refine tight2.subset ?_
                      rintro _ ⟨_, ⟨_, ⟨n, rfl⟩, rfl⟩, rfl⟩
                      exact ⟨N n, ⟨n, rfl⟩, (hπ n).2.2.symm⟩
                  have hcomp : IsCompact (closure (Set.range π)) := isCompact_closure_of_isTightMeasureSet tight
                  obtain ⟨Q, -, hQ⟩ := hcomp.ultrafilter_le_nhds (U.map π) (by
                    rw [le_principal_iff]
                    exact Filter.mem_map.2 (Filter.univ_mem' fun n => subset_closure ⟨n, rfl⟩))
                  have hQt : Tendsto π U (𝓝 Q) := hQ
                  have hNU : Tendsto N U (𝓝 N') := hN.mono_left hUtop
                  have m1 : (Q : Measure (𝒴 × 𝒴)).map Prod.fst = ν := by
                    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous π Q hQt continuous_fst
                    have h2 : (fun n => (π n).map continuous_fst.measurable.aemeasurable) = fun _ => V := by
                      funext n
                      exact Subtype.ext (hπ n).2.1
                    rw [h2] at h1
                    have h3 := tendsto_nhds_unique h1 tendsto_const_nhds
                    exact congrArg Subtype.val h3
                  have m2 : (Q : Measure (𝒴 × 𝒴)).map Prod.snd = ν' := by
                    have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous π Q hQt continuous_snd
                    have h2 : (fun n => (π n).map continuous_snd.measurable.aemeasurable) = N := by
                      funext n
                      exact Subtype.ext (hπ n).2.2
                    rw [h2] at h1
                    have h3 := tendsto_nhds_unique h1 hNU
                    exact congrArg Subtype.val h3
                  have hprod : Tendsto (fun n => V.prod (N n)) U (𝓝 (V.prod N')) :=
                    (ProbabilityMeasure.continuous_prod.tendsto (V, N')).comp
                      ((tendsto_const_nhds (x := V)).prodMk_nhds hNU)
                  have hQI := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hQt
                  have hPI := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hprod
                  -- truncated cost
                  let kM : ℕ → (𝒴 × 𝒴) →ᵇ ℝ≥0 := fun M => BoundedContinuousFunction.mkOfBound
                    ⟨fun w => (min (k w.1 w.2) (M : ℝ≥0∞)).toNNReal, by
                      refine continuous_iff_continuousAt.2 fun w => ?_
                      have hne : min (k w.1 w.2) (M : ℝ≥0∞) ≠ ⊤ :=
                        ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _)
                      exact (ENNReal.tendsto_toNNReal hne).comp
                        ((hk.1.min continuous_const).tendsto w)⟩ (M + M) (by
                      intro x y
                      have hb : ∀ w : 𝒴 × 𝒴, (min (k w.1 w.2) (M : ℝ≥0∞)).toNNReal ≤ (M : ℝ≥0) := fun w => by
                        have := ENNReal.toNNReal_mono (ENNReal.natCast_ne_top M) (min_le_right (k w.1 w.2) (M : ℝ≥0∞))
                        simpa using this
                      have hx := hb x
                      have hy := hb y
                      have hx' := NNReal.coe_le_coe.2 hx
                      have hy' := NNReal.coe_le_coe.2 hy
                      simp only [NNReal.coe_natCast] at hx' hy'
                      rw [NNReal.dist_eq, abs_le]
                      simp only [ContinuousMap.coe_mk]
                      constructor <;>
                        linarith [NNReal.coe_nonneg (min (k x.1 x.2) (M : ℝ≥0∞)).toNNReal,
                          NNReal.coe_nonneg (min (k y.1 y.2) (M : ℝ≥0∞)).toNNReal])
                  have hkM : ∀ M w, (kM M w : ℝ≥0∞) = min (k w.1 w.2) (M : ℝ≥0∞) := fun M w =>
                    ENNReal.coe_toNNReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top M) (min_le_right _ _))
                  have hkle : ∀ M, (∫⁻ w, kM M w ∂(Q : Measure (𝒴 × 𝒴))) + (ε : ℝ≥0∞) *
                      InformationTheory.klDiv (Q : Measure (𝒴 × 𝒴)) (ν.prod ν') ≤ a := by
                    intro M
                    rw [dual, ENNReal.mul_iSup, ENNReal.add_iSup]
                    refine iSup_le fun φ => ?_
                    have t1 : Tendsto (fun n => ∫⁻ w, kM M w ∂(π n : Measure (𝒴 × 𝒴))) U
                        (𝓝 (∫⁻ w, kM M w ∂(Q : Measure (𝒴 × 𝒴)))) :=
                      ((ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction (kM M)).tendsto Q).comp hQt
                    have t2 := hQI φ
                    let ψ : (𝒴 × 𝒴) →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
                      (fun z => Real.exp (φ z) - 1) (by fun_prop) (Real.exp ‖φ‖ + 1) (by
                        intro z
                        have h1 : φ z ≤ ‖φ‖ := (le_abs_self _).trans (φ.norm_coe_le_norm z)
                        have h2 := Real.exp_le_exp.2 h1
                        have h3 := Real.exp_pos (φ z)
                        rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos ‖φ‖])
                    have t3 := hPI ψ
                    have t4 : Tendsto (fun n => ENNReal.ofReal (∫ z, φ z ∂(π n : Measure (𝒴 × 𝒴)) -
                        ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod (νs n)))) U
                        (𝓝 (ENNReal.ofReal (∫ z, φ z ∂(Q : Measure (𝒴 × 𝒴)) -
                        ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν')))) :=
                      (ENNReal.continuous_ofReal.tendsto _).comp (t2.sub t3)
                    have t5 := t1.add (ENNReal.Tendsto.const_mul (a := (ε : ℝ≥0∞)) t4 (Or.inr ENNReal.coe_ne_top))
                    refine le_of_tendsto t5 ?_
                    filter_upwards [hUS] with n hn
                    refine le_trans ?_ (hπa n hn).le
                    have := hνs n
                    refine add_le_add (lintegral_mono fun w => ?_) (mul_le_mul_right (upper _ _ φ) _)
                    rw [hkM]; exact min_le_left _ _
                  have hsup : ∫⁻ w, k w.1 w.2 ∂(Q : Measure (𝒴 × 𝒴)) = ⨆ M, ∫⁻ w, kM M w ∂(Q : Measure (𝒴 × 𝒴)) := by
                    rw [← lintegral_iSup]
                    · congr 1
                      funext w
                      simp only [hkM]
                      rw [← inf_iSup_eq, ENNReal.iSup_natCast, inf_top_eq]
                    · intro M
                      exact (kM M).continuous.measurable.coe_nnreal_ennreal
                    · intro M M' hM w
                      simp only [hkM]
                      gcongr
                  unfold entropicTransportCost
                  refine (iInf₂_le (Q : Measure (𝒴 × 𝒴)) ⟨inferInstance, m1, m2⟩).trans ?_
                  rw [hsup, ENNReal.iSup_add]
                  exact iSup_le hkle
                · intro ν₁ ν₂ h1 h2 t ht
                  have ht0 : 0 ≤ t := ht.1
                  have ht1 : 0 ≤ 1 - t := by linarith [ht.2]
                  set p := ENNReal.ofReal (1 - t) with hp
                  set q := ENNReal.ofReal t with hq
                  have hpq : p + q = 1 := by
                    rw [hp, hq, ← ENNReal.ofReal_add ht1 ht0]; simp
                  have hpt : p ≠ ⊤ := ENNReal.ofReal_ne_top
                  have hqt : q ≠ ⊤ := ENNReal.ofReal_ne_top
                  have hkl : ∀ (π₁ π₂ : Measure (𝒴 × 𝒴)) [IsProbabilityMeasure π₁] [IsProbabilityMeasure π₂],
                      InformationTheory.klDiv (p • π₁ + q • π₂) (ν.prod (p • ν₁ + q • ν₂)) ≤
                        p * InformationTheory.klDiv π₁ (ν.prod ν₁) + q * InformationTheory.klDiv π₂ (ν.prod ν₂) := by
                    intro π₁ π₂ _ _
                    have hprod : ν.prod (p • ν₁ + q • ν₂) = p • ν.prod ν₁ + q • ν.prod ν₂ := by
                      rw [Measure.prod_add, Measure.prod_smul_right, Measure.prod_smul_right]
                    have i1 : IsFiniteMeasure (p • π₁) := Measure.smul_finite _ hpt
                    have i2 : IsFiniteMeasure (q • π₂) := Measure.smul_finite _ hqt
                    have i3 : IsFiniteMeasure (p • ν.prod ν₁) := Measure.smul_finite _ hpt
                    have i4 : IsFiniteMeasure (q • ν.prod ν₂) := Measure.smul_finite _ hqt
                    rw [hprod, dual]
                    refine iSup_le fun φ => ?_
                    have hexp : ∀ (ρ : Measure (𝒴 × 𝒴)) [IsFiniteMeasure ρ], Integrable (fun z => Real.exp (φ z) - 1) ρ := by
                      intro ρ _
                      refine Integrable.of_bound (C := Real.exp ‖φ‖ + 1) (by fun_prop) (ae_of_all _ fun z => ?_)
                      have h1 : φ z ≤ ‖φ‖ := (le_abs_self _).trans (φ.norm_coe_le_norm z)
                      have h2 := Real.exp_le_exp.2 h1
                      have h3 := Real.exp_pos (φ z)
                      rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith [Real.exp_pos ‖φ‖]
                    rw [integral_add_measure (φ.integrable _) (φ.integrable _),
                      integral_add_measure (hexp _) (hexp _)]
                    simp only [integral_smul_measure]
                    have hp' : p.toReal = 1 - t := ENNReal.toReal_ofReal ht1
                    have hq' : q.toReal = t := ENNReal.toReal_ofReal ht0
                    rw [hp', hq']
                    have e : ((1 - t) • ∫ z, φ z ∂π₁ + t • ∫ z, φ z ∂π₂) -
                        ((1 - t) • ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₁) + t • ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₂)) =
                        (1 - t) * (∫ z, φ z ∂π₁ - ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₁)) +
                        t * (∫ z, φ z ∂π₂ - ∫ z, (Real.exp (φ z) - 1) ∂(ν.prod ν₂)) := by
                      simp only [smul_eq_mul]; ring
                    rw [e]
                    refine ENNReal.ofReal_add_le.trans ?_
                    rw [ENNReal.ofReal_mul ht1, ENNReal.ofReal_mul ht0]
                    exact add_le_add (mul_le_mul_right (upper _ _ φ) _) (mul_le_mul_right (upper _ _ φ) _)
                  have hstep : ∀ (π₁ π₂ : Measure (𝒴 × 𝒴)),
                      (IsProbabilityMeasure π₁ ∧ π₁.map Prod.fst = ν ∧ π₁.map Prod.snd = ν₁) →
                      (IsProbabilityMeasure π₂ ∧ π₂.map Prod.fst = ν ∧ π₂.map Prod.snd = ν₂) →
                      entropicTransportCost k ε ν (p • ν₁ + q • ν₂) ≤
                        p * ((∫⁻ w, k w.1 w.2 ∂π₁) + (ε : ℝ≥0∞) * InformationTheory.klDiv π₁ (ν.prod ν₁)) +
                        q * ((∫⁻ w, k w.1 w.2 ∂π₂) + (ε : ℝ≥0∞) * InformationTheory.klDiv π₂ (ν.prod ν₂)) := by
                    rintro π₁ π₂ ⟨a1, b1, c1⟩ ⟨a2, b2, c2⟩
                    have g0 : IsProbabilityMeasure (p • π₁ + q • π₂) := ⟨by simp [hpq]⟩
                    have g1 : (p • π₁ + q • π₂).map Prod.fst = ν := by
                      rw [Measure.map_add _ _ measurable_fst, Measure.map_smul, Measure.map_smul, b1, b2,
                        ← add_smul, hpq, one_smul]
                    have g2 : (p • π₁ + q • π₂).map Prod.snd = p • ν₁ + q • ν₂ := by
                      rw [Measure.map_add _ _ measurable_snd, Measure.map_smul, Measure.map_smul, c1, c2]
                    unfold entropicTransportCost
                    refine (iInf₂_le (p • π₁ + q • π₂) ⟨g0, g1, g2⟩).trans ?_
                    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure]
                    refine (add_le_add_right (mul_le_mul_right (hkl π₁ π₂) _) _).trans (le_of_eq ?_)
                    simp only [smul_eq_mul]
                    ring
                  conv_rhs => unfold entropicTransportCost
                  have nE : ∀ ρ : Measure 𝒴, IsProbabilityMeasure ρ → Nonempty {π : Measure (𝒴 × 𝒴) //
                      IsProbabilityMeasure π ∧ π.map Prod.fst = ν ∧ π.map Prod.snd = ρ} := fun ρ _ =>
                    ⟨⟨ν.prod ρ, inferInstance, by simp, by simp⟩⟩
                  have n1 := nE ν₁ h1
                  have n2 := nE ν₂ h2
                  rw [iInf_subtype', iInf_subtype', ENNReal.mul_iInf (fun h => absurd h hpt),
                    ENNReal.mul_iInf (fun h => absurd h hqt)]
                  exact ENNReal.le_iInf_add_iInf fun a b => hstep a.1 b.1 a.2 b.2
