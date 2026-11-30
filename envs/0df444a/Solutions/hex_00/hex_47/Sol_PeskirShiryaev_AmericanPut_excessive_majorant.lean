-- Prove2me | solution 1 for PeskirShiryaev.AmericanPut.excessive_majorant
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T01:08:55.86508+00:00
-- url     : https://prove2.me/submissions/459f5d96-22e8-4a7a-93d7-bbd6d8588bad

import Theorems.hex_5a.hex_e3.Thm_PeskirShiryaev_AmericanPut_markov_shift
open MeasureTheory ProbabilityTheory PeskirShiryaev.AmericanPut
open scoped NNReal ENNReal

namespace SnellExc

variable {Ω : Type*} [MeasurableSpace Ω]

theorem B_joint (M : Model Ω) : Measurable (fun p : ℝ≥0 × Ω => M.B p.1 p.2) :=
  (stronglyMeasurable_uncurry_of_continuous_of_stronglyMeasurable
    (u := M.B) (fun ω => M.continuous ω) M.measurable).measurable

theorem stock_rand (M : Model Ω) (x : ℝ) {τ : Ω → ℝ≥0} (hτ : Measurable τ) :
    Measurable (fun ω => M.stock x (τ ω) ω) := by
  unfold Model.stock
  have h1 : Measurable (fun ω => M.B (τ ω) ω) :=
    (B_joint M).comp (hτ.prodMk measurable_id)
  fun_prop

theorem B_adapt (M : Model Ω) (s : ℝ≥0) : Measurable[M.filtration s] (M.B s) :=
  (Filtration.stronglyAdapted_natural (u := M.B) M.measurable s).measurable

theorem stock_adapt (M : Model Ω) (x : ℝ) (s : ℝ≥0) :
    Measurable[M.filtration s] (M.stock x s) := by
  have := B_adapt M s
  unfold Model.stock
  fun_prop

theorem stock_meas (M : Model Ω) (x : ℝ) (s : ℝ≥0) : Measurable (M.stock x s) :=
  (stock_adapt M x s).mono ((M.filtration).le s) le_rfl

theorem stock_zero_ae (M : Model Ω) (x : ℝ) : ∀ᵐ ω ∂M.P, M.stock x 0 ω = x := by
  filter_upwards [M.brownian.toIsPreBrownianReal.eval_zero_ae_eq_zero] with ω hω
  simp [Model.stock, hω]

theorem stock_pos (M : Model Ω) {x : ℝ} (hx : 0 < x) (s : ℝ≥0) (ω : Ω) : 0 < M.stock x s ω := by
  unfold Model.stock; positivity

theorem stock_add (M : Model Ω) (x : ℝ) (s δ : ℝ≥0) (ω : Ω) :
    M.stock x (s + δ) ω = M.stock x s ω *
      Real.exp (M.sigma * (M.B (s + δ) ω - M.B s ω) + (M.r - M.sigma ^ 2 / 2) * (δ : ℝ)) := by
  unfold Model.stock
  rw [mul_assoc, ← Real.exp_add]; push_cast; ring_nf

theorem tau_meas (M : Model Ω) {t : ℝ} {τ : Ω → ℝ≥0} (hτ : M.Admissible t τ) : Measurable τ := by
  apply measurable_of_Iic
  intro i
  have h := (M.filtration).le i _ (hτ.1 i)
  convert h using 1
  ext ω; simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_ofPred_eq]
  exact WithTop.coe_le_coe.symm

theorem payoff_le (M : Model Ω) {y : ℝ} (hy : 0 ≤ y) : M.payoff y ≤ M.K := by
  unfold Model.payoff; have := M.K_pos; exact max_le (by linarith) this.le

theorem payoff_nonneg (M : Model Ω) (y : ℝ) : 0 ≤ M.payoff y := le_max_right _ _


theorem step (M : Model Ω) (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ)
    (hFC : ∀ t x, |F t x| ≤ C)
    (hexc : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t →
      ∫ ω, Real.exp (-M.r * h) * F (t + h) (M.stock x h ω) ∂M.P ≤ F t x)
    (t x : ℝ) (ht : 0 ≤ t) (hx : 0 < x) (s δ : ℝ≥0) (hT : t + s + δ ≤ M.T)
    (A : Set Ω) (hA : MeasurableSet[M.filtration s] A) :
    ∫ ω in A, Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) * F (t + ((s + δ : ℝ≥0) : ℝ))
        (M.stock x (s + δ) ω) ∂M.P ≤
      ∫ ω in A, Real.exp (-M.r * (s : ℝ)) * F (t + s) (M.stock x s ω) ∂M.P := by
  have hC : 0 ≤ C := le_trans (abs_nonneg _) (hFC 0 0)
  set Φ : ℝ × (ℝ≥0 → ℝ) → ℝ := fun p => Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) *
    F (t + ((s + δ : ℝ≥0) : ℝ)) (p.1 * Real.exp (M.sigma * p.2 δ + (M.r - M.sigma ^ 2 / 2) * (δ : ℝ)))
    with hΦdef
  have hΦm : Measurable Φ := by
    have : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) =>
        p.1 * Real.exp (M.sigma * p.2 δ + (M.r - M.sigma ^ 2 / 2) * (δ : ℝ))) := by
      have : Measurable (fun p : ℝ × (ℝ≥0 → ℝ) => p.2 δ) := (measurable_pi_apply δ).comp measurable_snd
      fun_prop
    exact measurable_const.mul ((hFm _).comp this)
  have hΦC : ∀ p, |Φ p| ≤ C := by
    intro p
    rw [hΦdef, abs_mul, Real.abs_exp]
    have h1 : Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ ((s + δ : ℝ≥0) : ℝ) := by positivity
      nlinarith
    calc _ ≤ 1 * |F (t + ((s + δ : ℝ≥0) : ℝ)) _| := by gcongr
      _ ≤ C := by rw [one_mul]; exact hFC _ _
  have hL : ∀ ω, Real.exp (-M.r * ((s + δ : ℝ≥0) : ℝ)) * F (t + ((s + δ : ℝ≥0) : ℝ))
        (M.stock x (s + δ) ω) = Φ (M.stock x s ω, fun u => M.B (s + u) ω - M.B s ω) := by
    intro ω; rw [hΦdef, stock_add]
  simp_rw [hL]
  rw [markov_shift M s Φ hΦm C hΦC (M.stock x s) (stock_adapt M x s) A hA]
  have hin : ∀ y, 0 < y → ∫ ω', Φ (y, fun u => M.B u ω') ∂M.P ≤
      Real.exp (-M.r * (s : ℝ)) * F (t + s) y := by
    intro y hy
    have hts : t + (s : ℝ) ∈ Set.Icc 0 M.T := ⟨by positivity, by
      have : (0:ℝ) ≤ δ := δ.2; linarith⟩
    have := hexc (t + s) hts y hy δ (by linarith)
    have heq : ∀ ω', Φ (y, fun u => M.B u ω') = Real.exp (-M.r * (s : ℝ)) *
        (Real.exp (-M.r * (δ : ℝ)) * F (t + s + δ) (M.stock y δ ω')) := by
      intro ω'
      rw [hΦdef]; simp only [Model.stock]
      rw [← mul_assoc, ← Real.exp_add]; push_cast; ring_nf
    simp_rw [heq]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left this (Real.exp_pos _).le
  have hPf : IsProbabilityMeasure M.P := M.probability
  apply setIntegral_mono_on
  · apply Integrable.integrableOn
    refine Integrable.of_bound (C := C) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · have : StronglyMeasurable (fun p : Ω × Ω => Φ (M.stock x s p.1, fun u => M.B u p.2)) := by
        apply Measurable.stronglyMeasurable
        apply hΦm.comp
        refine Measurable.prodMk ((stock_meas M x s).comp measurable_fst) ?_
        exact measurable_pi_lambda _ (fun u => (M.measurable u).measurable.comp measurable_snd)
      exact (this.integral_prod_right' (ν := M.P)).aestronglyMeasurable
    · rw [Real.norm_eq_abs]
      calc _ ≤ ∫ ω', |Φ (M.stock x s ω, fun u => M.B u ω')| ∂M.P := abs_integral_le_integral_abs
        _ ≤ ∫ ω', C ∂M.P := integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _)
            (integrable_const C) (Filter.Eventually.of_forall fun _ => hΦC _)
        _ = C := by simp
  · apply Integrable.integrableOn
    refine Integrable.of_bound (C := 1 * C) ?_ (Filter.Eventually.of_forall fun ω => ?_)
    · exact (measurable_const.mul ((hFm _).comp (stock_meas M x s))).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
      have h1 : Real.exp (-M.r * (s : ℝ)) ≤ 1 := by
        rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (s : ℝ) := s.2; nlinarith
      gcongr; exact hFC _ _
  · exact (M.filtration).le s _ hA
  · intro ω _; exact hin _ (stock_pos M hx s ω)

theorem Zint (M : Model Ω) (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ)
    (hFC : ∀ t x, |F t x| ≤ C) (t x : ℝ) (s : ℝ≥0) :
    Integrable (fun ω => Real.exp (-M.r * (s : ℝ)) * F (t + s) (M.stock x s ω)) M.P := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  refine Integrable.of_bound (C := 1 * C) ?_ (Filter.Eventually.of_forall fun ω => ?_)
  · exact (measurable_const.mul ((hFm _).comp (stock_meas M x s))).aestronglyMeasurable
  · rw [Real.norm_eq_abs, abs_mul, Real.abs_exp]
    have h1 : Real.exp (-M.r * (s : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (s : ℝ) := s.2; nlinarith
    gcongr; exact hFC _ _

theorem integrand_ok (M : Model Ω) (x : ℝ) (hx : 0 < x) {σ : Ω → ℝ≥0} (hσ : Measurable σ) :
    AEStronglyMeasurable (fun ω => Real.exp (-M.r * (σ ω : ℝ)) * M.payoff (M.stock x (σ ω) ω)) M.P ∧
    ∀ ω, ‖Real.exp (-M.r * (σ ω : ℝ)) * M.payoff (M.stock x (σ ω) ω)‖ ≤ M.K := by
  constructor
  · have : Measurable (fun ω => M.payoff (M.stock x (σ ω) ω)) := by
      unfold Model.payoff
      have := stock_rand M x hσ; fun_prop
    exact (((measurable_const.mul (measurable_coe_nnreal_real.comp hσ)).exp).mul
      this).aestronglyMeasurable
  · intro ω
    rw [Real.norm_eq_abs, abs_mul, Real.abs_exp, abs_of_nonneg (payoff_nonneg M _)]
    have h1 : Real.exp (-M.r * (σ ω : ℝ)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have := M.r_pos; have : (0:ℝ) ≤ (σ ω : ℝ) := (σ ω).2; nlinarith
    calc _ ≤ 1 * M.K := mul_le_mul h1 (payoff_le M (stock_pos M hx _ _).le)
          (payoff_nonneg M _) zero_le_one
      _ = M.K := one_mul _

theorem disc_le (M : Model Ω) (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ)
    (hFC : ∀ t x, |F t x| ≤ C)
    (hFG : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.payoff x ≤ F t x)
    (hexc : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t →
      ∫ ω, Real.exp (-M.r * h) * F (t + h) (M.stock x h ω) ∂M.P ≤ F t x)
    (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) (τ : Ω → ℝ≥0)
    (hτ1 : IsStoppingTime M.filtration (fun ω => (τ ω : WithTop ℝ≥0))) (hτm : Measurable τ)
    (δ : ℝ≥0) (hδ : 0 < δ) (N : ℕ) (hτN : ∀ ω, τ ω ≤ (N : ℝ≥0) * δ)
    (hNT : (((N : ℝ≥0) * δ : ℝ≥0) : ℝ) ≤ M.T - t) :
    ∫ ω, Real.exp (-M.r * (((⌈τ ω / δ⌉₊ : ℝ≥0) * δ : ℝ≥0) : ℝ)) *
      M.payoff (M.stock x ((⌈τ ω / δ⌉₊ : ℝ≥0) * δ) ω) ∂M.P ≤ F t x := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  have hj_le : ∀ ω, ⌈τ ω / δ⌉₊ ≤ N := by
    intro ω
    apply Nat.ceil_le.mpr
    rw [div_le_iff₀ hδ]; exact hτN ω
  have hlt : ∀ ω (k : ℕ), k < ⌈τ ω / δ⌉₊ ↔ (k : ℝ≥0) * δ < τ ω := by
    intro ω k
    rw [Nat.lt_ceil, lt_div_iff₀ hδ]
  set Z : ℕ → Ω → ℝ := fun k ω => Real.exp (-M.r * (((k : ℝ≥0) * δ : ℝ≥0) : ℝ)) *
    F (t + (((k : ℝ≥0) * δ : ℝ≥0) : ℝ)) (M.stock x ((k : ℝ≥0) * δ) ω) with hZdef
  set A : ℕ → Set Ω := fun k => {ω | (k : ℝ≥0) * δ < τ ω} with hAdef
  have hA : ∀ k : ℕ, MeasurableSet[M.filtration ((k : ℝ≥0) * δ)] (A k) := by
    intro k
    have h := hτ1 ((k : ℝ≥0) * δ)
    have : A k = {ω | ((τ ω : ℝ≥0) : WithTop ℝ≥0) ≤ (((k : ℝ≥0) * δ : ℝ≥0) : WithTop ℝ≥0)}ᶜ := by
      ext ω; simp only [hAdef, Set.mem_ofPred_eq, Set.mem_compl_iff, WithTop.coe_le_coe, not_le]
    rw [this]; exact h.compl
  have hAm : ∀ k : ℕ, MeasurableSet (A k) := fun k => (M.filtration).le _ _ (hA k)
  have hZi : ∀ k : ℕ, Integrable (Z k) M.P := fun k => Zint M F hFm C hFC t x _
  have hDi : ∀ k : ℕ, Integrable ((A k).indicator (fun ω => Z (k+1) ω - Z k ω)) M.P :=
    fun k => ((hZi (k+1)).sub (hZi k)).indicator (hAm k)
  have hWeq : ∀ ω, Z 0 ω + ∑ k ∈ Finset.range N, (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω
      = Z (⌈τ ω / δ⌉₊) ω := by
    intro ω
    have hsum : ∑ k ∈ Finset.range N, (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω
        = ∑ k ∈ Finset.range (⌈τ ω / δ⌉₊), (Z (k+1) ω - Z k ω) := by
      rw [← Finset.sum_range_add_sum_Ico _ (hj_le ω)]
      have h1 : ∑ k ∈ Finset.range (⌈τ ω / δ⌉₊), (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω
          = ∑ k ∈ Finset.range (⌈τ ω / δ⌉₊), (Z (k+1) ω - Z k ω) := by
        apply Finset.sum_congr rfl; intro k hk
        rw [Set.indicator_of_mem]; simp only [hAdef, Set.mem_ofPred_eq]
        exact (hlt ω k).mp (Finset.mem_range.mp hk)
      have h2 : ∑ k ∈ Finset.Ico (⌈τ ω / δ⌉₊) N,
          (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω = 0 := by
        apply Finset.sum_eq_zero; intro k hk
        rw [Set.indicator_of_notMem]; simp only [hAdef, Set.mem_ofPred_eq, not_lt]
        have := (Finset.mem_Ico.mp hk).1
        by_contra hc; push Not at hc
        exact absurd ((hlt ω k).mpr hc) (not_lt.mpr this)
      rw [h1, h2, add_zero]
    rw [hsum, Finset.sum_range_sub (fun k => Z k ω)]; ring
  have hfW : ∀ ω, Real.exp (-M.r * (((⌈τ ω / δ⌉₊ : ℝ≥0) * δ : ℝ≥0) : ℝ)) *
      M.payoff (M.stock x ((⌈τ ω / δ⌉₊ : ℝ≥0) * δ) ω) ≤
      Z 0 ω + ∑ k ∈ Finset.range N, (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω := by
    intro ω
    rw [hWeq, hZdef]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply hFG
    · constructor
      · have := ht.1; positivity
      · have h3 : ((⌈τ ω / δ⌉₊ : ℝ≥0) * δ : ℝ≥0) ≤ (N : ℝ≥0) * δ := by
          gcongr; exact_mod_cast hj_le ω
        have h2 : (((⌈τ ω / δ⌉₊ : ℝ≥0) * δ : ℝ≥0) : ℝ) ≤ (((N : ℝ≥0) * δ : ℝ≥0) : ℝ) := by
          exact_mod_cast h3
        linarith
    · exact stock_pos M hx _ _
  have hσm : Measurable (fun ω => ((⌈τ ω / δ⌉₊ : ℝ≥0) * δ)) :=
    (measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0) * δ)).comp ((hτm.div_const _).nat_ceil)
  have hfi := integrand_ok M x hx hσm
  have hfi' : Integrable (fun ω => Real.exp (-M.r * (((⌈τ ω / δ⌉₊ : ℝ≥0) * δ : ℝ≥0) : ℝ)) *
      M.payoff (M.stock x ((⌈τ ω / δ⌉₊ : ℝ≥0) * δ) ω)) M.P :=
    Integrable.of_bound hfi.1 M.K (Filter.Eventually.of_forall hfi.2)
  have hstep : ∀ k ∈ Finset.range N,
      ∫ ω, (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω ∂M.P ≤ 0 := by
    intro k hk
    rw [integral_indicator (hAm k), integral_sub (hZi (k+1)).integrableOn (hZi k).integrableOn,
      sub_nonpos]
    have hk1 : ((k + 1 : ℕ) : ℝ≥0) * δ = (k : ℝ≥0) * δ + δ := by rw [Nat.cast_succ, add_mul, one_mul]
    have hle : t + (((k : ℝ≥0) * δ : ℝ≥0) : ℝ) + (δ : ℝ) ≤ M.T := by
      have hkN : k + 1 ≤ N := Finset.mem_range.mp hk
      have h3 : ((k + 1 : ℕ) : ℝ≥0) * δ ≤ (N : ℝ≥0) * δ := by gcongr
      rw [hk1] at h3
      have h4 : (((k : ℝ≥0) * δ + δ : ℝ≥0) : ℝ) ≤ (((N : ℝ≥0) * δ : ℝ≥0) : ℝ) := by
        exact_mod_cast h3
      push_cast at h4 hNT ⊢; linarith
    have := step M F hFm C hFC hexc t x ht.1 hx ((k : ℝ≥0) * δ) δ hle (A k) (hA k)
    simp only [hZdef]
    rw [hk1]; exact this
  have hZ0 : ∫ ω, Z 0 ω ∂M.P = F t x := by
    have : Z 0 =ᵐ[M.P] fun _ => F t x := by
      filter_upwards [stock_zero_ae M x] with ω hω; simp [hZdef, hω]
    rw [integral_congr_ae this]; simp
  calc _ ≤ ∫ ω, (Z 0 ω + ∑ k ∈ Finset.range N,
          (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω) ∂M.P :=
        integral_mono hfi' ((hZi 0).add (integrable_finsetSum _ fun k _ => hDi k)) hfW
    _ = ∫ ω, Z 0 ω ∂M.P + ∑ k ∈ Finset.range N,
          ∫ ω, (A k).indicator (fun ω => Z (k+1) ω - Z k ω) ω ∂M.P := by
        rw [integral_add (hZi 0) (integrable_finsetSum _ fun k _ => hDi k),
          integral_finsetSum _ fun k _ => hDi k]
    _ ≤ ∫ ω, Z 0 ω ∂M.P + 0 := by gcongr; exact Finset.sum_nonpos hstep
    _ = F t x := by rw [add_zero, hZ0]

theorem reward_le (M : Model Ω) (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ)
    (hFC : ∀ t x, |F t x| ≤ C)
    (hFG : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.payoff x ≤ F t x)
    (hexc : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t →
      ∫ ω, Real.exp (-M.r * h) * F (t + h) (M.stock x h ω) ∂M.P ≤ F t x)
    (t x : ℝ) (ht : t ∈ Set.Icc 0 M.T) (hx : 0 < x) (τ : Ω → ℝ≥0) (hτ : M.Admissible t τ) :
    M.reward x τ ≤ F t x := by
  have hPf : IsProbabilityMeasure M.P := M.probability
  have hτm := tau_meas M hτ
  obtain ⟨hτ1, hτH⟩ := hτ
  have hHT : (((M.T - t).toNNReal : ℝ≥0) : ℝ) = M.T - t := Real.coe_toNNReal _ (by linarith [ht.2])
  set H := (M.T - t).toNNReal with hHdef
  by_cases hH : H = 0
  · have h0 : ∀ ω, τ ω = 0 := fun ω => le_antisymm (hH ▸ hτH ω) bot_le
    have : M.reward x τ = M.payoff x := by
      unfold Model.reward
      have : (fun ω => Real.exp (-M.r * (τ ω : ℝ)) * M.payoff (M.stock x (τ ω) ω))
          =ᵐ[M.P] fun _ => M.payoff x := by
        filter_upwards [stock_zero_ae M x] with ω hω; simp [h0, hω]
      rw [integral_congr_ae this]; simp
    rw [this]; exact hFG t ht x hx
  have hHpos : 0 < H := pos_iff_ne_zero.mpr hH
  have hδpos : ∀ n : ℕ, 0 < H / ((n + 1 : ℕ) : ℝ≥0) := fun n => div_pos hHpos (by positivity)
  have hNδ : ∀ n : ℕ, ((n + 1 : ℕ) : ℝ≥0) * (H / ((n + 1 : ℕ) : ℝ≥0)) = H := by
    intro n; rw [mul_div_cancel₀]; positivity
  have claim1 : ∀ n : ℕ, ∫ ω, Real.exp (-M.r * (((⌈τ ω / (H / ((n + 1 : ℕ) : ℝ≥0))⌉₊ : ℝ≥0) *
      (H / ((n + 1 : ℕ) : ℝ≥0)) : ℝ≥0) : ℝ)) *
      M.payoff (M.stock x ((⌈τ ω / (H / ((n + 1 : ℕ) : ℝ≥0))⌉₊ : ℝ≥0) *
      (H / ((n + 1 : ℕ) : ℝ≥0))) ω) ∂M.P ≤ F t x := by
    intro n
    exact disc_le M F hFm C hFC hFG hexc t x ht hx τ hτ1 hτm _ (hδpos n) (n + 1)
      (fun ω => by rw [hNδ n]; exact hτH ω) (by rw [hNδ n, hHT])
  have hδ0 : Filter.Tendsto (fun n : ℕ => H / ((n + 1 : ℕ) : ℝ≥0)) Filter.atTop (nhds 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat (𝕜 := ℝ≥0) H).comp (Filter.tendsto_add_atTop_nat 1)
  have hreward : M.reward x τ = ∫ ω, Real.exp (-M.r * (τ ω : ℝ)) * M.payoff (M.stock x (τ ω) ω) ∂M.P :=
    rfl
  rw [hreward]
  refine le_of_tendsto' (tendsto_integral_of_dominated_convergence (fun _ => M.K)
    (fun n => (integrand_ok M x hx ((measurable_from_nat (f := fun k : ℕ =>
      (k : ℝ≥0) * (H / ((n + 1 : ℕ) : ℝ≥0)))).comp ((hτm.div_const _).nat_ceil))).1)
    (integrable_const _)
    (fun n => Filter.Eventually.of_forall ((integrand_ok M x hx ((measurable_from_nat (f := fun k : ℕ =>
      (k : ℝ≥0) * (H / ((n + 1 : ℕ) : ℝ≥0)))).comp ((hτm.div_const _).nat_ceil))).2))
    (Filter.Eventually.of_forall fun ω => ?_)) claim1
  have hge : ∀ n : ℕ, τ ω ≤ (⌈τ ω / (H / ((n + 1 : ℕ) : ℝ≥0))⌉₊ : ℝ≥0) * (H / ((n + 1 : ℕ) : ℝ≥0)) := by
    intro n; rw [← div_le_iff₀ (hδpos n)]; exact Nat.le_ceil _
  have hle : ∀ n : ℕ, (⌈τ ω / (H / ((n + 1 : ℕ) : ℝ≥0))⌉₊ : ℝ≥0) * (H / ((n + 1 : ℕ) : ℝ≥0)) ≤
      τ ω + H / ((n + 1 : ℕ) : ℝ≥0) := by
    intro n
    have := Nat.ceil_lt_add_one (show (0:ℝ≥0) ≤ τ ω / (H / ((n + 1 : ℕ) : ℝ≥0)) from bot_le)
    have h2 := mul_le_mul_of_nonneg_right this.le (show (0:ℝ≥0) ≤ H / ((n + 1 : ℕ) : ℝ≥0) from bot_le)
    rw [add_mul, div_mul_cancel₀ _ (hδpos n).ne', one_mul] at h2
    exact h2
  have hconv : Filter.Tendsto (fun n : ℕ => (⌈τ ω / (H / ((n + 1 : ℕ) : ℝ≥0))⌉₊ : ℝ≥0) *
      (H / ((n + 1 : ℕ) : ℝ≥0))) Filter.atTop (nhds (τ ω)) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using (tendsto_const_nhds (x := τ ω)).add hδ0) hge hle
  have hc : Continuous (fun s : ℝ≥0 => Real.exp (-M.r * (s : ℝ)) * M.payoff (M.stock x s ω)) := by
    unfold Model.payoff Model.stock
    have := M.continuous ω
    fun_prop
  exact (hc.tendsto _).comp hconv

end SnellExc

open SnellExc in
theorem solution {Ω : Type*} [MeasurableSpace Ω] (M : Model Ω)
    (F : ℝ → ℝ → ℝ) (hFm : ∀ t, Measurable (F t)) (C : ℝ) (hFC : ∀ t x, |F t x| ≤ C)
    (hFG : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.payoff x ≤ F t x)
    (hexc : ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → ∀ h : ℝ≥0, (h : ℝ) ≤ M.T - t →
      ∫ ω, Real.exp (-M.r * h) * F (t + h) (M.stock x h ω) ∂M.P ≤ F t x) :
    ∀ t ∈ Set.Icc 0 M.T, ∀ x : ℝ, 0 < x → M.value t x ≤ F t x := by
  intro t ht x hx
  unfold Model.value
  apply csSup_le
  · refine ⟨_, fun _ => 0, ⟨?_, fun _ => bot_le⟩, rfl⟩
    exact isStoppingTime_const _ _
  · rintro v ⟨τ, hτ, rfl⟩
    exact reward_le M F hFm C hFC hFG hexc t x ht hx τ hτ
