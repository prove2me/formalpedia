-- Prove2me | solution 1 for AvgRewardPMD.SPMD.Supplement.lemma_6
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:21:46.780218+00:00
-- url     : https://prove2.me/submissions/c914d8ca-c84b-4448-81d0-046fa9dd26c3

import Mathlib
import Definitions.hex_72.hex_e1.Def_AvgRewardPMD_SPMD_Setting
import Definitions.hex_f8.hex_48.Def_AvgRewardPMD_SPMD_Supplement_Actor

open AvgRewardPMD
open AvgRewardPMD.SPMD
open AvgRewardPMD.SPMD.Supplement

open FoundationsML.ReinforcementLearning MeasureTheory

theorem solution {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (P : S → A → S → ℝ) (hP : IsTransitionKernel P) (hmix : IsMixing P) (herg : IsErgodic P)
    (c : S → A → ℝ) (h : S → (A → ℝ) → ℝ) (ω : ℝ) (hω : 0 < ω)
    (hconv : IsKLStrongConvex h ω) (Γ : ℝ) (hΓ : IsGammaBound P Γ)
    (πstar : S → A → ℝ) (hπstar : IsPolicy πstar) (νstar : S → ℝ)
    (hνstar : MarkovMixing.IsStationary (stateMatrix P πstar) νstar)
    {Ω : Type*} {m : MeasurableSpace Ω} (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ m) (Qhat : ℕ → Ω → S × A → ℝ) (π : ℕ → Ω → S → A → ℝ)
    (lam : ℕ → ℝ) (bias σ κ : ℝ) (hiter : IsSPMDIterates h lam Qhat π) (k : ℕ)
    (hlam : ∀ j ≤ k, 0 < lam j)
    (hcrit : CriticAssumption μ ℱ (fun π' => diffQ P π' (fun s a => c s a + h s (π' s)))
      Qhat π bias κ (k + 1))
    (hvar : CriticVariance μ ℱ (fun π' => diffQ P π' (fun s a => c s a + h s (π' s)))
      Qhat π σ (k + 1))
    (s₀ : S)
    (hintρ : ∀ j ≤ k + 1, Integrable
      (fun ξ => avgCost P (π j ξ) (fun s a => c s a + h s (π j ξ s)) s₀) μ)
    (hintD : ∀ j ≤ k + 1, Integrable (fun ξ => stationaryKL νstar (π j ξ) πstar) μ) :
    ∫ ξ, ((avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀
            - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
          + (1 / lam k + ω) * stationaryKL νstar (π (k + 1) ξ) πstar) ∂μ
      ≤ ∫ ξ, (Γ * (avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀
              - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
            + stationaryKL νstar (π k ξ) πstar / lam k) ∂μ
          + bias + lam k * σ ^ 2 / (8 * (1 - Γ)) := by
              classical
              obtain ⟨hΓ0, hΓ1, hΓν⟩ := hΓ
              have hΓpos : 0 < 1 - Γ := by linarith
              have hlk : 0 < lam k := hlam k le_rfl
              -- notation-free abbreviations
              -- δ ξ x = Qhat - exact differential Q of π k
            -- basic facts
              have hS : Nonempty S := by
                by_contra hne
                rw [not_nonempty_iff] at hne
                have := hνstar.1.2
                simp at this
              obtain ⟨s1⟩ := hS
              have hA : Nonempty A := by
                by_contra hne
                rw [not_nonempty_iff] at hne
                have := (hπstar s1).2
                simp at this
              have hcardpos : (0 : ℝ) < Fintype.card A := by exact_mod_cast Fintype.card_pos
              have hpol : ∀ j ξ s, (∀ a, 0 ≤ π j ξ s a) ∧ ∑ a, π j ξ s a = 1 := by
                intro j ξ s
                cases j with
                | zero =>
                  refine ⟨fun a => ?_, ?_⟩
                  · rw [(hiter ξ).1 s a]; positivity
                  · simp only [(hiter ξ).1 s]
                    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
                    field_simp
                | succ j => exact (hiter ξ).2 j s |>.1
              have hνnn : ∀ s, 0 ≤ νstar s := hνstar.1.1
              have hνsum : ∑ s, νstar s = 1 := hνstar.1.2
              have hspan : ∀ (v : S × A → ℝ) (s : S) (p q : A → ℝ), (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
                  (∀ a, 0 ≤ q a) → ∑ a, q a = 1 → ∑ a, v (s, a) * (p a - q a) ≤ span v := by
                intro v s p q hp hp1 hq hq1
                have h1 : ∑ a, v (s, a) * p a ≤ ∑ a, (⨆ x, v x) * p a :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
                    (le_ciSup (Set.finite_range v).bddAbove (s, a)) (hp a)
                have h2 : ∑ a, (⨅ x, v x) * q a ≤ ∑ a, v (s, a) * q a :=
                  Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_right
                    (ciInf_le (Set.finite_range v).bddBelow (s, a)) (hq a)
                rw [← Finset.mul_sum, hp1] at h1
                rw [← Finset.mul_sum, hq1] at h2
                have : ∑ a, v (s, a) * (p a - q a) = ∑ a, v (s, a) * p a - ∑ a, v (s, a) * q a := by
                  rw [← Finset.sum_sub_distrib]; congr 1; ext a; ring
                unfold span; linarith
              have klnn : ∀ u v : A → ℝ, (∀ a, 0 ≤ u a) → (∀ a, 0 < v a) → ∑ a, u a = 1 → ∑ a, v a = 1 →
                  0 ≤ kl u v := by
                intro u v hu hv hu1 hv1
                unfold kl
                have : ∀ a, u a - v a ≤ u a * Real.log (u a / v a) := by
                  intro a
                  rcases (hu a).eq_or_lt with h0 | h0
                  · rw [← h0]; simp; linarith [hv a]
                  · have := Real.log_le_sub_one_of_pos (div_pos (hv a) h0)
                    rw [Real.log_div (hv a).ne' h0.ne', ← neg_sub, Real.log_div h0.ne' (hv a).ne'] at *
                    have e : v a / u a - 1 = (v a - u a) / u a := by field_simp
                    rw [e] at this
                    have := mul_le_mul_of_nonneg_left this h0.le
                    rw [mul_div_cancel₀ _ h0.ne'] at this
                    nlinarith
                calc (0:ℝ) = ∑ a, (u a - v a) := by rw [Finset.sum_sub_distrib, hu1, hv1]; ring
                  _ ≤ _ := Finset.sum_le_sum fun a _ => this a
              have core : ∀ (H : (A → ℝ) → ℝ) (L : ℝ) (Q q x p : A → ℝ), IsKLStrongConvexOn H ω → 0 ≤ L →
                  (∀ a, 0 ≤ x a) → ∑ a, x a = 1 → (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
                  (∀ p ∈ stdSimplex ℝ A,
                    L * (∑ a, Q a * x a + H x) + kl x q ≤ L * (∑ a, Q a * p a + H p) + kl p q) →
                  ∀ t : ℝ, 0 < t → t < 1 → (∀ a, 0 < x a + t * (p a - x a)) →
                  L * ω * kl p (fun a => x a + t * (p a - x a)) ≤ L * ∑ a, Q a * (p a - x a) + L * (H p - H x)
                    + (kl (fun a => x a + t * (p a - x a)) q - kl x q) / t := by
                intro H L Q q x p hH hL hx hx1 hp hp1 hmin t ht0 ht1 hpos
                set pt : A → ℝ := fun a => x a + t * (p a - x a) with hpt
                have hmem : pt ∈ stdSimplex ℝ A := by
                  refine ⟨fun a => (hpos a).le, ?_⟩
                  simp only [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx1, hp1]
                  ring
                obtain ⟨g, hg⟩ := hH.2.2 pt hmem hpos
                have h1 := hg x ⟨hx, hx1⟩
                have h2 := hg p ⟨hp, hp1⟩
                have hm := hmin pt hmem
                have k1 := klnn x pt hx hpos hx1 hmem.2
                have gsum : (1 - t) * ∑ a, g a * (x a - pt a) + t * ∑ a, g a * (p a - pt a) = 0 := by
                  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_eq_zero fun a _ => ?_
                  simp only [hpt]; ring
                have Qsum : ∑ a, Q a * pt a = ∑ a, Q a * x a + t * ∑ a, Q a * (p a - x a) := by
                  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  simp only [hpt]; ring
                rw [Qsum] at hm
                have hω0 := hH.1
                have c1 := mul_le_mul_of_nonneg_left h1 (by linarith : (0:ℝ) ≤ 1 - t)
                have c2 := mul_le_mul_of_nonneg_left h2 ht0.le
                have c : ω * ((1 - t) * kl x pt) + ω * (t * kl p pt)
                    ≤ (1 - t) * H x + t * H p - H pt := by linear_combination c1 + c2 - gsum
                have cl := mul_le_mul_of_nonneg_left c hL
                have k1' : 0 ≤ L * (ω * ((1 - t) * kl x pt)) :=
                  mul_nonneg hL (mul_nonneg hω0 (mul_nonneg (by linarith) k1))
                rw [← mul_le_mul_iff_of_pos_left ht0]
                have e : t * (L * ∑ a, Q a * (p a - x a) + L * (H p - H x)
                    + (kl pt q - kl x q) / t) = t * (L * ∑ a, Q a * (p a - x a)) + t * (L * (H p - H x))
                    + (kl pt q - kl x q) := by field_simp
                rw [e]
                linear_combination hm + cl + k1'
              have phi_eq : ∀ u c : ℝ, 0 < c → u * Real.log (u / c) = u * Real.log u - u * Real.log c := by
                intro u c hc
                by_cases hu : u = 0
                · simp [hu]
                · rw [Real.log_div hu hc.ne']; ring
              have tpos : ∀ (H : (A → ℝ) → ℝ) (L : ℝ) (Q q x : A → ℝ), IsKLStrongConvexOn H ω → 0 ≤ L →
                  (∀ a, 0 < q a) → ∑ a, q a = 1 → (∀ a, 0 ≤ x a) → ∑ a, x a = 1 →
                  (∀ p ∈ stdSimplex ℝ A,
                    L * (∑ a, Q a * x a + H x) + kl x q ≤ L * (∑ a, Q a * p a + H p) + kl p q) →
                  ∀ a, 0 < x a := by
                intro H L Q q x hH hL hq hq1 hx hx1 hmin a₀
                by_contra hneg
                have hxa0 : x a₀ = 0 := le_antisymm (not_lt.mp hneg) (hx a₀)
                have hω0 := hH.1
                set C := L * ∑ a, Q a * (q a - x a) + L * (H q - H x) with hC
                have key : ∀ t : ℝ, 0 < t → t < 1 → (kl x q - C) / q a₀ ≤ Real.log t := by
                  intro t ht0 ht1
                  have hpos : ∀ a, 0 < x a + t * (q a - x a) := fun a => by linear_combination mul_nonneg (sub_nonneg.2 ht1.le) (hx a) + mul_pos ht0 (hq a)
                  have h1 := core H L Q q x q hH hL hx hx1 (fun a => (hq a).le) hq1 hmin t ht0 ht1 hpos
                  have hmem1 : ∑ a, (x a + t * (q a - x a)) = 1 := by
                    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, hx1, hq1]; ring
                  have k0 := klnn q (fun a => x a + t * (q a - x a)) (fun a => (hq a).le) hpos hq1 hmem1
                  have hbound : kl (fun a => x a + t * (q a - x a)) q
                      ≤ (1 - t) * kl x q + t * q a₀ * Real.log t := by
                    unfold kl
                    have per : ∀ a, (x a + t * (q a - x a)) * Real.log ((x a + t * (q a - x a)) / q a)
                        ≤ (1 - t) * (x a * Real.log (x a / q a))
                          + (if a = a₀ then t * q a₀ * Real.log t else 0) := by
                      intro a
                      by_cases ha : a = a₀
                      · subst ha
                        rw [hxa0, if_pos rfl]
                        have e : (0 + t * (q a - 0)) / q a = t := by
                          have := (hq a).ne'
                          field_simp
                          ring
                        rw [e]; apply le_of_eq; ring
                      · rw [if_neg ha, add_zero, phi_eq _ _ (hq a), phi_eq _ _ (hq a)]
                        have cv := Real.convexOn_mul_log.2 (Set.mem_Ici.mpr (hx a)) (Set.mem_Ici.mpr (hq a).le)
                          (by linarith : (0:ℝ) ≤ 1 - t) ht0.le (by ring)
                        simp only [smul_eq_mul] at cv
                        have e2 : (1 - t) * x a + t * q a = x a + t * (q a - x a) := by ring
                        rw [e2] at cv
                        linear_combination cv
                    calc _ ≤ ∑ a, ((1 - t) * (x a * Real.log (x a / q a))
                          + (if a = a₀ then t * q a₀ * Real.log t else 0)) := Finset.sum_le_sum fun a _ => per a
                      _ = _ := by rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq']; simp
                  have hq0 := hq a₀
                  have hdq : (kl (fun a => x a + t * (q a - x a)) q - kl x q) / t
                      ≤ - kl x q + q a₀ * Real.log t := by
                    rw [div_le_iff₀ ht0]; linear_combination hbound
                  have : 0 ≤ C - kl x q + q a₀ * Real.log t := by
                    have : 0 ≤ L * ω * kl q (fun a => x a + t * (q a - x a)) :=
                      mul_nonneg (mul_nonneg hL hω0) k0
                    linarith
                  rw [div_le_iff₀ hq0]; linarith
                set M := (kl x q - C) / q a₀
                have ht := key (Real.exp (min M 0 - 1)) (Real.exp_pos _)
                  (Real.exp_lt_one_iff.mpr (by linarith [min_le_right M 0]))
                rw [Real.log_exp] at ht
                linarith [min_le_left M 0]
              open Filter Topology in
              have tp3 : ∀ (H : (A → ℝ) → ℝ) (L : ℝ) (Q q x : A → ℝ), IsKLStrongConvexOn H ω → 0 ≤ L →
                  (∀ a, 0 < q a) → (∀ a, 0 < x a) → ∑ a, x a = 1 →
                  (∀ p ∈ stdSimplex ℝ A,
                    L * (∑ a, Q a * x a + H x) + kl x q ≤ L * (∑ a, Q a * p a + H p) + kl p q) →
                  ∀ p : A → ℝ, (∀ a, 0 ≤ p a) → ∑ a, p a = 1 →
                  L * (∑ a, Q a * (x a - p a) + H x - H p) + kl x q ≤ kl p q - (1 + L * ω) * kl p x := by
                intro H L Q q x hH hL hq hx hx1 hmin p hp hp1
                have hineq : ∀ t, 0 < t → t < 1 →
                    L * ω * kl p (fun a => x a + t * (p a - x a)) ≤ L * ∑ a, Q a * (p a - x a)
                      + L * (H p - H x) + (kl (fun a => x a + t * (p a - x a)) q - kl x q) / t := by
                  intro t ht0 ht1
                  refine core H L Q q x p hH hL (fun a => (hx a).le) hx1 hp hp1 hmin t ht0 ht1 fun a => ?_
                  linear_combination mul_pos (sub_pos.2 ht1) (hx a) + mul_nonneg ht0.le (hp a)
                have hderiv : HasDerivAt (fun t => kl (fun a => x a + t * (p a - x a)) q)
                    (∑ a, ((p a - x a) * Real.log (x a / q a) + (p a - x a))) 0 := by
                  unfold kl
                  refine HasDerivAt.fun_sum fun a _ => ?_
                  have hlin : HasDerivAt (fun t : ℝ => x a + t * (p a - x a)) (p a - x a) 0 := by
                    simpa using ((hasDerivAt_id (0:ℝ)).mul_const (p a - x a)).const_add (x a)
                  have hdiv : HasDerivAt (fun t : ℝ => (x a + t * (p a - x a)) / q a) ((p a - x a) / q a) 0 :=
                    hlin.div_const (q a)
                  have hlog := hdiv.log (by simp only [zero_mul, add_zero]; exact (div_pos (hx a) (hq a)).ne')
                  have hm := hlin.fun_mul hlog
                  refine hm.congr_deriv ?_
                  have := (hx a).ne'; have := (hq a).ne'
                  simp only [zero_mul, add_zero]
                  field_simp
                have h0 : (fun a => x a + (0:ℝ) * (p a - x a)) = x := by funext a; simp
                have hlim1 : Tendsto (fun t => (kl (fun a => x a + t * (p a - x a)) q - kl x q) / t) (𝓝[>] 0)
                    (𝓝 (∑ a, ((p a - x a) * Real.log (x a / q a) + (p a - x a)))) := by
                  refine hderiv.tendsto_slope_zero_right.congr' (Eventually.of_forall fun t => ?_)
                  simp only [zero_add, smul_eq_mul]
                  rw [h0, div_eq_inv_mul]
                have hcont : Tendsto (fun t => kl p (fun a => x a + t * (p a - x a))) (𝓝[>] 0) (𝓝 (kl p x)) := by
                  have : Tendsto (fun t => kl p (fun a => x a + t * (p a - x a))) (𝓝 0)
                      (𝓝 (kl p (fun a => x a + (0:ℝ) * (p a - x a)))) := by
                    unfold kl
                    refine tendsto_finsetSum _ fun a _ => ?_
                    by_cases hpa : p a = 0
                    · simp [hpa]
                    · refine Tendsto.mul tendsto_const_nhds ?_
                      refine ((Real.continuousAt_log ?_).tendsto).comp ?_
                      · simp only [zero_mul, add_zero]
                        exact (div_pos (lt_of_le_of_ne (hp a) (Ne.symm hpa)) (hx a)).ne'
                      · refine Tendsto.div tendsto_const_nhds ?_ ?_
                        · exact (Continuous.tendsto (by fun_prop) 0)
                        · simp only [zero_mul, add_zero]; exact (hx a).ne'
                  rw [h0] at this
                  exact this.mono_left nhdsWithin_le_nhds
                have hlim : L * ω * kl p x ≤ L * ∑ a, Q a * (p a - x a) + L * (H p - H x)
                    + ∑ a, ((p a - x a) * Real.log (x a / q a) + (p a - x a)) := by
                  refine le_of_tendsto_of_tendsto (hcont.const_mul (L * ω)) (tendsto_const_nhds.add hlim1) ?_
                  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one' ℝ)] with t ht
                  exact hineq t ht.1 ht.2
                have hD : ∑ a, ((p a - x a) * Real.log (x a / q a) + (p a - x a))
                    = ∑ a, (p a - x a) * Real.log (x a / q a) := by
                  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hp1, hx1]; ring
                have hid : kl p q - kl x q - kl p x = ∑ a, (p a - x a) * Real.log (x a / q a) := by
                  unfold kl
                  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun a _ => ?_
                  by_cases hpa : p a = 0
                  · simp [hpa]
                  · have h1 := (hx a).ne'; have h2 := (hq a).ne'
                    rw [Real.log_div hpa h2, Real.log_div hpa h1, Real.log_div h1 h2]
                    ring
                have hQs : ∑ a, Q a * (x a - p a) = - ∑ a, Q a * (p a - x a) := by
                  rw [← Finset.sum_neg_distrib]; congr 1; ext a; ring
                rw [hQs]
                rw [hD] at hlim
                linear_combination hlim - hid
              have hpos : ∀ j ≤ k + 1, ∀ ξ s a, 0 < π j ξ s a := by
                intro j
                induction j with
                | zero =>
                  intro _ ξ s a
                  rw [(hiter ξ).1 s a]; positivity
                | succ j ih =>
                  intro hj ξ s
                  exact tpos (h s) (lam j) (fun a => Qhat j ξ (s, a)) (π j ξ s) (π (j + 1) ξ s) (hconv s)
                    (hlam j (by omega)).le (ih (by omega) ξ s) (hpol j ξ s).2 (hpol (j + 1) ξ s).1
                    (hpol (j + 1) ξ s).2 ((hiter ξ).2 j s).2
              -- (2) three-point inequality at the comparator
              have htp : ∀ ξ s,
                  lam k * (∑ a, Qhat k ξ (s, a) * (π (k + 1) ξ s a - πstar s a)
                      + h s (π (k + 1) ξ s) - h s (πstar s)) + kl (π (k + 1) ξ s) (π k ξ s)
                    ≤ kl (πstar s) (π k ξ s) - (1 + lam k * ω) * kl (πstar s) (π (k + 1) ξ s) := by
                intro ξ s
                exact tp3 (h s) (lam k) (fun a => Qhat k ξ (s, a)) (π k ξ s) (π (k + 1) ξ s) (hconv s) hlk.le
                  (hpos k (by omega) ξ s) (hpos (k + 1) le_rfl ξ s) (hpol (k + 1) ξ s).2 ((hiter ξ).2 k s).2
                  (πstar s) (hπstar s).1 (hπstar s).2
              have hMnn : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ u v, 0 ≤ stateMatrix P σ u v := by
                intro σ hσ u v
                simp only [stateMatrix, Matrix.of_apply, InducedTransition]
                exact Finset.sum_nonneg fun a _ => mul_nonneg ((hσ u).1 a) ((hP u a).1 v)
              have hMrow : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ u, ∑ v, stateMatrix P σ u v = 1 := by
                intro σ hσ u
                simp only [stateMatrix, Matrix.of_apply, InducedTransition]
                rw [Finset.sum_comm]
                simp_rw [← Finset.mul_sum, (hP u _).2, mul_one]
                exact (hσ u).2
              -- geometric decay
              have hdecay : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ ν : S → ℝ,
                  MarkovMixing.IsStationary (stateMatrix P σ) ν →
                  (∃ t : ℕ, 1 ≤ t ∧ ∀ q ∈ stdSimplex ℝ S,
                    ∑ s', |∑ s, q s * ((stateMatrix P σ) ^ t) s s' - ν s'| ≤ 1 / 2) →
                  ∃ C c : ℝ, 0 ≤ C ∧ 0 ≤ c ∧ c < 1 ∧ ∀ (f : S → ℝ) (s : S) (n : ℕ),
                    |(Matrix.mulVec (stateMatrix P σ ^ n) f) s - ∑ s', ν s' * f s'| ≤ C * (∑ s', |f s'|) * c ^ n := by
                rintro σ hσ ν hν ⟨t, ht1, htq⟩
                set M := stateMatrix P σ with hM
                have hν1 : ∑ s, ν s = 1 := hν.1.2
                have hMrow' : ∀ u, ∑ v, M u v = 1 := hMrow σ hσ
                have hνM1 : ∀ v, ∑ u, ν u * M u v = ν v := by
                  intro v
                  have := congrFun hν.2 v
                  simpa [Matrix.vecMul, dotProduct] using this
                have hνM : ∀ n : ℕ, ∀ v, ∑ u, ν u * (M ^ n) u v = ν v := by
                  intro n
                  induction n with
                  | zero => intro v; simp [Matrix.one_apply]
                  | succ n ih =>
                    intro v
                    rw [pow_succ]
                    simp only [Matrix.mul_apply, Finset.mul_sum]
                    rw [Finset.sum_comm]
                    simp_rw [← mul_assoc, ← Finset.sum_mul, ih]
                    exact hνM1 v
                have hrow : ∀ n : ℕ, ∀ u, ∑ v, (M ^ n) u v = 1 := by
                  intro n
                  induction n with
                  | zero => intro u; simp [Matrix.one_apply]
                  | succ n ih =>
                    intro u
                    rw [pow_succ]
                    simp only [Matrix.mul_apply]
                    rw [Finset.sum_comm]
                    simp_rw [← Finset.mul_sum, hMrow', mul_one]
                    exact ih u
                have hstep1 : ∀ d : S → ℝ, ∑ v, |∑ u, d u * M u v| ≤ ∑ u, |d u| := by
                  intro d
                  calc ∑ v, |∑ u, d u * M u v| ≤ ∑ v, ∑ u, |d u| * M u v := by
                        apply Finset.sum_le_sum; intro v _
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                        congr 1; ext u; rw [abs_mul, abs_of_nonneg (hMnn σ hσ u v)]
                    _ = ∑ u, |d u| := by
                        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, hMrow', mul_one]
                have hstept : ∀ d : S → ℝ, ∑ u, d u = 0 →
                    ∑ v, |∑ u, d u * (M ^ t) u v| ≤ (1 / 2) * ∑ u, |d u| := by
                  intro d hd
                  have hu : ∀ u, ∑ v, |(M ^ t) u v - ν v| ≤ 1 / 2 := by
                    intro u
                    have := htq (Pi.single u 1) (single_mem_stdSimplex ℝ u)
                    simpa [Pi.single_apply] using this
                  calc ∑ v, |∑ u, d u * (M ^ t) u v| = ∑ v, |∑ u, d u * ((M ^ t) u v - ν v)| := by
                        congr 1; ext v; congr 1
                        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hd, zero_mul, sub_zero]
                    _ ≤ ∑ v, ∑ u, |d u| * |(M ^ t) u v - ν v| := by
                        apply Finset.sum_le_sum; intro v _
                        refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
                        congr 1; ext u; rw [abs_mul]
                    _ = ∑ u, |d u| * ∑ v, |(M ^ t) u v - ν v| := by
                        rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum]
                    _ ≤ ∑ u, |d u| * (1 / 2) := by
                        apply Finset.sum_le_sum; intro u _
                        exact mul_le_mul_of_nonneg_left (hu u) (abs_nonneg _)
                    _ = (1 / 2) * ∑ u, |d u| := by rw [← Finset.sum_mul, mul_comm]
                have hgen : ∀ s : S, ∀ n : ℕ, ∑ v, |(M ^ n) s v - ν v| ≤ 4 * ((1/2 : ℝ) ^ (1 / (t:ℝ))) ^ n := by
                  intro s
                  set r : ℕ → S → ℝ := fun n v => (M ^ n) s v - ν v with hr
                  set D : ℕ → ℝ := fun n => ∑ v, |r n v| with hD
                  have hrs : ∀ n, ∑ v, r n v = 0 := by
                    intro n; simp only [hr, Finset.sum_sub_distrib, hrow, hν1]; ring
                  have hr1 : ∀ n v, r (n + 1) v = ∑ u, r n u * M u v := by
                    intro n v
                    simp only [hr, pow_succ, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, hνM1]
                  have hrt : ∀ n v, r (n + t) v = ∑ u, r n u * (M ^ t) u v := by
                    intro n v
                    simp only [hr, pow_add, Matrix.mul_apply, sub_mul, Finset.sum_sub_distrib, hνM]
                  have hD1 : ∀ n, D (n + 1) ≤ D n := by
                    intro n; simp only [hD]; simp_rw [hr1 n]; exact hstep1 _
                  have hDt : ∀ n, D (n + t) ≤ D n / 2 := by
                    intro n; simp only [hD]; simp_rw [hrt n]
                    have := hstept (r n) (hrs n); linarith
                  have hD0 : D 0 ≤ 2 := by
                    simp only [hD, hr, pow_zero]
                    calc ∑ v, |(1 : Matrix S S ℝ) s v - ν v| ≤ ∑ v, (|(1 : Matrix S S ℝ) s v| + |ν v|) :=
                          Finset.sum_le_sum fun v _ => abs_sub _ _
                      _ = 2 := by
                          rw [Finset.sum_add_distrib]
                          simp only [Matrix.one_apply]
                          have : ∑ v, |ν v| = 1 := by
                            rw [← hν1]; exact Finset.sum_congr rfl fun v _ => abs_of_nonneg (hν.1.1 v)
                          rw [this]
                          have h1 : ∑ v, |(if s = v then (1:ℝ) else 0)| = 1 := by
                            simp [apply_ite]
                          rw [h1]; norm_num
                  have hanti : Antitone D := antitone_nat_of_succ_le hD1
                  set cc : ℝ := (1/2 : ℝ) ^ (1 / (t:ℝ)) with hcc
                  have hcc0 : 0 ≤ cc := Real.rpow_nonneg (by norm_num) _
                  have htpos : (0:ℝ) < t := by exact_mod_cast ht1
                  have hcct : cc ^ t = 1 / 2 := by
                    rw [hcc, ← Real.rpow_mul_natCast (by norm_num), one_div_mul_cancel htpos.ne', Real.rpow_one]
                  have hcc1 : cc ≤ 1 := Real.rpow_le_one (by norm_num) (by norm_num) (by positivity)
                  intro n
                  induction n using Nat.strong_induction_on with
                  | _ n ih =>
                    by_cases hn : n < t
                    · have h1 : cc ^ t ≤ cc ^ n := pow_le_pow_of_le_one hcc0 hcc1 hn.le
                      have h2 := hanti (Nat.zero_le n)
                      show D n ≤ 4 * cc ^ n
                      linarith
                    · push Not at hn
                      obtain ⟨m, rfl⟩ : ∃ m, n = m + t := ⟨n - t, by omega⟩
                      have h1 := ih m (by omega)
                      have h2 := hDt m
                      show D (m + t) ≤ 4 * cc ^ (m + t)
                      rw [pow_add, hcct]
                      change D m ≤ 4 * cc ^ m at h1
                      linarith
                refine ⟨4, (1/2 : ℝ) ^ (1 / (t:ℝ)), by norm_num, Real.rpow_nonneg (by norm_num) _,
                  Real.rpow_lt_one (by norm_num) (by norm_num) (by
                    have : (0:ℝ) < t := by exact_mod_cast ht1
                    positivity), ?_⟩
                intro f s n
                have hrw : (Matrix.mulVec (M ^ n) f) s - ∑ s', ν s' * f s'
                    = ∑ v, ((M ^ n) s v - ν v) * f v := by
                  simp only [Matrix.mulVec, dotProduct, sub_mul, Finset.sum_sub_distrib]
                rw [hrw]
                calc |∑ v, ((M ^ n) s v - ν v) * f v| ≤ ∑ v, |(M ^ n) s v - ν v| * ∑ s', |f s'| := by
                      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun v _ => ?_)
                      rw [abs_mul]
                      exact mul_le_mul_of_nonneg_left
                        (Finset.single_le_sum (f := fun s' => |f s'|) (fun _ _ => abs_nonneg _)
                          (Finset.mem_univ v)) (abs_nonneg _)
                  _ = (∑ v, |(M ^ n) s v - ν v|) * ∑ s', |f s'| := by rw [Finset.sum_mul]
                  _ ≤ (4 * ((1/2 : ℝ) ^ (1 / (t:ℝ))) ^ n) * ∑ s', |f s'| :=
                      mul_le_mul_of_nonneg_right (hgen s n) (Finset.sum_nonneg fun _ _ => abs_nonneg _)
                  _ = 4 * (∑ s', |f s'|) * ((1/2 : ℝ) ^ (1 / (t:ℝ))) ^ n := by ring
              have havg : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ ν : S → ℝ,
                  MarkovMixing.IsStationary (stateMatrix P σ) ν →
                  (∃ t : ℕ, 1 ≤ t ∧ ∀ q ∈ stdSimplex ℝ S,
                    ∑ s', |∑ s, q s * ((stateMatrix P σ) ^ t) s s' - ν s'| ≤ 1 / 2) →
                  ∀ (c' : S → A → ℝ) (s : S), avgCost P σ c' s = ∑ s', ν s' * InducedReward σ c' s' := by
                intro σ hσ ν hν hmx c' s
                obtain ⟨C, cc, hC, hc0', hc1', hb⟩ := hdecay σ hσ ν hν hmx
                have hT : Filter.Tendsto (fun n : ℕ => (Matrix.mulVec (stateMatrix P σ ^ n) (InducedReward σ c')) s)
                    Filter.atTop (nhds (∑ s', ν s' * InducedReward σ c' s')) := by
                  rw [tendsto_iff_norm_sub_tendsto_zero]
                  refine squeeze_zero (g := fun n => C * (∑ s', |InducedReward σ c' s'|) * cc ^ n)
                    (fun n => norm_nonneg _) (fun n => ?_) ?_
                  · rw [Real.norm_eq_abs]; exact hb _ s n
                  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0' hc1').const_mul
                      (C * ∑ s', |InducedReward σ c' s'|)
                    simpa using this
                unfold avgCost
                exact hT.cesaro.limUnder_eq
              have havgGen : ∀ σ : S → A → ℝ, IsPolicy σ → ∀ ν : S → ℝ,
                  MarkovMixing.IsStationary (stateMatrix P σ) ν →
                  ∀ (c' : S → A → ℝ) (s : S), avgCost P σ c' s = ∑ s', ν s' * InducedReward σ c' s' := by
                intro σ hσ ν hν c' s
                obtain ⟨tmix, hmixing⟩ := hmix
                obtain ⟨ν', hν', t, ht1, -, htq⟩ := hmixing σ hσ
                rw [havg σ hσ ν' hν' ⟨t, ht1, htq⟩ c' s]
                obtain ⟨C, cc, hC, hc0', hc1', hb⟩ := hdecay σ hσ ν' hν' ⟨t, ht1, htq⟩
                set f := InducedReward σ c' with hf
                have hT : ∀ u, Filter.Tendsto (fun n : ℕ => (Matrix.mulVec (stateMatrix P σ ^ n) f) u)
                    Filter.atTop (nhds (∑ s', ν' s' * f s')) := by
                  intro u
                  rw [tendsto_iff_norm_sub_tendsto_zero]
                  refine squeeze_zero (g := fun n => C * (∑ s', |f s'|) * cc ^ n)
                    (fun n => norm_nonneg _) (fun n => ?_) ?_
                  · rw [Real.norm_eq_abs]; exact hb _ u n
                  · have := (tendsto_pow_atTop_nhds_zero_of_lt_one hc0' hc1').const_mul
                      (C * ∑ s', |f s'|)
                    simpa using this
                have hlim : Filter.Tendsto (fun n : ℕ => ∑ u, ν u * (Matrix.mulVec (stateMatrix P σ ^ n) f) u)
                    Filter.atTop (nhds (∑ u, ν u * ∑ s', ν' s' * f s')) :=
                  tendsto_finsetSum _ fun u _ => (hT u).const_mul _
                have hconst : ∀ n : ℕ, ∑ u, ν u * (Matrix.mulVec (stateMatrix P σ ^ n) f) u = ∑ u, ν u * f u := by
                  intro n
                  have hvn : Matrix.vecMul ν (stateMatrix P σ ^ n) = ν := by
                    induction n with
                    | zero => simp
                    | succ n ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hν.2]
                  have := Matrix.dotProduct_mulVec ν (stateMatrix P σ ^ n) f
                  rw [hvn] at this
                  simpa [dotProduct] using this
                simp_rw [hconst] at hlim
                rw [← Finset.sum_mul, hν.1.2, one_mul] at hlim
                exact (tendsto_nhds_unique tendsto_const_nhds hlim).symm
              have hpdlgen : ∀ (π1 π0 : S → A → ℝ) (ν1 : S → ℝ), IsPolicy π1 → IsPolicy π0 →
                  MarkovMixing.IsStationary (stateMatrix P π1) ν1 →
                  avgCost P π1 (fun s a => c s a + h s (π1 s)) s₀ - avgCost P π0 (fun s a => c s a + h s (π0 s)) s₀
                    = ∑ s, ν1 s * (∑ a, diffQ P π0 (fun s a => c s a + h s (π0 s)) (s, a) * (π1 s a - π0 s a)
                        + h s (π1 s) - h s (π0 s)) := by
                intro σ' σ ν' hπ1 hπ0 hν'
                obtain ⟨tmix, hmixing⟩ := hmix
                set c0 : S → A → ℝ := fun s a => c s a + h s (σ s) with hc0
                set c1 : S → A → ℝ := fun s a => c s a + h s (σ' s) with hc1
                obtain ⟨ν, hν, t, ht1, -, htq⟩ := hmixing σ hπ0
                set ρ := ∑ s', ν s' * InducedReward σ c0 s' with hρ
                have hρs : ∀ s, avgCost P σ c0 s = ρ := havg σ hπ0 ν hν ⟨t, ht1, htq⟩ c0
                have hρ' : avgCost P σ' c1 s₀ = ∑ s', ν' s' * InducedReward σ' c1 s' :=
                  havgGen σ' hπ1 ν' hν' c1 s₀
                have hPoisson : ∃ V : S → ℝ, (∀ x : S × A, diffQ P σ c0 x =
                    c0 x.1 x.2 - ρ + ∑ s', P x.1 x.2 s' * V s') ∧
                    (∀ s, ∑ a, σ s a * diffQ P σ c0 (s, a) = V s) := by
                  obtain ⟨C, cc, hC, hcc0, hcc1, hb⟩ := hdecay σ hπ0 ν hν ⟨t, ht1, htq⟩
                  set M := stateMatrix P σ with hM
                  have hMrow' : ∀ u, ∑ v, M u v = 1 := hMrow σ hπ0
                  set r := InducedReward σ c0 with hr
                  set v : ℕ → S → ℝ := fun n u => (Matrix.mulVec (M ^ n) r) u - ρ with hv
                  set B := C * ∑ s', |r s'| with hB
                  have hvb : ∀ n u, |v n u| ≤ B * cc ^ n := fun n u => hb r u n
                  have hgeo : Summable (fun n : ℕ => B * cc ^ n) :=
                    (summable_geometric_of_lt_one hcc0 hcc1).mul_left B
                  have hvsum : ∀ u, Summable (fun n => v n u) := fun u =>
                    Summable.of_norm_bounded hgeo (fun n => by rw [Real.norm_eq_abs]; exact hvb n u)
                  set V : S → ℝ := fun u => ∑' n, v n u with hV
                  set G : ℕ → S × A → ℝ := fun n x =>
                    (Matrix.mulVec (saTransition P σ ^ n) (fun y => c0 y.1 y.2)) x with hG
                  have hGs : ∀ n x, G (n + 1) x = ∑ s', P x.1 x.2 s' * ∑ a, σ s' a * G n (s', a) := by
                    intro n x
                    simp only [hG, pow_succ', ← Matrix.mulVec_mulVec]
                    rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
                    simp only [saTransition, Matrix.of_apply, Finset.mul_sum]
                    congr 1; ext s'; congr 1; ext a; ring
                  have hH : ∀ n u, ∑ a, σ u a * G n (u, a) = Matrix.mulVec (M ^ n) r u := by
                    intro n
                    induction n with
                    | zero => intro u; simp [hG, hr, InducedReward]
                    | succ n ih =>
                      intro u
                      simp_rw [hGs, ih]
                      rw [pow_succ', ← Matrix.mulVec_mulVec]
                      simp only [Matrix.mulVec, dotProduct, hM, stateMatrix, Matrix.of_apply, InducedTransition,
                        Finset.mul_sum, Finset.sum_mul]
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun s' _ => ?_
                      rw [Finset.sum_comm]
                      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
                  have hq : ∀ n x, G (n + 1) x - ρ = ∑ s', P x.1 x.2 s' * v n s' := by
                    intro n x
                    rw [hGs]
                    simp only [hH, hv, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, (hP x.1 x.2).2, one_mul]
                  have hqsum : ∀ x, Summable (fun n => G (n + 1) x - ρ) := by
                    intro x
                    simp_rw [hq]
                    exact summable_sum fun s' _ => (hvsum s').mul_left _
                  have hdQ : ∀ x, diffQ P σ c0 x = c0 x.1 x.2 - ρ + ∑ s', P x.1 x.2 s' * V s' := by
                    intro x
                    have e : diffQ P σ c0 x = ∑' n, (G n x - ρ) := by
                      unfold diffQ
                      simp only [hρs, hG]
                    have hs : Summable (fun n => G n x - ρ) := (summable_nat_add_iff 1).mp (hqsum x)
                    rw [e, hs.tsum_eq_zero_add]
                    simp_rw [hq]
                    rw [Summable.tsum_finsetSum (fun s' _ => (hvsum s').mul_left _)]
                    simp only [hG, pow_zero, Matrix.one_mulVec, hV]
                    congr 1
                    exact Finset.sum_congr rfl fun s' _ => tsum_mul_left
                  refine ⟨V, hdQ, fun s => ?_⟩
                  have hσ1 : ∑ a, σ s a = 1 := (hπ0 s).2
                  have hV0 : V s = v 0 s + ∑' n, v (n + 1) s := (hvsum s).tsum_eq_zero_add
                  have hv1 : ∀ n, v (n + 1) s = ∑ u, M s u * v n u := by
                    intro n
                    simp only [hv, pow_succ', ← Matrix.mulVec_mulVec, mul_sub, Finset.sum_sub_distrib,
                      ← Finset.sum_mul, hMrow', one_mul]
                    simp only [Matrix.mulVec, dotProduct]
                  simp_rw [hv1] at hV0
                  rw [Summable.tsum_finsetSum (fun u _ => (hvsum u).mul_left _)] at hV0
                  simp_rw [(hvsum _).tsum_mul_left] at hV0
                  rw [hV0, Finset.sum_congr rfl (fun a _ => by rw [hdQ (s, a)])]
                  simp only [hv, pow_zero, Matrix.one_mulVec, hr, InducedReward, mul_add, mul_sub,
                    Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hσ1, one_mul, Finset.mul_sum]
                  simp only [hM, stateMatrix, Matrix.of_apply, InducedTransition, Finset.sum_mul]
                  rw [Finset.sum_comm (f := fun a s' => σ s a * (P s a s' * V s'))]
                  congr 1
                  exact Finset.sum_congr rfl fun s' _ => Finset.sum_congr rfl fun a _ => by rw [mul_assoc]; rfl
                obtain ⟨V, hQ1, hQ2⟩ := hPoisson
                set Q := diffQ P σ c0 with hQ
                set ψ : S → ℝ := fun s => ∑ a, Q (s, a) * (σ' s a - σ s a) + h s (σ' s) - h s (σ s) with hψ
                have hPDL : avgCost P σ' c1 s₀ - avgCost P σ c0 s₀ = ∑ s, ν' s * ψ s := by
                  have hψ' : ∀ s, ψ s = InducedReward σ' c1 s - ρ
                      + ∑ s', stateMatrix P σ' s s' * V s' - V s := by
                    intro s
                    have hσ'1 : ∑ a, σ' s a = 1 := (hπ1 s).2
                    have e2 : ∑ a, Q (s, a) * σ s a = V s := by
                      rw [← hQ2 s]; congr 1; ext a; ring
                    have e1 : ∑ a, Q (s, a) * σ' s a = ∑ a, σ' s a * c s a + h s (σ s) - ρ
                        + ∑ s', stateMatrix P σ' s s' * V s' := by
                      have : ∀ a, Q (s, a) * σ' s a = σ' s a * c s a + h s (σ s) * σ' s a - ρ * σ' s a
                          + ∑ s', σ' s a * P s a s' * V s' := by
                        intro a
                        rw [hQ1]
                        simp only [hc0]
                        rw [add_mul, Finset.sum_mul]
                        have : ∑ i, P (s, a).1 (s, a).2 i * V i * σ' s a = ∑ s', σ' s a * P s a s' * V s' := by
                          congr 1; ext i; ring
                        rw [this]; ring
                      rw [Finset.sum_congr rfl (fun a _ => this a)]
                      simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hσ'1]
                      rw [Finset.sum_comm]
                      simp only [stateMatrix, Matrix.of_apply, InducedTransition, Finset.sum_mul]
                      ring
                    have hsplit : ∑ a, Q (s, a) * (σ' s a - σ s a)
                        = ∑ a, Q (s, a) * σ' s a - ∑ a, Q (s, a) * σ s a := by
                      rw [← Finset.sum_sub_distrib]; congr 1; ext a; ring
                    have hr1 : InducedReward σ' c1 s = ∑ a, σ' s a * c s a + h s (σ' s) := by
                      simp only [InducedReward, hc1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hσ'1,
                        one_mul]
                    simp only [hψ]
                    rw [hsplit, e1, e2, hr1]
                    ring
                  simp_rw [hψ']
                  have hstat : ∀ s', ∑ s, ν' s * stateMatrix P σ' s s' = ν' s' := by
                    intro s'
                    have := congrFun hν'.2 s'
                    simpa [Matrix.vecMul, dotProduct] using this
                  have hν'1 : ∑ s, ν' s = 1 := hν'.1.2
                  have hdouble : ∑ s, ν' s * ∑ s', stateMatrix P σ' s s' * V s' = ∑ s', ν' s' * V s' := by
                    simp_rw [Finset.mul_sum]
                    rw [Finset.sum_comm]
                    congr 1; ext s'
                    rw [← hstat s', Finset.sum_mul]
                    congr 1; ext s; ring
                  have : ∑ s, ν' s * (InducedReward σ' c1 s - ρ + ∑ s', stateMatrix P σ' s s' * V s' - V s)
                      = ∑ s, ν' s * InducedReward σ' c1 s - ρ * ∑ s, ν' s
                        + ∑ s, ν' s * ∑ s', stateMatrix P σ' s s' * V s' - ∑ s, ν' s * V s := by
                    simp only [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
                    congr 1; congr 1; congr 1
                    exact Finset.sum_congr rfl (fun s _ => by ring)
                  rw [this, hdouble, hν'1, hρ', hρs]
                  ring
                exact hPDL
              have hpinsker : ∀ (δ : S × A → ℝ) (s : S) (x q : A → ℝ) (L : ℝ), 0 < L → (∀ a, 0 ≤ x a) →
                  ∑ a, x a = 1 → (∀ a, 0 < q a) → ∑ a, q a = 1 →
                  -(∑ a, δ (s, a) * (x a - q a)) - kl x q / L ≤ L * span δ ^ 2 / 8 := by
                intro δ s x q L hL hx hx1 hq hq1
                suffices key : ∀ (v : A → ℝ) (lo hi : ℝ), (∀ a, lo ≤ v a ∧ v a ≤ hi) →
                    -(∑ a, v a * (x a - q a)) - kl x q / L ≤ L * (hi - lo) ^ 2 / 8 by
                  exact key (fun a => δ (s, a)) (⨅ i, δ i) (⨆ i, δ i) (fun a =>
                    ⟨ciInf_le (Set.finite_range δ).bddBelow (s, a), le_ciSup (Set.finite_range δ).bddAbove (s, a)⟩)
                intro v lo hi hv
                have hA : Nonempty A := by
                  by_contra hne; rw [not_nonempty_iff] at hne; simp at hx1
                -- Gibbs
                have gibbs : ∀ f : A → ℝ, ∑ a, x a * f a - kl x q ≤ Real.log (∑ a, q a * Real.exp (f a)) := by
                  intro f
                  set Z := ∑ a, q a * Real.exp (f a) with hZdef
                  have hZ : 0 < Z := Finset.sum_pos (fun a _ => mul_pos (hq a) (Real.exp_pos _)) Finset.univ_nonempty
                  have per : ∀ a, x a * f a - x a * Real.log (x a / q a) - x a * Real.log Z
                      ≤ q a * Real.exp (f a) / Z - x a := by
                    intro a
                    rcases (hx a).eq_or_lt with h0 | h0
                    · rw [← h0]; simp; exact div_nonneg (mul_pos (hq a) (Real.exp_pos _)).le hZ.le
                    · have hqa := hq a
                      have hy : 0 < q a * Real.exp (f a) / (x a * Z) := by positivity
                      have l := Real.log_le_sub_one_of_pos hy
                      rw [Real.log_div (mul_pos hqa (Real.exp_pos _)).ne' (mul_pos h0 hZ).ne', Real.log_mul (hq a).ne' (Real.exp_pos _).ne',
                        Real.log_exp, Real.log_mul h0.ne' hZ.ne'] at l
                      have l2 := mul_le_mul_of_nonneg_left l h0.le
                      rw [Real.log_div h0.ne' (hq a).ne']
                      have e : x a * (q a * Real.exp (f a) / (x a * Z) - 1) = q a * Real.exp (f a) / Z - x a := by
                        field_simp
                      rw [e] at l2
                      linear_combination l2
                  have hs := Finset.sum_le_sum fun a (_ : a ∈ Finset.univ) => per a
                  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
                    ← Finset.sum_mul, hx1, ← hZdef, div_self hZ.ne'] at hs
                  unfold kl
                  linarith
                letI : MeasurableSpace A := ⊤
                haveI : MeasurableSingletonClass A := ⟨fun _ => trivial⟩
                set μq : Measure A := ∑ a, ENNReal.ofReal (q a) • Measure.dirac a with hμq
                have hint : ∀ g : A → ℝ, ∫ y, g y ∂μq = ∑ a, q a * g a := by
                  intro g
                  rw [hμq, integral_finset_sum_measure]
                  · congr 1; ext a
                    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hq a).le, smul_eq_mul]
                  · intro a _
                    exact (Integrable.of_finite (μ := Measure.dirac a)).smul_measure ENNReal.ofReal_ne_top
                haveI : IsProbabilityMeasure μq := by
                  constructor
                  rw [hμq, Measure.coe_finsetSum, Finset.sum_apply]
                  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
                  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ => (hq a).le), hq1, ENNReal.ofReal_one]
                have hsg := ProbabilityTheory.hasSubgaussianMGF_of_mem_Icc (μ := μq) (X := fun a => -L * v a) (a := -L * hi)
                  (b := -L * lo) (Measurable.of_discrete).aemeasurable
                  (ae_of_all _ fun a => ⟨by linear_combination mul_le_mul_of_nonneg_left (hv a).2 hL.le, by linear_combination mul_le_mul_of_nonneg_left (hv a).1 hL.le⟩)
                have hm := hsg.mgf_le 1
                unfold ProbabilityTheory.mgf at hm
                rw [hint, hint] at hm
                have hB : ((((‖-L * lo - -L * hi‖₊ / 2) ^ 2 : NNReal)) : ℝ) * 1 ^ 2 / 2 = L ^ 2 * (hi - lo) ^ 2 / 8 := by
                  simp only [NNReal.coe_pow, NNReal.coe_div, coe_nnnorm, Real.norm_eq_abs, NNReal.coe_ofNat]
                  rw [div_pow, sq_abs]; ring
                rw [hB] at hm
                set m := ∑ a, q a * (-L * v a) with hmdef
                have e : ∀ a, q a * Real.exp (1 * (fun ω => -L * v ω - m) a)
                    = (q a * Real.exp (-L * v a)) * Real.exp (-m) := by
                  intro a; simp only [one_mul]; rw [sub_eq_add_neg, Real.exp_add]; ring
                simp only [e, ← Finset.sum_mul] at hm
                have hS : ∑ a, q a * Real.exp (-L * v a) ≤ Real.exp (L ^ 2 * (hi - lo) ^ 2 / 8 + m) := by
                  rw [Real.exp_add]
                  have := Real.exp_pos (-m)
                  rw [Real.exp_neg] at hm
                  have h2 := mul_le_mul_of_nonneg_right hm (Real.exp_pos m).le
                  rwa [mul_assoc, inv_mul_cancel₀ (Real.exp_pos m).ne', mul_one] at h2
                have hSpos : 0 < ∑ a, q a * Real.exp (-L * v a) :=
                  Finset.sum_pos (fun a _ => mul_pos (hq a) (Real.exp_pos _)) Finset.univ_nonempty
                have hlog := (Real.log_le_log hSpos hS).trans_eq (Real.log_exp _)
                have g := (gibbs (fun a => -L * v a)).trans hlog
                have e1 : ∑ a, x a * (-L * v a) = -L * ∑ a, v a * x a := by
                  rw [Finset.mul_sum]; congr 1; ext a; ring
                have e2 : m = -L * ∑ a, v a * q a := by
                  rw [hmdef, Finset.mul_sum]; congr 1; ext a; ring
                have e3 : ∑ a, v a * (x a - q a) = ∑ a, v a * x a - ∑ a, v a * q a := by
                  rw [← Finset.sum_sub_distrib]; congr 1; ext a; ring
                rw [e1, e2] at g
                rw [e3, ← mul_le_mul_iff_of_pos_left hL]
                have e4 : L * (-(∑ a, v a * x a - ∑ a, v a * q a) - kl x q / L)
                    = -L * ∑ a, v a * x a - kl x q + L * ∑ a, v a * q a := by field_simp; ring
                rw [e4]
                linear_combination g
              -- (1) Lemma 5 (per sample, per state)
              have h5 : ∀ ξ s,
                  (avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀
                    - avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀) / (1 - Γ)
                  ≤ ∑ a, Qhat k ξ (s, a) * (π (k + 1) ξ s a - π k ξ s a)
                      + h s (π (k + 1) ξ s) - h s (π k ξ s)
                      + kl (π (k + 1) ξ s) (π k ξ s) / lam k
                      + lam k * span (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ)) := by
                intro ξ s
                obtain ⟨tmix, hm⟩ := hmix
                obtain ⟨ν1, hν1, -⟩ := hm (π (k + 1) ξ) (fun s => hpol (k + 1) ξ s)
                have hpd := hpdlgen (π (k + 1) ξ) (π k ξ) ν1 (fun s => hpol (k + 1) ξ s) (fun s => hpol k ξ s) hν1
                have hν1g : ∀ s, 1 - Γ ≤ ν1 s := hΓν _ (fun s => hpol (k + 1) ξ s) ν1 hν1
                have hν1sum : ∑ s, ν1 s = 1 := hν1.1.2
                -- w ≤ 0 from the three-point inequality at p = π k
                have hw0 : ∀ s', ∑ a, Qhat k ξ (s', a) * (π (k + 1) ξ s' a - π k ξ s' a)
                      + h s' (π (k + 1) ξ s') - h s' (π k ξ s') + kl (π (k + 1) ξ s') (π k ξ s') / lam k ≤ 0 := by
                  intro s'
                  have t := tp3 (h s') (lam k) (fun a => Qhat k ξ (s', a)) (π k ξ s') (π (k + 1) ξ s') (hconv s')
                    hlk.le (hpos k (by omega) ξ s') (hpos (k + 1) le_rfl ξ s') (hpol (k + 1) ξ s').2
                    ((hiter ξ).2 k s').2 (π k ξ s') (hpol k ξ s').1 (hpol k ξ s').2
                  have kqq : kl (π k ξ s') (π k ξ s') = 0 := by
                    unfold kl; refine Finset.sum_eq_zero fun a _ => ?_
                    rw [div_self (hpos k (by omega) ξ s' a).ne', Real.log_one, mul_zero]
                  have knn := klnn (π k ξ s') (π (k + 1) ξ s') (hpol k ξ s').1 (hpos (k + 1) le_rfl ξ s')
                    (hpol k ξ s').2 (hpol (k + 1) ξ s').2
                  rw [kqq] at t
                  have hω0 : 0 ≤ 1 + lam k * ω := by have := mul_pos hlk hω; linarith
                  have : 0 ≤ (1 + lam k * ω) * kl (π k ξ s') (π (k + 1) ξ s') := mul_nonneg hω0 knn
                  have e : lam k * (∑ a, Qhat k ξ (s', a) * (π (k + 1) ξ s' a - π k ξ s' a)
                      + h s' (π (k + 1) ξ s') - h s' (π k ξ s') + kl (π (k + 1) ξ s') (π k ξ s') / lam k)
                      = lam k * (∑ a, Qhat k ξ (s', a) * (π (k + 1) ξ s' a - π k ξ s' a)
                      + h s' (π (k + 1) ξ s') - h s' (π k ξ s')) + kl (π (k + 1) ξ s') (π k ξ s') := by
                    field_simp
                  have : lam k * (∑ a, Qhat k ξ (s', a) * (π (k + 1) ξ s' a - π k ξ s' a)
                      + h s' (π (k + 1) ξ s') - h s' (π k ξ s') + kl (π (k + 1) ξ s') (π k ξ s') / lam k) ≤ 0 := by
                    rw [e]; linarith
                  by_contra hc
                  push_neg at hc
                  have := mul_pos hlk hc
                  linarith
                -- u ≤ w + e by the Pinsker-type bound
                have hu : ∀ s', ∑ a, diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s', a)
                        * (π (k + 1) ξ s' a - π k ξ s' a) + h s' (π (k + 1) ξ s') - h s' (π k ξ s')
                      ≤ (∑ a, Qhat k ξ (s', a) * (π (k + 1) ξ s' a - π k ξ s' a)
                        + h s' (π (k + 1) ξ s') - h s' (π k ξ s') + kl (π (k + 1) ξ s') (π k ξ s') / lam k)
                        + lam k * span (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / 8 := by
                  intro s'
                  have pk := hpinsker (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) s' (π (k + 1) ξ s') (π k ξ s')
                    (lam k) hlk (hpol (k + 1) ξ s').1 (hpol (k + 1) ξ s').2 (hpos k (by omega) ξ s')
                    (hpol k ξ s').2
                  have e : ∑ a, Qhat k ξ (s', a) * (π (k + 1) ξ s' a - π k ξ s' a)
                      = ∑ a, diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s', a)
                        * (π (k + 1) ξ s' a - π k ξ s' a)
                      + ∑ a, (Qhat k ξ (s', a) - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s', a))
                        * (π (k + 1) ξ s' a - π k ξ s' a) := by
                    rw [← Finset.sum_add_distrib]; congr 1; ext a; ring
                  rw [e]; linarith
                have hE : 0 ≤ lam k * span (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 :=
                  mul_nonneg hlk.le (sq_nonneg _)
                generalize lam k * span (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 = E at hu hE ⊢
                obtain ⟨w, hw⟩ : ∃ w : S → ℝ, ∀ s', w s' = ∑ a, Qhat k ξ (s', a) * (π (k + 1) ξ s' a - π k ξ s' a)
                      + h s' (π (k + 1) ξ s') - h s' (π k ξ s') + kl (π (k + 1) ξ s') (π k ξ s') / lam k :=
                  ⟨_, fun _ => rfl⟩
                simp only [← hw] at hu hw0 ⊢
                rw [hpd]
                have h1 : ∑ s', ν1 s' * (∑ a, diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s', a)
                        * (π (k + 1) ξ s' a - π k ξ s' a) + h s' (π (k + 1) ξ s') - h s' (π k ξ s'))
                    ≤ ∑ s', ν1 s' * (w s' + E / 8) :=
                  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonneg_left (hu s') (hν1.1.1 s')
                have h2 : ∑ s', ν1 s' * (w s' + E / 8) = ∑ s', ν1 s' * w s' + E / 8 := by
                  simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hν1sum, one_mul]
                have h3 : ∑ s', ν1 s' * w s' ≤ ∑ s', (1 - Γ) * w s' :=
                  Finset.sum_le_sum fun s' _ => mul_le_mul_of_nonpos_right (hν1g s') (hw0 s')
                have h4 : ∑ s', (1 - Γ) * w s' ≤ (1 - Γ) * w s := by
                  rw [← Finset.mul_sum]
                  refine mul_le_mul_of_nonneg_left ?_ hΓpos.le
                  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
                  have : ∑ s' ∈ Finset.univ.erase s, w s' ≤ 0 := Finset.sum_nonpos fun s' _ => hw0 s'
                  linarith
                rw [div_le_iff₀ hΓpos]
                have e : (w s + E / (8 * (1 - Γ))) * (1 - Γ) = (1 - Γ) * w s + E / 8 := by
                  field_simp
                rw [e]
                linarith

              -- (3) performance difference at the comparator
              have hpdl : ∀ ξ,
                  avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀
                    - avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀
                  = ∑ s, νstar s * (∑ a, diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s, a)
                        * (πstar s a - π k ξ s a) + h s (πstar s) - h s (π k ξ s)) :=
                fun ξ => hpdlgen πstar (π k ξ) νstar hπstar (fun s => hpol k ξ s) hνstar
              have hpt : ∀ ξ, span (fun x => μ[fun ξ' => Qhat k ξ' x | ℱ k] ξ
                    - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ≤ bias →
                  (avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀
                        - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
                      + (1 / lam k + ω) * stationaryKL νstar (π (k + 1) ξ) πstar
                  ≤ (Γ * (avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀
                          - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
                        + stationaryKL νstar (π k ξ) πstar / lam k)
                    + ((∑ s, νstar s * ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ)
                          * (πstar s a - π k ξ s a)) + bias
                      + lam k * span (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ))) := by
                intro ξ hξ
                have hw : ∀ s, ∑ a, Qhat k ξ (s, a) * (π (k + 1) ξ s a - π k ξ s a)
                      + h s (π (k + 1) ξ s) - h s (π k ξ s) + kl (π (k + 1) ξ s) (π k ξ s) / lam k
                    ≤ ∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a) + h s (πstar s) - h s (π k ξ s)
                      + kl (πstar s) (π k ξ s) / lam k - (1 / lam k + ω) * kl (πstar s) (π (k + 1) ξ s) := by
                  intro s
                  have t := htp ξ s
                  have split : ∑ a, Qhat k ξ (s, a) * (π (k + 1) ξ s a - π k ξ s a)
                      = ∑ a, Qhat k ξ (s, a) * (π (k + 1) ξ s a - πstar s a)
                        + ∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a) := by
                    rw [← Finset.sum_add_distrib]; congr 1; ext a; ring
                  rw [split]
                  generalize ∑ a, Qhat k ξ (s, a) * (π (k + 1) ξ s a - πstar s a) = X at t ⊢
                  generalize ∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a) = Y
                  generalize kl (π (k + 1) ξ s) (π k ξ s) = K at t ⊢
                  generalize kl (πstar s) (π k ξ s) = Ks at t ⊢
                  generalize kl (πstar s) (π (k + 1) ξ s) = K' at t ⊢
                  generalize h s (π (k + 1) ξ s) = H1 at t ⊢
                  generalize h s (πstar s) = Hs at t ⊢
                  have e : K / lam k - Ks / lam k + (1 / lam k + ω) * K' + X + H1 - Hs
                      = (lam k * (X + H1 - Hs) + K - (Ks - (1 + lam k * ω) * K')) / lam k := by
                    field_simp; ring
                  have : (lam k * (X + H1 - Hs) + K - (Ks - (1 + lam k * ω) * K')) / lam k ≤ 0 :=
                    div_nonpos_of_nonpos_of_nonneg (by linarith) hlk.le
                  linarith
                have hsum1 : (avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀
                    - avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀) / (1 - Γ)
                    ≤ ∑ s, νstar s * (∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a) + h s (πstar s)
                        - h s (π k ξ s) + kl (πstar s) (π k ξ s) / lam k
                        - (1 / lam k + ω) * kl (πstar s) (π (k + 1) ξ s))
                      + lam k * span (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ)) := by
                  have h5ξ := h5 ξ
                  generalize lam k * span (fun x => Qhat k ξ x
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ)) = E
                    at h5ξ ⊢
                  calc _ = ∑ s, νstar s * ((avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀
                        - avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀) / (1 - Γ)) := by
                          rw [← Finset.sum_mul, hνsum, one_mul]
                    _ ≤ ∑ s, νstar s * ((∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a) + h s (πstar s)
                        - h s (π k ξ s) + kl (πstar s) (π k ξ s) / lam k
                        - (1 / lam k + ω) * kl (πstar s) (π (k + 1) ξ s)) + E) :=
                          Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
                            (by have := h5ξ s; have := hw s; linarith) (hνnn s)
                    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hνsum, one_mul]
                have hsplit : ∀ s, ∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a)
                    = ∑ a, diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s, a) * (πstar s a - π k ξ s a)
                      + ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) * (πstar s a - π k ξ s a)
                      + ∑ a, (μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s, a)) * (πstar s a - π k ξ s a) := by
                  intro s
                  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; congr 1; ext a; ring
                have hN2 : ∑ s, νstar s * ∑ a, (μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s, a)) * (πstar s a - π k ξ s a)
                    ≤ bias := by
                  calc _ ≤ ∑ s, νstar s * bias := Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left
                          ((hspan (fun x => μ[fun ξ' => Qhat k ξ' x | ℱ k] ξ
                            - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) s (πstar s) (π k ξ s)
                            (hπstar s).1 (hπstar s).2 (hpol k ξ s).1 (hpol k ξ s).2).trans hξ) (hνnn s)
                    _ = bias := by rw [← Finset.sum_mul, hνsum, one_mul]
                have hB : ∑ s, νstar s * (∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a) + h s (πstar s)
                        - h s (π k ξ s) + kl (πstar s) (π k ξ s) / lam k
                        - (1 / lam k + ω) * kl (πstar s) (π (k + 1) ξ s))
                    = (avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀
                        - avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀)
                      + (∑ s, νstar s * ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ)
                          * (πstar s a - π k ξ s a))
                      + (∑ s, νstar s * ∑ a, (μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s, a)) * (πstar s a - π k ξ s a))
                      + stationaryKL νstar (π k ξ) πstar / lam k
                      - (1 / lam k + ω) * stationaryKL νstar (π (k + 1) ξ) πstar := by
                  rw [hpdl ξ]
                  unfold stationaryKL
                  have e : ∀ s, νstar s * (∑ a, Qhat k ξ (s, a) * (πstar s a - π k ξ s a) + h s (πstar s)
                        - h s (π k ξ s) + kl (πstar s) (π k ξ s) / lam k
                        - (1 / lam k + ω) * kl (πstar s) (π (k + 1) ξ s))
                      = νstar s * (∑ a, diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s, a)
                          * (πstar s a - π k ξ s a) + h s (πstar s) - h s (π k ξ s))
                        + νstar s * ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ)
                          * (πstar s a - π k ξ s a)
                        + νstar s * ∑ a, (μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ
                          - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) (s, a)) * (πstar s a - π k ξ s a)
                        + νstar s * kl (πstar s) (π k ξ s) / lam k
                        - (1 / lam k + ω) * (νstar s * kl (πstar s) (π (k + 1) ξ s)) := by
                    intro s; rw [hsplit s]; ring
                  rw [Finset.sum_congr rfl (fun s _ => e s), Finset.sum_sub_distrib, Finset.sum_add_distrib,
                    Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_div]
                have key : ∀ x y z : ℝ, (x - z) / (1 - Γ) - Γ * (y - z) / (1 - Γ) = (x - y) / (1 - Γ) + (y - z) := by
                  intro x y z; field_simp; ring
                have := key (avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀)
                  (avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀)
                  (avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀)
                linarith
              -- integration
              have hk1 : k < k + 1 := lt_add_one k
              have hπle : ∀ j ξ s a, π j ξ s a ≤ 1 := fun j ξ s a => by
                rw [← (hpol j ξ s).2]
                exact Finset.single_le_sum (fun b _ => (hpol j ξ s).1 b) (Finset.mem_univ a)
              have hπsle : ∀ s a, πstar s a ≤ 1 := fun s a => by
                rw [← (hπstar s).2]
                exact Finset.single_le_sum (fun b _ => (hπstar s).1 b) (Finset.mem_univ a)
              have hterm : ∀ s a, Integrable (fun ξ => (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ)
                    * (πstar s a - π k ξ s a)) μ ∧
                  ∫ ξ, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ)
                    * (πstar s a - π k ξ s a) ∂μ = 0 := by
                intro s a
                have hQ : Integrable (fun ξ => Qhat k ξ (s, a)) μ := hcrit.2.1 k hk1 (s, a)
                have hgm : StronglyMeasurable[ℱ k] (fun ξ => πstar s a - π k ξ s a) :=
                  (stronglyMeasurable_const.sub (hcrit.1 k hk1.le s a).stronglyMeasurable)
                have hgm' : AEStronglyMeasurable (fun ξ => πstar s a - π k ξ s a) μ :=
                  (hgm.mono (ℱ.le k)).aestronglyMeasurable
                have hgb : ∀ᵐ ξ ∂μ, ‖πstar s a - π k ξ s a‖ ≤ 1 := by
                  refine Filter.Eventually.of_forall fun ξ => ?_
                  rw [Real.norm_eq_abs, abs_le]
                  constructor <;> linarith [hπle k ξ s a, (hpol k ξ s).1 a, hπsle s a, (hπstar s).1 a]
                have hI1 : Integrable (fun ξ => (πstar s a - π k ξ s a) * Qhat k ξ (s, a)) μ :=
                  hQ.bdd_mul hgm' hgb
                have hI2 : Integrable (fun ξ => (πstar s a - π k ξ s a)
                    * μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) μ :=
                  integrable_condExp.bdd_mul hgm' hgb
                have hce := condExp_mul_of_stronglyMeasurable_left (μ := μ) hgm hI1 hQ
                refine ⟨?_, ?_⟩
                · refine (hI1.sub hI2).congr (Filter.Eventually.of_forall fun ξ => ?_)
                  simp only [Pi.sub_apply]; ring
                · have e1 : ∫ ξ, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ)
                      * (πstar s a - π k ξ s a) ∂μ
                      = ∫ ξ, (πstar s a - π k ξ s a) * Qhat k ξ (s, a) ∂μ
                        - ∫ ξ, (πstar s a - π k ξ s a) * μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ ∂μ := by
                    rw [← integral_sub hI1 hI2]; congr 1; ext ξ; ring
                  have e2 : ∫ ξ, (πstar s a - π k ξ s a) * μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ ∂μ
                      = ∫ ξ, (πstar s a - π k ξ s a) * Qhat k ξ (s, a) ∂μ := by
                    rw [← integral_condExp (ℱ.le k) (f := fun ξ => (πstar s a - π k ξ s a) * Qhat k ξ (s, a))]
                    exact (integral_congr_ae hce).symm
                  rw [e1, e2, sub_self]
              have hN1int : Integrable (fun ξ => ∑ s, νstar s * ∑ a, (Qhat k ξ (s, a)
                  - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) * (πstar s a - π k ξ s a)) μ :=
                integrable_finsetSum _ fun s _ => (integrable_finsetSum _ fun a _ => (hterm s a).1).const_mul _
              have hN1 : ∫ ξ, (∑ s, νstar s * ∑ a, (Qhat k ξ (s, a)
                  - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) * (πstar s a - π k ξ s a)) ∂μ = 0 := by
                rw [integral_finsetSum _ fun s _ => (integrable_finsetSum _ fun a _ => (hterm s a).1).const_mul _]
                refine Finset.sum_eq_zero fun s _ => ?_
                rw [integral_const_mul, integral_finsetSum _ fun a _ => (hterm s a).1]
                simp [fun a => (hterm s a).2]
              have hVint : Integrable (fun ξ => span (fun x => Qhat k ξ x
                  - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2) μ := (hvar.2 k hk1).1
              have hV : ∫ ξ, span (fun x => Qhat k ξ x
                  - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 ∂μ ≤ σ ^ 2 := by
                rw [← integral_condExp (ℱ.le k)]
                calc _ ≤ ∫ _ξ, σ ^ 2 ∂μ := integral_mono_ae integrable_condExp (integrable_const _) (hvar.2 k hk1).2
                  _ = σ ^ 2 := by simp
              have hEint : Integrable (fun ξ => lam k * span (fun x => Qhat k ξ x
                  - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ))) μ :=
                (hVint.const_mul _).div_const _
              have hE : ∫ ξ, lam k * span (fun x => Qhat k ξ x
                  - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ)) ∂μ
                  ≤ lam k * σ ^ 2 / (8 * (1 - Γ)) := by
                rw [integral_div, integral_const_mul]
                gcongr
              have hLint : Integrable (fun ξ => (avgCost P (π (k + 1) ξ) (fun s a => c s a + h s (π (k + 1) ξ s)) s₀
                        - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
                      + (1 / lam k + ω) * stationaryKL νstar (π (k + 1) ξ) πstar) μ :=
                (((hintρ (k + 1) le_rfl).sub (integrable_const _)).div_const _).add
                  ((hintD (k + 1) le_rfl).const_mul _)
              have hRint : Integrable (fun ξ => Γ * (avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀
                          - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
                        + stationaryKL νstar (π k ξ) πstar / lam k) μ :=
                ((((hintρ k (by omega)).sub (integrable_const _)).const_mul Γ).div_const _).add
                  ((hintD k (by omega)).div_const _)
              have hNb : Integrable (fun ξ => (∑ s, νstar s * ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) * (πstar s a - π k ξ s a)) + bias) μ := hN1int.add (integrable_const bias)
              have hX : Integrable (fun ξ => (∑ s, νstar s * ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) * (πstar s a - π k ξ s a)) + bias + lam k * span (fun x => Qhat k ξ x - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ))) μ := hNb.add hEint
              have hae := hcrit.2.2.1 k hk1
              calc _ ≤ ∫ ξ, ((Γ * (avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀
                          - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
                        + stationaryKL νstar (π k ξ) πstar / lam k) + ((∑ s, νstar s * ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) * (πstar s a - π k ξ s a)) + bias + lam k * span (fun x => Qhat k ξ x - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ)))) ∂μ := by
                    refine integral_mono_ae hLint (hRint.add hX) ?_
                    filter_upwards [hae] with ξ hξ
                    exact hpt ξ hξ
                _ = (∫ ξ, (Γ * (avgCost P (π k ξ) (fun s a => c s a + h s (π k ξ s)) s₀
                          - avgCost P πstar (fun s a => c s a + h s (πstar s)) s₀) / (1 - Γ)
                        + stationaryKL νstar (π k ξ) πstar / lam k) ∂μ) + ((∫ ξ, (∑ s, νstar s * ∑ a, (Qhat k ξ (s, a) - μ[fun ξ' => Qhat k ξ' (s, a) | ℱ k] ξ) * (πstar s a - π k ξ s a)) ∂μ + bias) + ∫ ξ, lam k * span (fun x => Qhat k ξ x - diffQ P (π k ξ) (fun s a => c s a + h s (π k ξ s)) x) ^ 2 / (8 * (1 - Γ)) ∂μ) := by
                    rw [integral_add hRint hX, integral_add hNb hEint, integral_add hN1int (integrable_const bias)]
                    simp
                _ ≤ _ := by rw [hN1]; linarith
