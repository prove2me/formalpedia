-- Prove2me | solution 1 for SeqDiagnosis.BeliefRecon.Supplement.value_mono
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:09.803814+00:00
-- url     : https://prove2.me/submissions/3fb27884-4ea3-4c76-a651-25d25bfbf5a5

import Mathlib
import Definitions.hex_c9.hex_4b.Def_SeqDiagnosis_BeliefRecon_Supplement_Value

open SeqDiagnosis
open SeqDiagnosis.BeliefRecon
open SeqDiagnosis.BeliefRecon.Supplement

/-- Proof of Theorem 2, p. ec13: `V_t ≤ V_{t+1}` on `Sᴺ`, hence `Γ_{i(t-1)} ⊆ Γ_{it}`. -/
theorem solution {Y : Type*} [MeasurableSpace Y] {N p : ℕ}
    (M : Model Y N p) (hS : M.Standing) (hETM : M.ETM)
    (C : Costs N) (hC : C.Standing) (T : ℕ) :
    (∀ t : ℕ, t < T → ∀ q ∈ stdSimplex ℝ (Fin (N + 1)),
      value M C T t q ≤ value M C T (t + 1) q) ∧
    (∀ (i : Fin (N + 1)) (t : ℕ), t + 1 ≤ T → Gamma M C T t i ⊆ Gamma M C T (t + 1) i) := by
      classical
      obtain ⟨hfm, hf0, hint0, hexp⟩ := hS
      obtain ⟨ha, hc⟩ := hC
      have hfpos : ∀ i y, 0 < M.f i y := by
        intro i y
        refine Fin.cases (hf0 y) (fun j => ?_) i
        rw [hETM j y]
        exact mul_pos (hf0 y) (Real.exp_pos _)
      have hfi0 : MeasureTheory.Integrable (M.f 0) M.μ := by
        by_contra hcon
        rw [MeasureTheory.integral_undef hcon] at hint0
        exact zero_ne_one hint0
      have hfi : ∀ i, MeasureTheory.Integrable (M.f i) M.μ := by
        intro i
        refine Fin.cases hfi0 (fun j => ?_) i
        have h1 : M.f j.succ = fun y => Real.exp (M.normConst (M.beta j)) *
            (Real.exp (M.beta j ⬝ᵥ M.h y) * M.f 0 y) := by
          funext y
          rw [hETM j y, Real.exp_add]
          ring
        rw [h1]
        exact (hexp j).const_mul _
      have hsf : MeasureTheory.SFinite M.μ := by
        have hmeas : Measurable (fun y => ENNReal.ofReal (M.f 0 y)) := (hfm 0).ennreal_ofReal
        have hfin : MeasureTheory.IsFiniteMeasure
            (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))) :=
          MeasureTheory.isFiniteMeasure_withDensity_ofReal hfi0.2
        have h2 : (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))).withDensity
            (fun y => ENNReal.ofReal (M.f 0 y))⁻¹ = M.μ := by
          apply MeasureTheory.withDensity_inv_same hmeas
          · exact Filter.Eventually.of_forall (fun y => by
              simpa using hf0 y)
          · exact Filter.Eventually.of_forall (fun y => ENNReal.ofReal_ne_top)
        rw [← h2]
        infer_instance
      have hden : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), ∀ y, 0 < ∑ i, q i * M.f i y := by
        intro q hq y
        have hnn : ∀ i ∈ Finset.univ, 0 ≤ q i * M.f i y :=
          fun i _ => mul_nonneg (hq.1 i) (hfpos i y).le
        refine lt_of_le_of_ne (Finset.sum_nonneg hnn) (fun h0 => ?_)
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm
        have : ∑ i, q i = 0 := Finset.sum_eq_zero (fun i hi => by
          rcases mul_eq_zero.1 (hz i hi) with h | h
          · exact h
          · exact absurd h (hfpos i y).ne')
        rw [hq.2] at this
        exact one_ne_zero this
      have hbayes : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), ∀ y,
          bayes M.f q y ∈ stdSimplex ℝ (Fin (N + 1)) := by
        intro q hq y
        refine ⟨fun j => div_nonneg (mul_nonneg (hq.1 j) (hfpos j y).le) (hden q hq y).le, ?_⟩
        simp only [bayes]
        rw [← Finset.sum_div, div_self (hden q hq y).ne']
      have hstopm : ∀ j, Measurable (stopValue C j) := by
        intro j
        unfold stopValue
        fun_prop
      have htermm : Measurable (termValue C) := by
        have : termValue C = Finset.univ.inf' Finset.univ_nonempty (fun j => stopValue C j) := by
          funext q
          simp [termValue, Finset.inf'_apply]
        rw [this]
        exact Finset.inf'_induction (p := fun g : (Fin (N + 1) → ℝ) → ℝ => Measurable g) _ _
          (fun g1 h1 g2 h2 => h1.inf h2) (fun j _ => hstopm j)
      have hjm : ∀ W : (Fin (N + 1) → ℝ) → ℝ, Measurable W →
          Measurable (fun z : (Fin (N + 1) → ℝ) × Y =>
            W (bayes M.f z.1 z.2) * (∑ i, z.1 i * M.f i z.2)) := by
        intro W hW
        have hs : Measurable (fun z : (Fin (N + 1) → ℝ) × Y => ∑ i, z.1 i * M.f i z.2) := by
          refine Finset.measurable_sum _ (fun i _ => ?_)
          exact ((measurable_pi_apply i).comp measurable_fst).mul ((hfm i).comp measurable_snd)
        refine (hW.comp ?_).mul hs
        refine measurable_pi_lambda _ (fun j => ?_)
        exact (((measurable_pi_apply j).comp measurable_fst).mul
          ((hfm j).comp measurable_snd)).div hs
      have hVm : ∀ k, Measurable (valueToGo M C k) := by
        intro k
        induction k with
        | zero => exact htermm
        | succ k ih =>
          have hI : Measurable (fun q : Fin (N + 1) → ℝ =>
              ∫ y, valueToGo M C k (bayes M.f q y) * (∑ i, q i * M.f i y) ∂M.μ) :=
            ((hjm _ ih).stronglyMeasurable.integral_prod_right').measurable
          have hcm : Measurable (fun q : Fin (N + 1) → ℝ => ∑ i, q i * C.c i) := by fun_prop
          exact htermm.min (hcm.add hI)
      have hterm0 : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), 0 ≤ termValue C q := by
        intro q hq
        refine Finset.le_inf' _ _ (fun j _ => ?_)
        exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) (ha i j))
      have hV0 : ∀ k, ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), 0 ≤ valueToGo M C k q := by
        intro k
        induction k with
        | zero => exact hterm0
        | succ k ih =>
          intro q hq
          refine le_min (hterm0 q hq) (add_nonneg ?_ ?_)
          · exact Finset.sum_nonneg (fun i _ => mul_nonneg (hq.1 i) (hc i))
          · exact MeasureTheory.integral_nonneg (fun y =>
              mul_nonneg (ih _ (hbayes q hq y)) (hden q hq y).le)
      have hVterm : ∀ k q, valueToGo M C k q ≤ termValue C q := by
        intro k q
        cases k with
        | zero => exact le_rfl
        | succ k => exact min_le_left _ _
      have htermA : ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), termValue C q ≤ ∑ i, C.a i 0 := by
        intro q hq
        refine (Finset.inf'_le _ (Finset.mem_univ (0 : Fin (N + 1)))).trans ?_
        refine Finset.sum_le_sum (fun i _ => ?_)
        have h1 : q i ≤ 1 := by
          rw [← hq.2]
          exact Finset.single_le_sum (fun j _ => hq.1 j) (Finset.mem_univ i)
        exact mul_le_of_le_one_left (ha i 0) h1
      have hVint : ∀ k, ∀ q ∈ stdSimplex ℝ (Fin (N + 1)), MeasureTheory.Integrable
          (fun y => valueToGo M C k (bayes M.f q y) * (∑ i, q i * M.f i y)) M.μ := by
        intro k q hq
        have hqF : MeasureTheory.Integrable (fun y => ∑ i, q i * M.f i y) M.μ :=
          MeasureTheory.integrable_finsetSum _ (fun i _ => (hfi i).const_mul _)
        refine (hqF.const_mul (∑ i, C.a i 0)).mono' ?_ ?_
        · exact ((hjm _ (hVm k)).comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        · refine Filter.Eventually.of_forall (fun y => ?_)
          have hb := hbayes q hq y
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hV0 k _ hb) (hden q hq y).le)]
          exact mul_le_mul_of_nonneg_right ((hVterm k _).trans (htermA _ hb)) (hden q hq y).le
      have hmono : ∀ k, ∀ q ∈ stdSimplex ℝ (Fin (N + 1)),
          valueToGo M C (k + 1) q ≤ valueToGo M C k q := by
        intro k
        induction k with
        | zero => exact fun q _ => hVterm 1 q
        | succ k ih =>
          intro q hq
          refine min_le_min le_rfl (add_le_add le_rfl ?_)
          refine MeasureTheory.integral_mono (hVint (k + 1) q hq) (hVint k q hq) (fun y => ?_)
          exact mul_le_mul_of_nonneg_right (ih _ (hbayes q hq y)) (hden q hq y).le
      have hmain : ∀ t : ℕ, t < T → ∀ q ∈ stdSimplex ℝ (Fin (N + 1)),
          value M C T t q ≤ value M C T (t + 1) q := by
        intro t ht q hq
        have h1 : T - t = (T - (t + 1)) + 1 := by omega
        unfold value
        rw [h1]
        exact hmono _ q hq
      refine ⟨hmain, ?_⟩
      rintro i t ht q ⟨hq, hv⟩
      refine ⟨hq, le_antisymm ?_ ?_⟩
      · exact (hVterm _ q).trans (Finset.inf'_le _ (Finset.mem_univ i))
      · rw [← hv]
        exact hmain t (by omega) q hq
