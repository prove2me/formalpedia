-- Prove2me | solution 1 for SeqDiagnosis.BeliefRecon.Supplement.gamma_convex
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:25:02.335799+00:00
-- url     : https://prove2.me/submissions/5a588343-2440-4694-9464-2a59404edc5d

import Mathlib
import Definitions.hex_c9.hex_4b.Def_SeqDiagnosis_BeliefRecon_Supplement_Value

open SeqDiagnosis
open SeqDiagnosis.BeliefRecon
open SeqDiagnosis.BeliefRecon.Supplement

/-- Proof of Theorem 2, p. ec13: every finite-horizon stopping region `Γ_{it}` is convex. -/
theorem solution {Y : Type*} [MeasurableSpace Y] {N p : ℕ}
    (M : Model Y N p) (hS : M.Standing) (hETM : M.ETM)
    (C : Costs N) (hC : C.Standing) (T : ℕ) :
    ∀ (i : Fin (N + 1)) (t : ℕ), t ≤ T → Convex ℝ (Gamma M C T t i) := by
      classical
      obtain ⟨hmeas, hf0, hint1, hexp⟩ := hS
      obtain ⟨ha, hc⟩ := hC
      have fpos : ∀ i y, 0 < M.f i y := by
        intro i y
        refine Fin.cases (hf0 y) (fun k => ?_) i
        rw [hETM k y]
        exact mul_pos (hf0 y) (Real.exp_pos _)
      have fint : ∀ i, MeasureTheory.Integrable (M.f i) M.μ := by
        intro i
        refine Fin.cases ?_ (fun k => ?_) i
        · by_contra hcon
          rw [MeasureTheory.integral_undef hcon] at hint1
          exact zero_ne_one hint1
        · have h1 := (hexp k).const_mul (Real.exp (M.normConst (M.beta k)))
          refine h1.congr (Filter.Eventually.of_forall fun y => ?_)
          simp only []
          rw [hETM k y, Real.exp_add]
          ring
      -- s-finiteness of the observation measure
      have hsf : MeasureTheory.SFinite M.μ := by
        have hm0 : Measurable (fun y => ENNReal.ofReal (M.f 0 y)) := (hmeas 0).ennreal_ofReal
        have : MeasureTheory.IsFiniteMeasure
            (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))) :=
          MeasureTheory.isFiniteMeasure_withDensity_ofReal (fint 0).2
        have hback : (M.μ.withDensity (fun y => ENNReal.ofReal (M.f 0 y))).withDensity
            (fun y => (ENNReal.ofReal (M.f 0 y))⁻¹) = M.μ := by
          apply MeasureTheory.withDensity_inv_same hm0
          · exact Filter.Eventually.of_forall fun y =>
              (ENNReal.ofReal_pos.mpr (hf0 y)).ne'
          · exact Filter.Eventually.of_forall fun y => ENNReal.ofReal_ne_top
        rw [← hback]
        infer_instance
      set S : Set (Fin (N + 1) → ℝ) := stdSimplex ℝ (Fin (N + 1)) with hSdef
      have hSconv : Convex ℝ S := convex_stdSimplex ℝ _
      have spos : ∀ q ∈ S, ∀ y, 0 < ∑ i, q i * M.f i y := by
        intro q hq y
        have hnn : ∀ i ∈ (Finset.univ : Finset (Fin (N + 1))), 0 ≤ q i * M.f i y :=
          fun i _ => mul_nonneg (hq.1 i) (fpos i y).le
        refine lt_of_le_of_ne (Finset.sum_nonneg hnn) (fun h0 => ?_)
        have hz := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h0.symm
        have hq0 : ∀ i, q i = 0 := fun i =>
          (mul_eq_zero.1 (hz i (Finset.mem_univ i))).resolve_right (fpos i y).ne'
        have := hq.2
        simp [hq0] at this
      have bmem : ∀ q ∈ S, ∀ y, bayes M.f q y ∈ S := by
        intro q hq y
        refine ⟨fun j => div_nonneg (mul_nonneg (hq.1 j) (fpos j y).le) (spos q hq y).le, ?_⟩
        simp only [bayes]
        rw [← Finset.sum_div, div_self (spos q hq y).ne']
      have slin : ∀ (q1 q2 : Fin (N + 1) → ℝ) (a b : ℝ) (g : Fin (N + 1) → ℝ),
          ∑ i, (a • q1 + b • q2) i * g i = a * ∑ i, q1 i * g i + b * ∑ i, q2 i * g i := by
        intro q1 q2 a b g
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      have term_le : ∀ j q, termValue C q ≤ stopValue C j q := fun j q =>
        Finset.inf'_le _ (Finset.mem_univ j)
      have term_nonneg : ∀ q ∈ S, 0 ≤ termValue C q := by
        intro q hq
        refine Finset.le_inf' _ _ fun j _ => ?_
        exact Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (ha i j)
      have term_bdd : ∀ q ∈ S, termValue C q ≤ ∑ i, C.a i 0 := by
        intro q hq
        refine (term_le 0 q).trans (Finset.sum_le_sum fun i _ => ?_)
        have hle : q i ≤ 1 := by
          rw [← hq.2]
          exact Finset.single_le_sum (fun k _ => hq.1 k) (Finset.mem_univ i)
        exact mul_le_of_le_one_left (ha i 0) hle
      have term_conc : ConcaveOn ℝ S (termValue C) := by
        refine ⟨hSconv, ?_⟩
        intro q1 hq1 q2 hq2 a b ha' hb' hab
        refine Finset.le_inf' _ _ fun j _ => ?_
        have h : stopValue C j (a • q1 + b • q2) = a * stopValue C j q1 + b * stopValue C j q2 :=
          slin q1 q2 a b (fun i => C.a i j)
        rw [h, smul_eq_mul, smul_eq_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left (term_le j q1) ha')
          (mul_le_mul_of_nonneg_left (term_le j q2) hb')
      have term_meas : Measurable (termValue C) := by
        have hcont : Continuous (termValue C) := by
          unfold termValue
          refine Continuous.finset_inf'_apply _ fun j _ => ?_
          unfold stopValue
          fun_prop
        exact hcont.measurable
      have bayes_meas : Measurable
          (fun z : (Fin (N + 1) → ℝ) × Y => bayes M.f z.1 z.2) := by
        refine measurable_pi_lambda _ fun j => ?_
        simp only [bayes]
        have h1 : ∀ i, Measurable (fun z : (Fin (N + 1) → ℝ) × Y => z.1 i * M.f i z.2) := fun i =>
          ((measurable_pi_apply i).comp measurable_fst).mul ((hmeas i).comp measurable_snd)
        exact (h1 j).div (Finset.measurable_sum _ fun i _ => h1 i)
      have s_meas : Measurable
          (fun z : (Fin (N + 1) → ℝ) × Y => ∑ i, z.1 i * M.f i z.2) := by
        refine Finset.measurable_sum _ fun i _ => ?_
        exact ((measurable_pi_apply i).comp measurable_fst).mul ((hmeas i).comp measurable_snd)
      have key : ∀ k : ℕ, Measurable (valueToGo M C k) ∧ (∀ q ∈ S, 0 ≤ valueToGo M C k q) ∧
          (∀ q ∈ S, valueToGo M C k q ≤ termValue C q) ∧ ConcaveOn ℝ S (valueToGo M C k) := by
        intro k
        induction k with
        | zero => exact ⟨term_meas, term_nonneg, fun q _ => le_rfl, term_conc⟩
        | succ k ih =>
          obtain ⟨hWm, hW0, hWt, hWc⟩ := ih
          set W := valueToGo M C k with hWdef
          have hjoint : Measurable (fun z : (Fin (N + 1) → ℝ) × Y =>
              W (bayes M.f z.1 z.2) * ∑ i, z.1 i * M.f i z.2) :=
            (hWm.comp bayes_meas).mul s_meas
          have hwm : Measurable (waitValue M C W) := by
            unfold waitValue
            refine Measurable.add ?_ ?_
            · exact Finset.measurable_sum _ fun i _ => (measurable_pi_apply i).mul_const _
            · exact (MeasureTheory.StronglyMeasurable.integral_prod_right'
                (ν := M.μ) hjoint.stronglyMeasurable).measurable
          have hi : ∀ q ∈ S, MeasureTheory.Integrable
              (fun y => W (bayes M.f q y) * ∑ i, q i * M.f i y) M.μ := by
            intro q hq
            have hsI : MeasureTheory.Integrable (fun y => ∑ i, q i * M.f i y) M.μ :=
              MeasureTheory.integrable_finsetSum _ fun i _ => (fint i).const_mul (q i)
            refine (hsI.const_mul (∑ i, C.a i 0)).mono'
              (hjoint.comp measurable_prodMk_left).aestronglyMeasurable
              (Filter.Eventually.of_forall fun y => ?_)
            have hb := bmem q hq y
            have hs := (spos q hq y).le
            rw [Real.norm_of_nonneg (mul_nonneg (hW0 _ hb) hs)]
            exact mul_le_mul_of_nonneg_right ((hWt _ hb).trans (term_bdd _ hb)) hs
          have hw0 : ∀ q ∈ S, 0 ≤ waitValue M C W q := by
            intro q hq
            refine add_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (hq.1 i) (hc i)) ?_
            exact MeasureTheory.integral_nonneg fun y =>
              mul_nonneg (hW0 _ (bmem q hq y)) (spos q hq y).le
          have hwc : ConcaveOn ℝ S (waitValue M C W) := by
            refine ⟨hSconv, ?_⟩
            intro q1 hq1 q2 hq2 a b ha' hb' hab
            have hq := hSconv hq1 hq2 ha' hb' hab
            simp only [smul_eq_mul]
            unfold waitValue
            rw [slin q1 q2 a b C.c]
            have hI : a * (∫ y, W (bayes M.f q1 y) * (∑ i, q1 i * M.f i y) ∂M.μ) +
                b * (∫ y, W (bayes M.f q2 y) * (∑ i, q2 i * M.f i y) ∂M.μ) ≤
                ∫ y, W (bayes M.f (a • q1 + b • q2) y) *
                  (∑ i, (a • q1 + b • q2) i * M.f i y) ∂M.μ := by
              rw [← MeasureTheory.integral_const_mul, ← MeasureTheory.integral_const_mul,
                ← MeasureTheory.integral_add ((hi q1 hq1).const_mul a) ((hi q2 hq2).const_mul b)]
              refine MeasureTheory.integral_mono
                (((hi q1 hq1).const_mul a).add ((hi q2 hq2).const_mul b)) (hi _ hq) fun y => ?_
              have hs1 := spos q1 hq1 y
              have hs2 := spos q2 hq2 y
              have hs := spos _ hq y
              have hsl := slin q1 q2 a b (fun i => M.f i y)
              try beta_reduce at hsl
              try beta_reduce
              generalize hgs : ∑ i, (a • q1 + b • q2) i * M.f i y = s at *
              generalize hgs1 : ∑ i, q1 i * M.f i y = s1 at *
              generalize hgs2 : ∑ i, q2 i * M.f i y = s2 at *
              have hbay : bayes M.f (a • q1 + b • q2) y =
                  (a * s1 / s) • bayes M.f q1 y + (b * s2 / s) • bayes M.f q2 y := by
                funext j
                simp only [bayes, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hgs
                rw [hgs, hgs1, hgs2]
                field_simp
              have hconc := hWc.2 (bmem q1 hq1 y) (bmem q2 hq2 y)
                (show 0 ≤ a * s1 / s by positivity) (show 0 ≤ b * s2 / s by positivity)
                (by rw [← add_div, ← hsl, div_self hs.ne'])
              rw [hbay]
              simp only [smul_eq_mul] at hconc
              have h3 := mul_le_mul_of_nonneg_right hconc hs.le
              refine le_trans (le_of_eq ?_) h3
              field_simp
            linarith [hI]
          refine ⟨?_, ?_, ?_, ?_⟩
          · show Measurable (fun q => min (termValue C q) (waitValue M C W q))
            exact term_meas.min hwm
          · intro q hq
            exact le_min (term_nonneg q hq) (hw0 q hq)
          · intro q _
            exact min_le_left _ _
          · exact term_conc.inf hwc
      intro i t _ q1 hq1 q2 hq2 a b ha' hb' hab
      obtain ⟨_, _, hVt, hVc⟩ := key (T - t)
      obtain ⟨hs1, hv1⟩ := hq1
      obtain ⟨hs2, hv2⟩ := hq2
      have hq := hSconv hs1 hs2 ha' hb' hab
      refine ⟨hq, le_antisymm ((hVt _ hq).trans (term_le i _)) ?_⟩
      have h : stopValue C i (a • q1 + b • q2) = a * stopValue C i q1 + b * stopValue C i q2 :=
        slin q1 q2 a b (fun k => C.a k i)
      rw [h, ← hv1, ← hv2]
      exact hVc.2 hs1 hs2 ha' hb' hab
