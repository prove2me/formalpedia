-- Prove2me | solution 1 for cramerLadderRootFromCriticalPotentialMomentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T16:42:36.87216+00:00
-- url     : https://prove2.me/submissions/25d2df1f-06f1-4dba-8dfc-8239caa04e4d

import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal Topology
set_option autoImplicit false

theorem solution
    (K : ℝ → Measure ℝ) (hK : Measurable K)
    (U : Measure ℝ)
    (hU : ∀ B : Set ℝ, MeasurableSet B →
      U B = ∫⁻ t in Ici (0:ℝ), K t B ∂volume)
    (κ : ℝ → ℝ) (a : ℝ)
    (hFinite : ∀ h : ℝ, 0 < h →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-(a+h)*y)) ∂U) ≠ ⊤)
    (hInfinite : (∫⁻ y, ENNReal.ofReal (Real.exp (-a*y)) ∂U) = ⊤)
    (hKernel : ∀ t : ℝ, 0 ≤ t → ∀ θ : ℝ, a ≤ θ →
      (∫⁻ y, ENNReal.ofReal (Real.exp (-θ*y)) ∂K t) =
        ENNReal.ofReal (Real.exp (-t*κ θ))) :
    κ a = 0 ∧ ∀ h : ℝ, 0 < h → 0 < κ (a+h) := by
  let W := volume.restrict (Ici (0:ℝ))
  let F (θ y : ℝ) := ENNReal.ofReal (Real.exp (-θ*y))
  have hF (θ : ℝ) : Measurable (F θ) := by unfold F; fun_prop
  have hU' : U = W.bind K := by
    apply Measure.ext
    intro B hB
    rw [hU B hB,Measure.bind_apply hB hK.aemeasurable]
  have hLT (θ : ℝ) (hθ : a ≤ θ) :
      (∫⁻ y, F θ y ∂U) = ∫⁻ t, ENNReal.ofReal (Real.exp (-t*κ θ)) ∂W := by
    rw [hU',Measure.lintegral_bind hK.aemeasurable (hF θ).aemeasurable]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici (μ := volume)] with t ht
    exact hKernel t ht θ hθ
  have hPos (h : ℝ) (hh : 0 < h) : 0 < κ (a+h) := by
    by_contra hn
    have he := hLT (a+h) (le_add_of_nonneg_right hh.le)
    have hf := hFinite h hh
    change (∫⁻ y, F (a+h) y ∂U) ≠ ⊤ at hf
    rw [he] at hf
    have h1 : (∫⁻ _ : ℝ, (1:ENNReal) ∂W) = ⊤ := by
      simp [W,Measure.restrict_apply_univ]
    apply hf
    apply top_unique
    rw [← h1]
    apply lintegral_mono_ae
    filter_upwards [ae_restrict_mem measurableSet_Ici (μ := volume)] with t ht
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp (mul_nonneg_of_nonpos_of_nonpos
      (neg_nonpos.mpr ht) (le_of_not_gt hn)))
  have hNonpos : κ a ≤ 0 := by
    by_contra hh
    have hn := lt_of_not_ge hh
    have hInf := hInfinite
    change (∫⁻ y, F a y ∂U) = ⊤ at hInf
    rw [hLT a le_rfl] at hInf
    let D (t : ℝ) := Real.exp (-t*κ a)
    have hI : Integrable D W := by
      have hEq : D = (fun t => Real.exp (-(κ a)*t)) := by funext t; simp [D,mul_comm]
      rw [hEq]
      exact (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
        (integrableOn_exp_mul_Ioi (neg_neg_of_pos hn) 0)
    have hFini := (hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall (fun t => Real.exp_nonneg (-(t:ℝ)*κ a)))).mp hI.2
    exact hFini.ne hInf
  have hUpper : (∫⁻ y, F a y ∂(K 1)) ≤ 1 := by
    let ε (n : ℕ) : ℝ := ((n:ℝ)+1)⁻¹
    have hε (n : ℕ) : 0 < ε n := by unfold ε; positivity
    have hε0 : Tendsto ε atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
    have hlim (y : ℝ) : Tendsto (fun n => F (a+ε n) y) atTop (𝓝 (F a y)) := by
      have hC : Continuous (fun h : ℝ => F (a+h) y) :=
        ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa only [Function.comp_def,add_zero] using (hC.tendsto 0).comp hε0
    calc
      _ = ∫⁻ y, liminf (fun n => F (a+ε n) y) atTop ∂(K 1) :=
        lintegral_congr (fun y => (hlim y).liminf_eq.symm)
      _ ≤ liminf (fun n => ∫⁻ y, F (a+ε n) y ∂(K 1)) atTop :=
        lintegral_liminf_le (fun n => hF (a+ε n))
      _ ≤ 1 := by
        apply le_trans (liminf_le_limsup (by isBoundedDefault) (by isBoundedDefault))
        refine limsup_le_of_le (by isBoundedDefault) ?_
        apply Eventually.of_forall
        intro n
        change (∫⁻ y, ENNReal.ofReal (Real.exp (-(a+ε n)*y)) ∂K 1) ≤ 1
        rw [hKernel 1 zero_le_one (a+ε n) (le_add_of_nonneg_right (hε n).le),
          ← ENNReal.ofReal_one,neg_mul,one_mul]
        exact ENNReal.ofReal_le_ofReal (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hPos _ (hε n)).le))
  change (∫⁻ y, ENNReal.ofReal (Real.exp (-a*y)) ∂K 1) ≤ 1 at hUpper
  rw [hKernel 1 zero_le_one a le_rfl,← ENNReal.ofReal_one,neg_mul,one_mul] at hUpper
  have h := (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp hUpper
  have hNonneg := neg_nonpos.mp (Real.exp_le_one_iff.mp h)
  exact ⟨le_antisymm hNonpos hNonneg,hPos⟩
