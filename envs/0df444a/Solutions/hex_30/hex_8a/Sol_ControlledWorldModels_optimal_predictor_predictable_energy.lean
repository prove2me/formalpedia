-- Prove2me | solution 1 for ControlledWorldModels.optimal_predictor_predictable_energy
-- status  : ACCEPTED   (prove)
-- author  : @Xeroth
-- created : 2026-11-28T18:05:31.358537+00:00
-- url     : https://prove2.me/submissions/6d25b55a-e912-4e28-8d8e-0c5de7a80bed

import Mathlib
import Definitions.hex_d2.hex_4c.Def_ControlledWorldModels_Basic

open MeasureTheory ProbabilityTheory

namespace ControlledWorldModels

theorem _root_.solution {d m : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (B : Matrix (Fin d) (Fin m) ℝ)
    (μ : Measure ((Fin d → ℝ) × (Fin m → ℝ))) (ν : Measure (Fin d → ℝ))
    (hpol : IsJointGaussianPolicy μ) (htr : IsStationaryTransition A B μ ν)
    (e : (Fin d → ℝ) → Fin d → ℝ) (he : IsAdmissible e) :
    (∃ Fstar : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ, Measurable (Function.uncurry Fstar) ∧
      (fun ω : Sample d m => Fstar (e ω.1.1) ω.1.2) =ᵐ[μ.prod ν] condPred A B μ ν e ∧
      ∀ F : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ, Measurable (Function.uncurry F) →
        loss A B μ ν e Fstar ≤ loss A B μ ν e F) ∧
    ∫⁻ ω, ENNReal.ofReal (sqNorm (e (nextState A B ω))) ∂(μ.prod ν) = ENNReal.ofReal d ∧
    predEnergy A B μ ν e ≤ ENNReal.ofReal d ∧
    (⨅ (F : (Fin d → ℝ) → (Fin m → ℝ) → Fin d → ℝ) (_ : Measurable (Function.uncurry F)),
        loss A B μ ν e F) = ENNReal.ofReal d - predEnergy A B μ ν e := by
  classical
  let obs := fun ω : Sample d m => (e ω.1.1, ω.1.2)
  have hcp : StronglyMeasurable[MeasurableSpace.comap obs inferInstance] (condPred A B μ ν e) :=
    stronglyMeasurable_condExp
  obtain ⟨f, hf, hfac⟩ := hcp.exists_eq_measurable_comp
  have hy : MeasurePreserving (fun ω : Sample d m => e (nextState A B ω)) (μ.prod ν) (stdGauss d) :=
    (show MeasurePreserving e _ _ from ⟨he.1, he.2⟩).comp
      (show MeasurePreserving (nextState A B) _ _ from ⟨by unfold nextState; fun_prop, htr.stationary⟩)
  have hmoment : ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
    have hv := variance_fun_id_gaussianReal (μ := 0) (v := 1)
    rw [variance_eq_integral measurable_id'.aemeasurable] at hv
    simpa using hv
  have hcoord (i : Fin d) : ∫⁻ ω, ENNReal.ofReal ((e (nextState A B ω) i)^2) ∂(μ.prod ν) = 1 := by
    have hp := (measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).comp hy
    calc
      _ = ∫⁻ t : ℝ, ENNReal.ofReal (t^2) ∂gaussianReal 0 1 :=
        hp.lintegral_comp (f := fun t => ENNReal.ofReal (t^2)) (by fun_prop)
      _ = _ := by
        rw [← ofReal_integral_eq_lintegral_ofReal, hmoment, ENNReal.ofReal_one]
        · exact (memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq
        · exact Filter.Eventually.of_forall fun x => sq_nonneg x
  have hmass : ∫⁻ ω, ENNReal.ofReal (sqNorm (e (nextState A B ω))) ∂(μ.prod ν) = ENNReal.ofReal d := by
    simp only [sqNorm, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    rw [lintegral_finsetSum]
    · simp [hcoord]
    · intro i _
      exact (ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).comp hy.measurable).pow_const 2))
  let := hpol.isGaussian
  let := htr.isGaussian_noise
  let P := μ.prod ν
  let subSpace := fun (_ : Unit) => MeasurableSpace.comap obs inferInstance
  have hm : (subSpace ()) ≤ (inferInstance : MeasurableSpace (Sample d m)) := ((he.1.comp (measurable_fst.comp measurable_fst)).prodMk (measurable_snd.comp measurable_fst)).comap_le
  let Y := fun ω : Sample d m => e (nextState A B ω)
  let U := condPred A B μ ν e
  let E₂ := fun (X : Sample d m → ℝ) => ∫⁻ ω, ENNReal.ofReal ((X ω)^2) ∂P
  have hY : MemLp Y 2 P := by
    apply MemLp.of_eval
    intro i
    exact (memLp_id_gaussianReal' 2 (by norm_num)).comp_measurePreserving
      ((measurePreserving_eval (fun _ : Fin d => gaussianReal 0 1) i).comp hy)
  have ui (i : Fin d) : (fun ω => U ω i) =ᵐ[P] P[fun ω => Y ω i | (subSpace ())] :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) i).comp_condExp_comm (hY.integrable one_le_two)
  have realE (X : Sample d m → ℝ) (h : MemLp X 2 P) :
      E₂ X = ENNReal.ofReal (∫ ω, X ω ^ 2 ∂P) :=
    (ofReal_integral_eq_lintegral_ofReal h.integrable_sq (.of_forall fun x => sq_nonneg _)).symm
  have decomp (X : Sample d m → ℝ) (h : MemLp X 2 P) :
      E₂ (X - P[X | (subSpace ())]) + E₂ (P[X | (subSpace ())]) = E₂ X := by
    have hc := h.condExp (m := (subSpace ())) one_le_two
    rw [realE _ (h.sub hc), realE _ hc, realE _ h,
      ← ENNReal.ofReal_add (integral_nonneg fun x => sq_nonneg _) (integral_nonneg fun x => sq_nonneg _)]
    congr 1
    have hv := integral_condVar_add_variance_condExp hm h
    rw [variance_eq_sub hc, variance_eq_sub h, integral_condExp hm] at hv
    have heq : (∫ x, (condVar (subSpace ()) X P) x ∂P) = ∫ x, ((X - P[X | (subSpace ())]) x)^2 ∂P := by
      unfold condVar
      exact integral_condExp hm
    rw [heq] at hv
    simpa only [Pi.pow_apply] using (show (∫ x, ((X - P[X | (subSpace ())]) x)^2 ∂P) + ∫ x, (P[X | (subSpace ())] ^ 2) x ∂P = ∫ x, (X ^ 2) x ∂P from by linarith)
  have congrE {X Z : Sample d m → ℝ} (h : X =ᵐ[P] Z) : E₂ X = E₂ Z := by
    apply lintegral_congr_ae
    filter_upwards [h] with ω hω
    rw [hω]
  have split (V : Sample d m → Fin d → ℝ) (hv : Measurable V) :
      (∫⁻ ω, ENNReal.ofReal (sqNorm (V ω)) ∂P) = ∑ i, E₂ (fun ω => V ω i) := by
    simp only [sqNorm, ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _)]
    exact lintegral_finsetSum _ fun i _ => ENNReal.measurable_ofReal.comp (((measurable_pi_apply i).comp hv).pow_const 2)
  have hum : Measurable U := (hcp.mono hm).measurable
  have hident : condLoss A B μ ν e + predEnergy A B μ ν e = ENNReal.ofReal d := by
    rw [← hmass]
    change (∫⁻ ω, ENNReal.ofReal (sqNorm ((Y - U) ω)) ∂P) + (∫⁻ ω, ENNReal.ofReal (sqNorm (U ω)) ∂P) = _
    rw [split _ (hy.measurable.sub hum), split _ hum, split _ hy.measurable, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    exact (congrArg₂ (· + ·) (congrE (Filter.EventuallyEq.rfl.sub (ui i))) (congrE (ui i))).trans (decomp _ (hY.eval i))
  have hfval : loss A B μ ν e (Function.curry f) = condLoss A B μ ν e := by
    apply lintegral_congr_ae
    exact .of_forall fun ω => by simp [hfac, obs, Function.curry]
  have hbest (F) (hF : Measurable (Function.uncurry F)) : condLoss A B μ ν e ≤ loss A B μ ν e F := by
    let G := Function.uncurry F ∘ obs
    have hg : Measurable[(subSpace ())] G := hF.comp (Measurable.of_comap_le le_rfl)
    change (∫⁻ ω, ENNReal.ofReal (sqNorm ((Y - U) ω)) ∂P) ≤ ∫⁻ ω, ENNReal.ofReal (sqNorm ((Y - G) ω)) ∂P
    rw [split _ (hy.measurable.sub hum), split _ (hy.measurable.sub (hg.mono hm le_rfl))]
    apply Finset.sum_le_sum
    intro i _
    let X := fun ω => Y ω i
    let Z := fun ω => G ω i
    by_cases hinf : E₂ (X - Z) = ⊤
    · exact le_top.trans_eq hinf.symm
    have hz : Measurable[(subSpace ())] Z := (measurable_pi_apply i).comp hg
    have hxz : Measurable (X - Z) := ((measurable_pi_apply i).comp hy.measurable).sub (hz.mono hm le_rfl)
    have hr : MemLp (X - Z) 2 P := by
      apply (memLp_two_iff_integrable_sq hxz.aestronglyMeasurable).2
      exact ⟨(hxz.pow_const 2).aestronglyMeasurable, (hasFiniteIntegral_iff_ofReal (.of_forall fun x => sq_nonneg _)).2 (lt_top_iff_ne_top.mpr hinf)⟩
    have hx : MemLp X 2 P := hY.eval i
    have hz2 : MemLp Z 2 P := by simpa using hx.sub hr
    have hzfix := condExp_of_stronglyMeasurable hm hz.stronglyMeasurable (hz2.integrable one_le_two)
    have hshift := condExp_sub (hx.integrable one_le_two) (hz2.integrable one_le_two) (subSpace ())
    rw [hzfix] at hshift
    have hid : E₂ (fun ω => (Y - U) ω i) = E₂ ((X - Z) - P[X - Z | (subSpace ())]) := by
      apply congrE
      filter_upwards [ui i, hshift] with ω hω hω'
      change X ω - U ω i = (X ω - Z ω) - _
      rw [hω, hω']
      change X ω - P[X | (subSpace ())] ω = X ω - Z ω - (P[X | (subSpace ())] ω - Z ω)
      ring
    exact hid.le.trans ((le_add_right le_rfl).trans_eq (decomp _ hr))
  refine ⟨⟨Function.curry f, hf.measurable, Filter.Eventually.of_forall (fun ω => congrFun hfac.symm ω),
    fun F hF => hfval.le.trans (hbest F hF)⟩, hmass, (le_add_left le_rfl).trans_eq hident, ?_⟩
  have heq : (⨅ F, ⨅ (_ : Measurable (Function.uncurry F)), loss A B μ ν e F) = condLoss A B μ ν e :=
    le_antisymm ((iInf₂_le (Function.curry f) hf.measurable).trans_eq hfval) (le_iInf₂ hbest)
  rw [heq, ← hident, ENNReal.add_sub_cancel_right]
  exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_left le_rfl).trans_eq hident)

end ControlledWorldModels
