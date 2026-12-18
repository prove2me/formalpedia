-- Prove2me | solution 1 for InfoGen.Expected.centred_mixture_subgaussian
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-17T23:52:34.685984+00:00
-- url     : https://prove2.me/submissions/2798992b-dd7d-4e87-afd4-8ea4dbc4edb9

import Mathlib
import Definitions.hex_24.hex_48.Def_InfoGen_Expected_Setting

open MeasureTheory ProbabilityTheory InformationTheory
open scoped ENNReal NNReal
open scoped ProbabilityTheory
open LearnStability.Characterization Real
noncomputable section
namespace Mixture
variable {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W] {n : ℕ}

lemma mix (μ : Measure Z) [IsProbabilityMeasure μ] (ν : Measure W) [IsProbabilityMeasure ν]
    (f : Z × W → ℝ) (hm : Measurable f) (c : ℝ≥0)
    (hs : ∀ w, HasSubgaussianMGF (fun z => f (z,w)) c μ) :
    HasSubgaussianMGF f c (μ.prod ν) := by
  have hi (t : ℝ) : Integrable (fun p => exp (t*f p)) (μ.prod ν) := by
    have he : Measurable (fun p => exp (t * f p)) := (measurable_const.mul hm).exp
    rw [integrable_prod_iff' he.aestronglyMeasurable]
    refine ⟨ae_of_all _ (fun w => (hs w).integrable_exp_mul t),?_⟩
    apply Integrable.of_bound (StronglyMeasurable.integral_prod_left'
      he.stronglyMeasurable.norm).aestronglyMeasurable (exp (c*t^2/2))
    apply ae_of_all
    intro w
    simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)]
    rw [abs_of_nonneg (integral_nonneg fun _ => (exp_pos _).le)]
    exact (hs w).mgf_le t
  refine ⟨hi,fun t => ?_⟩
  unfold mgf
  rw [integral_prod_symm _ (hi t)]
  have he := (integrable_prod_iff' (hi t).aestronglyMeasurable).mp (hi t) |>.2
  simp only [Real.norm_eq_abs,abs_of_pos (exp_pos _)] at he
  exact (integral_mono he (integrable_const _) (fun w => (hs w).mgf_le t)).trans_eq (by simp)

lemma single (μ : Measure Z) [IsProbabilityMeasure μ] (hn : 0 < n) (f : Z → ℝ)
    (hf : Measurable f) (σ : ℝ≥0) (h : HasSubgaussianMGF (fun z => f z - ∫ v,f v ∂μ) (σ^2) μ) :
    let F := fun s : Fin n → Z => (∑ i, f (s i))/n - ∫ z,f z ∂μ
    HasSubgaussianMGF F (σ^2/n) (sampleLaw μ n) ∧ (∫ s, F s ∂sampleLaw μ n) = 0 := by
  let g := fun z => f z - ∫ v, f v ∂μ
  have hm : Measurable g := hf.sub measurable_const
  have sub (i : Fin n) : HasSubgaussianMGF (fun s : Fin n → Z => g (s i)) (σ^2) (sampleLaw μ n) := by
    have p := measurePreserving_eval (fun _ : Fin n => μ) i
    exact HasSubgaussianMGF.of_map p.measurable.aemeasurable
      (X:=g) (by rw [show Measure.map (fun s : Fin n → Z => s i) (sampleLaw μ n) = μ from p.map_eq]; exact h)
  have a := HasSubgaussianMGF.sum_of_iIndepFun (s:=Finset.univ)
    (iIndepFun_pi (μ:=fun _ : Fin n => μ) (X:=fun _ => g) (fun _ => hm.aemeasurable))
    (c:=fun _ => σ^2) (fun i _ => sub i)
  have eq (s : Fin n → Z) : (∑ i, f (s i))/n - (∫ z,f z ∂μ) =
      (n:ℝ)⁻¹ * ∑ i, g (s i) := by
    simp [g,Finset.sum_sub_distrib]
    field_simp
  simp only [eq]
  constructor
  · convert a.const_mul ((n:ℝ)⁻¹) using 1
    · apply NNReal.eq
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,NNReal.coe_div,NNReal.coe_natCast,NNReal.coe_pow]
      change (σ:ℝ)^2/n = ((n:ℝ)⁻¹)^2 * ((n:ℝ)*(σ:ℝ)^2)
      field_simp
    · rfl
  · have fi : Integrable f μ := by
      refine (h.integrable.add (integrable_const (∫ v, f v ∂μ))).congr (ae_of_all _ fun z => ?_)
      exact sub_add_cancel _ _
    have ez : (∫ z,g z ∂μ) = 0 := by
      unfold g
      rw [integral_sub fi (integrable_const _)]
      simp
    rw [integral_const_mul,integral_finsetSum _ (fun i _ => (sub i).integrable)]
    have ea (i : Fin n) : (∫ s,g (s i) ∂sampleLaw μ n) = 0 :=
      (integral_comp_eval (μ:=fun _ : Fin n => μ) (i:=i) (f:=g) hm.aestronglyMeasurable).trans ez
    simp [ea]
lemma riskMeas (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) :
    Measurable (Function.uncurry (empRisk (m:=n) ℓ)) := by
  change Measurable (fun p : (Fin n → Z) × W => (∑ i, ℓ p.2 (p.1 i)) / n)
  apply Measurable.div_const
  apply Finset.measurable_sum
  intro i _
  exact hℓ.comp (measurable_snd.prodMk ((measurable_pi_apply i).comp measurable_fst))


end Mixture
open Mixture

theorem solution {Z W : Type*} [MeasurableSpace Z] [MeasurableSpace W]
    (μ : Measure Z) [IsProbabilityMeasure μ] (n : ℕ) (hn : 0 < n)
    (ℓ : W → Z → ℝ) (hℓ : Measurable (Function.uncurry ℓ)) (hℓ0 : ∀ w z, 0 ≤ ℓ w z)
    (κ : Kernel (Fin n → Z) W) [IsMarkovKernel κ]
    (σ : ℝ≥0) (hσ : ∀ w, HasSubgaussianMGF (fun z => ℓ w z - risk ℓ μ w) (σ ^ 2) μ) :
    let J := sampleLaw μ n ⊗ₘ κ
    HasSubgaussianMGF (fun p => empRisk ℓ p.1 p.2 - risk ℓ μ p.2) (σ ^ 2 / n)
        (J.fst.prod J.snd) ∧
      ∫ p, (empRisk ℓ p.1 p.2 - risk ℓ μ p.2) ∂(J.fst.prod J.snd) = 0 := by
  let P := sampleLaw μ n
  have mp : IsProbabilityMeasure P := by unfold P sampleLaw; infer_instance
  let Q := (P ⊗ₘ κ).snd
  let f := fun p : (Fin n → Z) × W => empRisk ℓ p.1 p.2 - risk ℓ μ p.2
  have rm : Measurable (risk ℓ μ) :=
    (StronglyMeasurable.integral_prod_right (ν:=μ) (f:=ℓ) hℓ.stronglyMeasurable).measurable
  have fm : Measurable f := (riskMeas ℓ hℓ).sub (rm.comp measurable_snd)
  have h (w : W) := single μ hn (ℓ w) (hℓ.comp measurable_prodMk_left) σ (hσ w)
  have hh := mix P Q f fm (σ^2/n) (fun w => (h w).1)
  change HasSubgaussianMGF f _ ((P ⊗ₘ κ).fst.prod Q) ∧ (∫ p, f p ∂(P ⊗ₘ κ).fst.prod Q) = 0
  rw [Measure.fst_compProd]
  refine ⟨hh,?_⟩
  rw [integral_prod_symm _ hh.integrable]
  have e (w : W) : (∫ s, f (s,w) ∂P) = 0 := (h w).2
  simp [e]

end
