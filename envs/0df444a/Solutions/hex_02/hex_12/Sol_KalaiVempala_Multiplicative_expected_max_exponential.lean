-- Prove2me | solution 1 for KalaiVempala.Multiplicative.expected_max_exponential
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-19T01:48:01.108514+00:00
-- url     : https://prove2.me/submissions/71d4abed-55e9-4b57-89b1-b3fc92289f35

import Mathlib
import Definitions.hex_71.hex_db.Def_OracleRO_ApproxFPL_FPL
import Definitions.hex_f4.hex_88.Def_KalaiVempala_Multiplicative_Setting

set_option autoImplicit false
open MeasureTheory Set

namespace KVE

/-- shifted kernel -/
noncomputable def kk (ε : ℝ) (u : ℝ) : ℝ := (Ioi (0:ℝ)).indicator (fun u => u * Real.exp (-(ε * u))) u

lemma kk_int (ε : ℝ) (hε : 0 < ε) : Integrable (kk ε) := by
  unfold kk
  rw [integrable_indicator_iff measurableSet_Ioi]
  have := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1) (s := 1) (b := ε) (by norm_num) (by norm_num) hε
  refine this.congr_fun (fun x _ => ?_) measurableSet_Ioi
  simp [neg_mul]

lemma kk_val (ε : ℝ) (hε : 0 < ε) : ∫ u, kk ε u = 1 / ε ^ 2 := by
  unfold kk
  rw [integral_indicator measurableSet_Ioi]
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := ε) (by norm_num) hε
  norm_num [Real.Gamma_two] at h
  simpa using h

lemma ptw (ε τ s : ℝ) : Real.exp (-(ε * s)) * max (s - τ) 0 = Real.exp (-(ε * τ)) * kk ε (s - τ) := by
  unfold kk
  by_cases h : 0 < s - τ
  · rw [indicator_of_mem (show s - τ ∈ Ioi (0:ℝ) from h), max_eq_left h.le]
    have : Real.exp (-(ε * s)) = Real.exp (-(ε * τ)) * Real.exp (-(ε * (s - τ))) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [this]; ring
  · rw [indicator_of_notMem (show s - τ ∉ Ioi (0:ℝ) from h), max_eq_right (not_lt.1 h)]; simp


lemma densE (τ : ℝ) (hτ : 0 ≤ τ) (x : ℝ) :
    (ProbabilityTheory.gammaPDF 1 1 x).toReal * max (x - τ) 0
      = Real.exp (-τ) * kk 1 (x - τ) := by
  have h := ptw 1 τ x
  by_cases hx : 0 ≤ x
  · rw [ProbabilityTheory.gammaPDF_of_nonneg hx]
    rw [ENNReal.toReal_ofReal (by positivity)]
    simp only [Real.Gamma_one, Real.rpow_one, div_one, sub_self, Real.rpow_zero, mul_one, one_mul] 
    simpa using h
  · push_neg at hx
    rw [ProbabilityTheory.gammaPDF_of_neg hx]
    have : max (x - τ) 0 = 0 := max_eq_right (by linarith)
    have h2 : kk 1 (x - τ) = 0 := by
      unfold kk; apply indicator_of_notMem; simp; linarith
    simp [this, h2]

lemma intE (τ : ℝ) (hτ : 0 ≤ τ) :
    ∫ x, max (x - τ) 0 ∂(ProbabilityTheory.expMeasure 1) = Real.exp (-τ) ∧
    Integrable (fun x => max (x - τ) 0) (ProbabilityTheory.expMeasure 1) := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  have hfin : ∀ᵐ x ∂(volume : Measure ℝ), ProbabilityTheory.gammaPDF 1 1 x < ⊤ :=
    Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top)
  have hm : Measurable (ProbabilityTheory.gammaPDF 1 1) := by
    unfold ProbabilityTheory.gammaPDF; fun_prop
  constructor
  · rw [integral_withDensity_eq_integral_toReal_smul hm hfin]
    simp_rw [smul_eq_mul, densE τ hτ]
    rw [integral_const_mul, integral_sub_right_eq_self (fun s => kk 1 s) τ, kk_val 1 one_pos]
    simp
  · rw [integrable_withDensity_iff_integrable_smul' hm hfin]
    simp_rw [smul_eq_mul, densE τ hτ]
    exact ((kk_int 1 one_pos).comp_sub_right τ).const_mul _

end KVE

open MeasureTheory
namespace KalaiVempala.Multiplicative

theorem main {n : ℕ} [NeZero n] :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty x
        ∂(Measure.pi fun _ : Fin n => ProbabilityTheory.expMeasure 1) ≤ Real.log n + 1 := by
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
  set τ : ℝ := Real.log n with hτdef
  have hτ : 0 ≤ τ := Real.log_nonneg hn1
  haveI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure one_pos
  set P := Measure.pi fun _ : Fin n => ProbabilityTheory.expMeasure 1 with hP
  have hmp : ∀ i : Fin n, MeasurePreserving (fun x : Fin n → ℝ => x i) P (ProbabilityTheory.expMeasure 1) :=
    fun i => measurePreserving_eval (fun _ : Fin n => ProbabilityTheory.expMeasure 1) i
  have hint : ∀ i : Fin n, Integrable (fun x : Fin n → ℝ => max (x i - τ) 0) P := fun i =>
    (hmp i).integrable_comp_of_integrable (g := fun y : ℝ => max (y - τ) 0) (KVE.intE τ hτ).2
  have hval : ∀ i : Fin n, ∫ x : Fin n → ℝ, max (x i - τ) 0 ∂P = Real.exp (-τ) := by
    intro i
    have hg : Measurable (fun y : ℝ => max (y - τ) 0) := by fun_prop
    have := integral_map (μ := P) (hmp i).measurable.aemeasurable
      (f := fun y : ℝ => max (y - τ) 0) hg.aestronglyMeasurable
    rw [(hmp i).map_eq] at this
    rw [← (KVE.intE τ hτ).1]
    exact this.symm
  have hexp : Real.exp (-τ) = (n:ℝ)⁻¹ := by
    rw [hτdef, Real.exp_neg, Real.exp_log (by linarith)]
  have hR : Integrable (fun x : Fin n → ℝ => τ + ∑ i, max (x i - τ) 0) P :=
    (integrable_const τ).add (integrable_finset_sum _ (fun i _ => hint i))
  have hRv : ∫ x : Fin n → ℝ, (τ + ∑ i, max (x i - τ) 0) ∂P = τ + 1 := by
    rw [integral_add (integrable_const τ) (integrable_finset_sum _ (fun i _ => hint i)),
      integral_finset_sum _ (fun i _ => hint i)]
    simp_rw [hval, hexp]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul]
    rw [mul_inv_cancel₀ (by linarith)]
  by_cases hI : Integrable (fun x : Fin n → ℝ => Finset.univ.sup' Finset.univ_nonempty x) P
  · calc _ ≤ ∫ x : Fin n → ℝ, (τ + ∑ i, max (x i - τ) 0) ∂P := by
          refine integral_mono hI hR (fun x => ?_)
          refine Finset.sup'_le _ _ (fun i _ => ?_)
          have h1 : max (x i - τ) 0 ≤ ∑ j, max (x j - τ) 0 :=
            Finset.single_le_sum (f := fun j => max (x j - τ) 0) (fun j _ => le_max_right _ _)
              (Finset.mem_univ i)
          have h2 : x i - τ ≤ max (x i - τ) 0 := le_max_left _ _
          linarith
      _ = τ + 1 := hRv
  · rw [integral_undef hI]; linarith


end KalaiVempala.Multiplicative

open MeasureTheory OracleRO.ApproxFPL

theorem solution {n : ℕ} [NeZero n] :
    ∫ x, Finset.univ.sup' Finset.univ_nonempty x
        ∂(Measure.pi fun _ : Fin n => ProbabilityTheory.expMeasure 1) ≤ Real.log n + 1 :=
  KalaiVempala.Multiplicative.main
