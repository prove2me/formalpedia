-- Prove2me | solution 1 for RefractedLevy2010.Bridges.positivePrimitiveLaplaceDerivative
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:12:10.651612+00:00
-- url     : https://prove2.me/submissions/ce8ab422-a530-428e-8180-478a1036bd05

import Theorems.hex_e5.hex_43.Thm_AvramDividend_Classical_positive_causal_convolution_laplace_integrable
import Theorems.hex_f8.hex_9e.Thm_AvramDividend_Classical_positive_laplace_constant_reference
import Theorems.hex_25.hex_6a.Thm_AvramDividend_Classical_positive_laplace_cumulative_real

open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal Topology
noncomputable section

theorem solution (g H : ℝ → ℝ) (θ : ℝ) (hθ : 0 < θ)
    (hg : ∀ t, 0 ≤ g t)
    (hG : ∀ t : ℝ, 0 ≤ t → IntegrableOn g (Ioc 0 t) ∧
      (∫ s in Ioc (0 : ℝ) t, g s) = H t)
    (hH : IntegrableOn (fun t => Real.exp (-(θ*t)) * H t) (Ioi 0)) :
    IntegrableOn (fun s => Real.exp (-(θ*s)) * g s) (Ioi 0) ∧
    (∫ s in Ioi (0 : ℝ), Real.exp (-(θ*s)) * g s) =
      θ * (∫ t in Ioi (0 : ℝ), Real.exp (-(θ*t)) * H t) := by
  let e (t : ℝ) := Real.exp (-(θ*t))
  let I := ∫ t in Ioi (0 : ℝ), e t * H t
  have he : Continuous e := by fun_prop
  have hn (t : ℝ) : 0 ≤ e t := (Real.exp_pos _).le
  have he1 (t : ℝ) (ht : 0 ≤ t) : e t ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hθ.le ht))
  have hL (n : ℕ) : IntegrableOn (fun s => e s * g s) (Ioc 0 (n : ℝ)) :=
    ((hG n (by positivity)).1).mono'
      (he.measurable.aestronglyMeasurable.mul (hG n (by positivity)).1.aestronglyMeasurable)
      ((ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun s hs => by
        rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (hg _))]
        exact mul_le_of_le_one_left (hg _) (he1 _ hs.1.le)))
  have hb (n : ℕ) : (∫ s in Ioc (0 : ℝ) (n : ℝ), e s * g s) ≤ θ*I := by
    let f := (Ioc (0 : ℝ) (n : ℝ)).indicator g
    have hf : IntegrableOn (fun s => e s * f s) (Ioi 0) := by
      have hi := (integrable_indicator_iff measurableSet_Ioc).2 (hL n)
      refine hi.restrict.congr (Eventually.of_forall fun s => ?_)
      by_cases hs : s ∈ Ioc (0 : ℝ) (n : ℝ) <;> simp [f,hs]
    have hE : (∫ s in Ioi (0 : ℝ), e s * f s) =
        ∫ s in Ioc (0 : ℝ) (n : ℝ), e s * g s := by
      have hEq : (fun s => e s * f s) =
          (Ioc (0 : ℝ) (n : ℝ)).indicator (fun s => e s * g s) := by
        funext s
        by_cases hs : s ∈ Ioc (0 : ℝ) (n : ℝ) <;> simp [f,hs]
      rw [hEq]
      rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
        inter_eq_left.mpr Ioc_subset_Ioi_self]
    let F := fun t => e t * ∫ s in Ioc (0 : ℝ) t, f s
    have hF : IntegrableOn F (Ioi 0) := by
      have hC := (positive_laplace_constant_reference θ hθ).1
      simpa only [F,e,mul_one] using
        positive_causal_convolution_laplace_integrable f (fun _ => 1) θ hf
          (by simpa only [mul_one] using hC)
    have hmono : (∫ t in Ioi (0 : ℝ), F t) ≤ I := by
      apply integral_mono_ae hF hH
      refine (ae_restrict_iff' measurableSet_Ioi).2 (Eventually.of_forall fun t ht => ?_)
      apply mul_le_mul_of_nonneg_left _ (hn t)
      rw [← (hG t ht.le).2]
      have hgi := (hG t ht.le).1
      exact integral_mono (hgi.indicator measurableSet_Ioc) hgi
        (fun s => Set.indicator_le_self' (fun _ _ => hg _) _)
    rw [show (∫ t in Ioi (0 : ℝ), F t) =
        (∫ s in Ioi (0 : ℝ), e s*f s) / θ from
          positive_laplace_cumulative_real f θ hθ hf, hE] at hmono
    simpa only [mul_comm θ I] using (div_le_iff₀ hθ).1 hmono
  have hi : IntegrableOn (fun s => e s*g s) (Ioi 0) :=
    integrableOn_Ioi_of_intervalIntegral_norm_bounded (θ*I) 0 hL tendsto_natCast_atTop_atTop
      (Eventually.of_forall fun n => by
        rw [intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ (n : ℝ))]
        simp only [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (hn _) (hg _))]
        exact hb n)
  refine ⟨hi,?_⟩
  have hP := positive_laplace_cumulative_real g θ hθ hi
  have hP' : I = (∫ s in Ioi (0 : ℝ), e s * g s) / θ := by
    rw [← hP]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    change e t * H t = e t * (∫ s in Ioc (0 : ℝ) t, g s)
    rw [(hG t ht.le).2]
  exact (eq_div_iff hθ.ne').mp hP' |>.symm.trans (mul_comm I θ)
