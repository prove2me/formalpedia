-- Prove2me | solution 1 for GlobalTheory.RealPeriodCocycle.differentiable_hurwitz
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:35:34.197365+00:00
-- url     : https://prove2.me/submissions/61ea511f-8b20-47d3-a174-56ecfbaa5827

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_dc.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_DifferentiableOnOfTendstoLocallyUniformlyOn
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_59.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CocycleHolomorphicCoboundaryLocal
import Theorems.hex_54.hex_61.Thm_GlobalTheory_RealPeriodCocycle_radius_pos
import Theorems.hex_89.hex_bf.Thm_GlobalTheory_RealPeriodCocycle_exp_sub_one_ne
import Theorems.hex_48.hex_51.Thm_GlobalTheory_RealPeriodCocycle_ne_zero_of_mem
import Theorems.hex_2b.hex_fb.Thm_GlobalTheory_differentiableOn_intervalIntegral_of_holomorphic_of_continuousOn


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
open GlobalTheory GlobalTheory.RealPeriodCocycle
namespace GlobalTheory.RealPeriodCocycle
theorem _root_.solution (n : ℕ) : Differentiable ℂ (hurwitz n) := by
  unfold hurwitz
  refine Differentiable.const_mul ?_ _
  rw [← differentiableOn_univ]
  unfold circleIntegral
  have hm : ∀ t, circleMap 0 ((2 * n + 1) * π) t ∈ Metric.sphere (0 : ℂ) ((2 * n + 1) * π) :=
    fun t => circleMap_mem_sphere _ (radius_pos n).le t
  refine (GlobalTheory.differentiableOn_intervalIntegral_of_holomorphic_of_continuousOn
    (F := fun (t : ℝ) (z : ℂ) => deriv (circleMap 0 ((2 * n + 1) * π)) t •
      ((1 / (circleMap 0 ((2 * n + 1) * π) t - 0) ^ (n + 1)) •
        (Complex.exp (circleMap 0 ((2 * n + 1) * π) t * z) /
          (Complex.exp (circleMap 0 ((2 * n + 1) * π) t) - 1)))) isOpen_univ ?_ ?_).1
  · apply Continuous.continuousOn
    simp only [deriv_circleMap, smul_eq_mul]
    unfold Function.uncurry
    have hc : Continuous fun p : ℝ × ℂ => circleMap 0 ((2 * n + 1) * π) p.1 :=
      (continuous_circleMap _ _).comp continuous_fst
    refine (hc.mul continuous_const).mul (Continuous.mul ?_ ?_)
    · exact continuous_const.div ((hc.sub continuous_const).pow _)
        fun p => pow_ne_zero _ (ne_zero_of_mem n (hm _))
    · exact (Complex.continuous_exp.comp (hc.mul continuous_snd)).div
        ((Complex.continuous_exp.comp hc).sub continuous_const) fun p => exp_sub_one_ne n (hm _)
  · intro t _
    apply Differentiable.differentiableOn
    simp only [smul_eq_mul]
    fun_prop
end GlobalTheory.RealPeriodCocycle
