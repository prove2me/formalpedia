-- Prove2me | solution 1 for P2M_UpperTheory_Reformulated_B_MulLinearAe_mulL_ae__17d8de185710
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T23:57:49.409163+00:00
-- url     : https://prove2.me/submissions/59c6e87d-1636-4fa1-bc0d-10306b3b42ac

import Mathlib
import Definitions.hex_66.hex_35.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationFunction
import Definitions.hex_28.hex_93.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MultiplicationNormBound
import Definitions.hex_1b.hex_70.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MulLinearAe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.MulLinearAe.mulL_ae
theorem _root_.solution.{u_1} :
    ∀ {X : Type u_1} [inst : MeasurableSpace X] {ν : MeasureTheory.Measure X} (c : X → ℝ) (hc : Measurable c)
      (hb : ∀ (x : X), |c x| ≤ (1 : ℝ)) (f : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν)),
      (↑(↑((UpperTheory.Reformulated.B.MultiplicationNormBound.mulL c hc hb : ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν) → ↥(MeasureTheory.Lp ℂ (2 : ENNReal) ν))
                        f) :
              X →ₘ[ν] ℂ) :
          X → ℂ) =ᵐ[ν]
        fun (x : X) ↦ (↑(c x) : ℂ) * (↑(↑f : X →ₘ[ν] ℂ) : X → ℂ) x := by
  intro X _ ν c hc hb f
  have h : MeasureTheory.MemLp (fun x : X => (c x : ℂ) * f x) 2 ν :=
    (MeasureTheory.Lp.memLp f).of_le
      ((Complex.measurable_ofReal.comp hc).aestronglyMeasurable.mul
        (MeasureTheory.Lp.aestronglyMeasurable f))
      (Filter.Eventually.of_forall fun x => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (norm_nonneg _) (hb x))
  exact h.coeFn_toLp
end UpperTheory.Reformulated.B.MulLinearAe.mulL_ae
