-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.continuous_hessL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T09:00:11.296106+00:00
-- url     : https://prove2.me/submissions/9285248a-fb0e-4223-92dc-437248b55033

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {D : ℕ} : Continuous (hessL (D := D)) := by
  have hev : ∀ a b : Fin D → ℂ,
      Continuous fun H : (Fin D → ℂ) →L[ℝ] (Fin D → ℂ) →L[ℝ] ℝ => H a b := fun a b =>
    (continuous_id.clm_apply continuous_const).clm_apply continuous_const
  refine continuous_pi fun i => continuous_pi fun j => ?_
  show Continuous fun H : (Fin D → ℂ) →L[ℝ] (Fin D → ℂ) →L[ℝ] ℝ => ((H (Pi.single i 1) (Pi.single j 1) +
        H (Complex.I • Pi.single i 1) (Complex.I • Pi.single j 1) : ℝ) +
      Complex.I * ((H (Pi.single i 1) (Complex.I • Pi.single j 1) -
        H (Complex.I • Pi.single i 1) (Pi.single j 1) : ℝ)) : ℂ) / 4
  refine Continuous.div_const ?_ _
  exact (Complex.continuous_ofReal.comp ((hev _ _).add (hev _ _))).add
    (continuous_const.mul (Complex.continuous_ofReal.comp ((hev _ _).sub (hev _ _))))
end ReciprocityTheory.AnForm.P
