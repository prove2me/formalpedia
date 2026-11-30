-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_dens_aesm_76a5d95594e3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:02.143332+00:00
-- url     : https://prove2.me/submissions/60257aed-bb5c-42f3-b3ad-bf7b9bc3bd83

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_f8.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StTailLogOfMass
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Definitions.hex_c9.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMass
import Theorems.hex_cb.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_logTail_aesm_393fb77e262b
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X} {r : X → ℝ}
  {th : LocPot X} {u : Fin D → X → ℝ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution (hYo : IsOpen Yo) (hr : ContinuousOn r Yo)
    (hre : ∀ x ∈ Yo, Real.exp 1 ≤ r x)
    (hT0 : MIntegrable A (fun i => potForm th (u i)) ((tail Yo r (Real.exp 1)).indicator 1)) (R : ℝ) (hR : 0 < R)
    (j : Fin A.n) :
    AEStronglyMeasurable (fun y => (tail Yo r R).indicator (fun x => Real.log (r x))
      ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y) (volume.restrict (A.chart j).target) := by
  have hd : AEStronglyMeasurable (fun y => (tail Yo r (Real.exp 1)).indicator 1 ((A.chart j).symm y) *
      locDens A (fun i => potForm th (u i)) j y) (volume.restrict (A.chart j).target) :=
    ((locallyIntegrableOn_iff (A.chart j).open_target.isLocallyClosed).2
      fun K hK hKc => hT0 j K hK hKc).aestronglyMeasurable
  refine ((logTail_aesm hYo hr R hR j).mul hd).congr (ae_of_all _ fun y => ?_)
  show (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart j).symm y) *
      ((tail Yo r (Real.exp 1)).indicator 1 ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y) =
    (tail Yo r R).indicator (fun x => Real.log (r x)) ((A.chart j).symm y) * locDens A (fun i => potForm th (u i)) j y
  by_cases hy : (A.chart j).symm y ∈ Yo
  · rw [indicator_of_mem (show (A.chart j).symm y ∈ tail Yo r (Real.exp 1) from ⟨hy, hre _ hy⟩)]
    simp
  · rw [indicator_of_notMem (show (A.chart j).symm y ∉ tail Yo r R from fun h => hy h.1)]
    simp
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
