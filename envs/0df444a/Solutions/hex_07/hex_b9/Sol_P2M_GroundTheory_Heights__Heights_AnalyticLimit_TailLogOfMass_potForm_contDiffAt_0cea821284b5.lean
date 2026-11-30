-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_TailLogOfMass_potForm_contDiffAt_0cea821284b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:18:58.77513+00:00
-- url     : https://prove2.me/submissions/f96f481a-9ef6-42fc-8bc7-2b9b3a2438a2

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_d8.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PTailLogOfMassCharts
import Theorems.hex_c0.hex_8c.Thm_ReciprocityTheory_AnForm_M_pot_contDiffAt_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable locDens ChartPartition)
noncomputable section
open GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
variable {D : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas D X} {Yo : Set X}
  {th : LocPot X} {u : Fin D → X → ℝ}
namespace GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
theorem _root_.solution (hYo : IsOpen Yo) (hth : IsPotential A th)
    (hu : ∀ i, A.SmoothOn Yo (u i)) (i : Fin D) (x : X) (k : Fin A.n) {y : Fin D → ℂ}
    (hy : y ∈ (A.chart k).target) (hyYo : (A.chart k).symm y ∈ Yo)
    (hyU : (A.chart k).symm y ∈ th.U x) :
    ContDiffAt ℝ 2 ((potForm th (u i)).φ x ∘ (A.chart k).symm) y := by
  have h1 := ReciprocityTheory.AnForm.M.pot_contDiffAt_two hth x k hy hyU
  have ho : IsOpen ((A.chart k).target ∩ (A.chart k).symm ⁻¹' Yo) :=
    (A.chart k).isOpen_inter_preimage_symm hYo
  have h2 : ContDiffAt ℝ 2 (u i ∘ (A.chart k).symm) y :=
    ((hu i k).contDiffAt (ho.mem_nhds ⟨hy, hyYo⟩)).of_le (WithTop.coe_le_coe.2 le_top)
  exact h1.add h2
end GroundTheory.Heights₂.Heights.AnalyticLimit.TailLogOfMass
