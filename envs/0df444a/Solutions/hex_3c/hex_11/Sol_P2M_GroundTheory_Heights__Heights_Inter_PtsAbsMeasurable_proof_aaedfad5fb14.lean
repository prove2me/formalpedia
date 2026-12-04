-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_PtsAbsMeasurable_proof_aaedfad5fb14
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:57:59.471357+00:00
-- url     : https://prove2.me/submissions/315f4078-767e-4300-8c7a-b01c6d477540

import Mathlib
import Definitions.hex_21.hex_56.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StPtsAbsMeasurable
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_d1.hex_8b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterHironaka
import Definitions.hex_4a.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PPtsAbsMeasurable
import Theorems.hex_04.hex_6a.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_integrable_absPushSum_57c106fffd77
import Theorems.hex_3d.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Inter_PointsAbsMeasurable_absFibreSum_ae_d939da8e7004
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_ce.hex_36.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brBad_null
import Theorems.hex_6d.hex_27.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brFib_finite
import Theorems.hex_1b.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brGood
import Theorems.hex_3f.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Geo_brIntegrable
import Theorems.hex_8f.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_exists_anLogRes
import Theorems.hex_43.hex_1e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_potOf_isPotential


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory Set Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.AnForm.M
open PointsAbsMeasurable
namespace GroundTheory.Heights₂.Heights.Inter
namespace PtsAbsMeasurable
theorem _root_.solution (hE : ResExistsStatement) : PtsAbsMeasurable.Statement := by
  intro K _ ι _ P e Ψ L A s hP hΨ hL hA hs
  obtain ⟨J, ⟨R⟩⟩ := exists_anLogRes hE hP
  have hI := integrable_absPushSum R.A (fun j => potOf R (L j))
    (fun j => potOf_isPotential R (L j) (hL j)) (brQ R Ψ) (brBad R Ψ) (brBad_null R Ψ hP hΨ)
    (brGood R Ψ) (brFib_finite R Ψ hP hΨ) _ (brIntegrable R L A s hP hL hA hs)
  exact hI.aestronglyMeasurable.congr
    ((absFibreSum_ae R Ψ L A s hP hΨ hL hA hs).mono fun y hy => hy.symm)
end PtsAbsMeasurable
end GroundTheory.Heights₂.Heights.Inter
