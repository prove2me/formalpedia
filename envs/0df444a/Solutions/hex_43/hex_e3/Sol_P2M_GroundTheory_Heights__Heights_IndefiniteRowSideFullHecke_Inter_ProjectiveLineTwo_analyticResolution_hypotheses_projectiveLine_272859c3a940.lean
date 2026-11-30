-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_ProjectiveLineTwo_analyticResolution_hypotheses_projectiveLine_272859c3a940
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T18:23:13.658126+00:00
-- url     : https://prove2.me/submissions/82ba0f98-d03d-44ae-9f7d-c2ecde9fef9f

import Mathlib
import Definitions.hex_8d.hex_a6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IsPotentialPullbackStatement
import Definitions.hex_f4.hex_78.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ContDiffFubiniStudyRatioCompChart0
import Definitions.hex_2d.hex_38.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ExistsAtlas
import Definitions.hex_0f.hex_2f.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_ProjectiveLineHomogeneousLift
import Definitions.hex_a7.hex_3a.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_IfaceInh
import Definitions.hex_8d.hex_75.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeC
import Definitions.hex_35.hex_df.Def_ReciprocityTheory_AnalyticForms_RegularLocalRings_BaseChangeCB
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_65.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Objects
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Theorems.hex_25.hex_bf.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isProjVar_bot_b69818269c95
import Theorems.hex_8d.hex_61.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothMetric_fubiniStudyLine_9bab415027d1
import Theorems.hex_48.hex_4f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSec_bot_X_ab83996da737
import Theorems.hex_36.hex_a5.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_isSmoothMetric_fsTw_7037ece5c549
import Theorems.hex_7e.hex_19.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_fsTw_a_0d7f6172a6eb
import Theorems.hex_d5.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_nonempty_resolution_projLine_3e1bc45e5b7d
import Theorems.hex_24.hex_cd.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_res_comps_bot_3e589cb88743
import Theorems.hex_1e.hex_df.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_comps_disjoint_45afae22414d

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
open MvPolynomial MeasureTheory Topology
open scoped ContDiff
open GroundTheory.Heights₂.Heights.NumbersDVR (MRing IsMultiHomog IsMultiHomogIdeal IsRelevant IsMultiProjPrime
  divCycle intNum)
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential IsSection IsSNC HoloMap mInt MIntegrable
  logNormSec)
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
namespace ProjectiveLineTwo
theorem _root_.solution :
    IsProjVar (⊥ : Ideal (MRing ι1 ℂ)) (0 + 1) ∧ Nonempty (Res ι1 ⊥ (0 + 1)) ∧
    (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℂ)) (Xj 0), Nonempty (Res ι1 W 0)) ∧ (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℂ)) (Xj 1), Nonempty (Res ι1 W 0)) ∧
    (∀ j, IsSmoothMetric ⊥ ((![] : Fin 0 → HLine ι1) j)) ∧ IsSmoothMetric ⊥ fubiniStudyLine ∧
    IsSmoothMetric ⊥ fsTw ∧ IsFormSec (⊥ : Ideal (MRing ι1 ℂ)) fubiniStudyLine (Xj 0) ∧ IsFormSec (⊥ : Ideal (MRing ι1 ℂ)) fsTw (Xj 1) ∧
    (∀ W ∈ comps (⊥ : Ideal (MRing ι1 ℂ)) (Xj 0), W ∉ comps ⊥ (Xj 1)) :=
  ⟨isProjVar_bot, nonempty_resolution_projLine, res_comps_bot 0, res_comps_bot 1, fun j => j.elim0,
    isSmoothMetric_fubiniStudyLine ⊥, isSmoothMetric_fsTw ⊥, isSec_bot_X 0,
    by obtain ⟨a, ha, hs, hn⟩ := isSec_bot_X (R := ℂ) 1; exact ⟨a, fun k => by rw [fsTw_a]; exact ha k, hs, hn⟩,
    comps_disjoint⟩
end ProjectiveLineTwo
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter
