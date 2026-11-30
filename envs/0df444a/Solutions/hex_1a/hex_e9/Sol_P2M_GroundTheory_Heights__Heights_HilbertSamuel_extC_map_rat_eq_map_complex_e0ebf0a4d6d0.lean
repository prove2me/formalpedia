-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_extC_map_rat_eq_map_complex_e0ebf0a4d6d0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T22:03:21.109179+00:00
-- url     : https://prove2.me/submissions/33b8a262-608d-491d-844f-5e53f1e43842

import Mathlib
import Definitions.hex_65.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentDegree
import Definitions.hex_56.hex_d6.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsComponentResInt
import Definitions.hex_9a.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_AnalyticResolutionHypothesesProjectiveLine
import Definitions.hex_e2.hex_6d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothMetricOfIsSmoothHerm
import Definitions.hex_21.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StResExists
import Definitions.hex_f9.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PBaseChange
import Definitions.hex_ea.hex_01.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PComponentDegree
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_fe.hex_c0.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Inter_map_rat_complex_f9a682025ea3
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
theorem _root_.solution {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
    (P : Ideal (MRing ι)) :
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.extC (P.map (MvPolynomial.map (Int.castRingHom ℚ))) =
      P.map (MvPolynomial.map (Int.castRingHom ℂ)) := by
  have hc : (MvPolynomial.map (algebraMap ℚ ℂ)).comp (MvPolynomial.map (Int.castRingHom ℚ)) =
      (MvPolynomial.map (Int.castRingHom ℂ) : MRing ι →+* MvPolynomial (Σ k, ι k) ℂ) :=
    RingHom.ext GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.map_rat_complex
  simp only [GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter.extC, ReciprocityTheory.AnForm.R.extC, Ideal.map_map, hc]
end GroundTheory.Heights₂.Heights.HilbertSamuel
