-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_PointHeightFSAux_divisorSupport_coordinate_point_e3594ddc3af6
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:48.82629+00:00
-- url     : https://prove2.me/submissions/3faba78b-c347-4a43-8513-becde8633f03

import Mathlib
import Definitions.hex_76.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPointHeightFS
import Definitions.hex_ca.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_IsSmoothHermFubiniStudyO1
import Definitions.hex_fe.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPointHeightFS

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PointHeightFSAux
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.PointHeightFSAux
theorem _root_.solution : divSupp (⊥ : Ideal (MRing (GlobalTheory (Fin 1)))) x0 = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun W hW => ?_
  obtain ⟨i, hi⟩ := hW.2 ()
  have hle := hW.1.1.2
  have hi0 : i = 0 := Subsingleton.elim _ _
  subst hi0
  exact hi (hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))
end GroundTheory.Heights₂.Heights.HilbertSamuel.PointHeightFSAux
