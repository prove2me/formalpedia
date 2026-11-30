-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionBoundedMul_hyps_inhabited_5c9263865a3d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:29:30.519026+00:00
-- url     : https://prove2.me/submissions/861ad391-8857-42b6-8050-087943e2f640

import Mathlib
import Definitions.hex_07.hex_91.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsArith
import Definitions.hex_70.hex_3c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionRing
import Theorems.hex_bd.hex_10.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_isBoundedH_one_of_isSmallH_8761e8466b59
import Theorems.hex_37.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_coord_mem_chartLat_6852cb6ab808
import Theorems.hex_9d.hex_44.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_isSmallH_coord_cf309642648b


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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open ProjLine
namespace GroundTheory.Heights₂.Heights.HilbertSamuel
namespace SectionBoundedMul
theorem _root_.solution :
    y ⟨(), 0⟩ ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a 1 ∧ y ⟨(), 1⟩ ∈ chartLat (ι := GlobalTheory (Fin 2)) y fsLine1.a 1 ∧
      IsBoundedH (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) y fsLine1 1 1 (y ⟨(), 0⟩) ∧
      IsBoundedH (mCoordIdeal (ι := GlobalTheory (Fin 2)) y) y fsLine1 1 1 (y ⟨(), 1⟩) :=
  ⟨coord_mem_chartLat 0, coord_mem_chartLat 1, isBoundedH_one_of_isSmallH (isSmallH_coord 0),
    isBoundedH_one_of_isSmallH (isSmallH_coord 1)⟩
end SectionBoundedMul
end GroundTheory.Heights₂.Heights.HilbertSamuel
