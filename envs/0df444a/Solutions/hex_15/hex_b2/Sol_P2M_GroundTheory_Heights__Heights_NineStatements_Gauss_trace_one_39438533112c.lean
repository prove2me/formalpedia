-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NineStatements_Gauss_trace_one_39438533112c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:44:43.939516+00:00
-- url     : https://prove2.me/submissions/934311ad-7466-4689-8e1c-2fd05c646162

import Mathlib
import Definitions.hex_c3.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_ThreeLeLevel
import Definitions.hex_83.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_StabilizerCovolume_GaussCM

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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NineStatements GroundTheory.Heights₂.Heights.NineStatements.Gauss
open NumberField Polynomial
open scoped Matrix ComplexConjugate
namespace GroundTheory.Heights₂.Heights.NineStatements.Gauss
theorem _root_.solution : Algebra.trace ℚ Em 1 = 2 := by
  rw [← map_one (algebraMap ℚ Em), Algebra.trace_algebraMap, finrank_Em]
  norm_num
end GroundTheory.Heights₂.Heights.NineStatements.Gauss
