-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FiniteCovolume_GaussianPlane_unitaryTransvection_zero_first_mem_closure_e4809ea32cca
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T08:04:25.036663+00:00
-- url     : https://prove2.me/submissions/9177cd34-4359-41ec-8e11-62286fdfa833

import Mathlib
import Definitions.hex_42.hex_bc.Def_GroundTheory_AutomorphicForms_HermitianDisc
import Definitions.hex_5a.hex_78.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Objects
import Definitions.hex_9d.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_FiniteCovolume_Examples
import Theorems.hex_73.hex_1e.Thm_P2M_GroundTheory_Heights__Heights_FiniteCovolume_GaussianPlane_single_mem_LaG_6a0401f15ddb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FiniteCovolume GroundTheory.Heights₂.Heights.FiniteCovolume.GaussianPlane
open NumberField GroundTheory.Automorphic Module Matrix MeasureTheory GroundTheory.Heights₂.Heights.FiniteCovolume
open scoped Pointwise ComplexOrder ENNReal
noncomputable section
namespace GroundTheory.Heights₂.Heights.FiniteCovolume.GaussianPlane
theorem _root_.solution : e0 ∈ LaG := single_mem_LaG 0
end GroundTheory.Heights₂.Heights.FiniteCovolume.GaussianPlane
