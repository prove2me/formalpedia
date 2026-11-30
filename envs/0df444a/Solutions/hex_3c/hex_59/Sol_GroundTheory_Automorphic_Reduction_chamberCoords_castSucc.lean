-- Prove2me | solution 1 for GroundTheory.Automorphic.Reduction.chamberCoords_castSucc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T09:38:28.314035+00:00
-- url     : https://prove2.me/submissions/572bb45f-9fbd-4829-a111-76e8d96a8c8b

import Mathlib
import Definitions.hex_d5.hex_74.Def_GroundTheory_AutomorphicForms_RealIwasawaSubgroups
import Definitions.hex_cf.hex_07.Def_GroundTheory_AutomorphicForms_ReductionLocalVolumeTorus
import Theorems.hex_04.hex_0b.Thm_GroundTheory_Automorphic_Reduction_chamberCoords_last
import Theorems.hex_4d.hex_d9.Thm_GroundTheory_Automorphic_coe_iwasawaHomeomorph_apply
import Theorems.hex_e5.hex_41.Thm_GroundTheory_Automorphic_diagUnipotentHomeomorph_apply
import Theorems.hex_a4.hex_54.Thm_GroundTheory_Automorphic_iwasawaDelta_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.coe_iwasawaHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.diagUnipotentHomeomorph_apply
attribute [local simp] GroundTheory.Automorphic.iwasawaDelta_one


attribute [local simp] GroundTheory.Automorphic.Reduction.chamberCoords_last

set_option autoImplicit false
open MeasureTheory Set Finset Real
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.Reduction
variable (m : ℕ)
namespace GroundTheory.Automorphic.Reduction
theorem _root_.solution (x : Fin (m + 1) → ℝ) (l : Fin m) :
    chamberCoords m x l.castSucc = x l.castSucc - x l.succ := by simp [chamberCoords]
end GroundTheory.Automorphic.Reduction
