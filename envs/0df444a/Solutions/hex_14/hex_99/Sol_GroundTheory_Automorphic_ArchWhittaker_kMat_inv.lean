-- Prove2me | solution 1 for GroundTheory.Automorphic.ArchWhittaker.kMat_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:16:47.609058+00:00
-- url     : https://prove2.me/submissions/cf9a3fcc-72f3-45bf-b6e4-f53c8004a738

import Mathlib
import Definitions.hex_90.hex_3c.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_Frechet
import Definitions.hex_e9.hex_57.Def_GroundTheory_AutomorphicForms_HarishChandraRegularity
import Definitions.hex_1b.hex_b3.Def_GroundTheory_AutomorphicForms_RealGroupsKAK
import Definitions.hex_81.hex_8e.Def_GroundTheory_AutomorphicForms_ArchimedeanWhittaker_FiltrationCocycleLiftCriterion
import Theorems.hex_82.hex_00.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_add
import Theorems.hex_eb.hex_af.Thm_GroundTheory_Automorphic_ArchWhittaker_kMat_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.ArchWhittaker
open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator
namespace GroundTheory.Automorphic.ArchWhittaker
theorem _root_.solution (θ : ℝ) : (kMat θ)⁻¹ = kMat (-θ) := by
  rw [inv_eq_iff_mul_eq_one, ← kMat_add, add_neg_cancel, kMat_zero]
end GroundTheory.Automorphic.ArchWhittaker
