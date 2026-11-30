-- Prove2me | solution 1 for GlobalTheory.Mem.TruePeriods.discr_lamOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T22:17:01.609964+00:00
-- url     : https://prove2.me/submissions/ff975f28-1fd9-4716-9199-8eaa9a2a9dd7

import Mathlib
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_Retie
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_EisGEqZeroOfInfinite
import Definitions.hex_ac.hex_72.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ExistsPowPrincipalFractionalIdeal
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
import Definitions.hex_46.hex_59.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemInvMulDifferent
import Definitions.hex_7b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPeriodPairBaseLat
import Definitions.hex_7a.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeanSquareEvenThetaTwelfthRootInvariant
import Theorems.hex_d1.hex_95.Thm_GlobalTheory_Mem_TruePeriods_lamOf_one
import Theorems.hex_b3.hex_28.Thm_GlobalTheory_Mem_TruePeriods_lamOf_eq_map
import Theorems.hex_3f.hex_77.Thm_GlobalTheory_Mem_TruePeriods_delta_ne_zero
import Theorems.hex_1c.hex_a5.Thm_GlobalTheory_Mem_Per_Model_discr_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.Mem.Per GlobalTheory.Glob
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.TruePeriods
variable {D : D7} {δ : ℂ} {M : IntermediateField ℚ ℂ}
namespace GlobalTheory.Mem.TruePeriods
theorem _root_.solution (h : IsDiscriminantTwelfthRootOfIdealLattice D D.host.ccK δ) : TaylorLogMetric.discr (lamOf D D.host.ccK δ) = 1 := by
  rw [lamOf_eq_map, Model.discr_map _ _ (delta_ne_zero h), ← lamOf_one, ← h,
    inv_mul_cancel₀ (pow_ne_zero _ (delta_ne_zero h))]
end GlobalTheory.Mem.TruePeriods
