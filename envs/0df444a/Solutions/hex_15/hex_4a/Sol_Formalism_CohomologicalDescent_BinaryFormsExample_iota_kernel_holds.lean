-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.iota_kernel_holds
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-01T07:00:47.092688+00:00
-- url     : https://prove2.me/submissions/2a0f2514-c672-40e5-abdf-ecf3349d7467

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_ad.hex_15.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_apply_sum_words
import Theorems.hex_19.hex_4e.Thm_Formalism_CohomologicalDescent_Symmetrization_word_specification_holds
import Theorems.hex_30.hex_c8.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_contravariant_iota_holds
import Theorems.hex_e6.hex_6c.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mfact_cast_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.BinaryFormsExample
open Formalism.CohomologicalDescent.Symmetrization

theorem solution : IotaKernel := by
  intro k V P R _ _ _ _ _ _ _ _ S B hB n v hv z
  rw [Symmetrization.symMap_apply_sum_words, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero (fun g _ => ?_)
  rw [← (Symmetrization.word_specification_holds k V P R S n g).1]
  have h := (contravariant_iota_holds k V P R S B hB n (cont g) (z g) v).1
  rw [hv, map_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (mfact_cast_ne_zero _))

