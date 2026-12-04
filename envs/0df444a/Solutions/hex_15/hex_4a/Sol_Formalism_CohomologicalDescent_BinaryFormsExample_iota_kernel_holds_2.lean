-- Prove2me | solution 2 for Formalism.CohomologicalDescent.BinaryFormsExample.iota_kernel_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T10:11:41.091297+00:00
-- url     : https://prove2.me/submissions/cd661b26-94ee-43e1-99c2-e21b25cddace

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_cd.hex_07.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_pairing_word_adjoint
import Theorems.hex_e6.hex_6c.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_mfact_cast_ne_zero
import Theorems.hex_ad.hex_15.Thm_Formalism_CohomologicalDescent_Symmetrization_symMap_apply_sum_words
import Theorems.hex_63.hex_c9.Thm_Formalism_CohomologicalDescent_Symmetrization_word_products_of_content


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
namespace Formalism.CohomologicalDescent.BinaryFormsExample
theorem _root_.solution : IotaKernel := by
  intro k V P R _ _ _ _ _ _ _ _ S B h n v hv z
  rw [symMap_apply_sum_words, map_sum, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun g _ => ?_
  rw [pairing_word_adjoint S B h, ← (word_products_of_content S g).2]
  have h1 := hv (cont g)
  unfold HidaSetting.iota at h1
  rw [(smul_eq_zero_iff_right (inv_ne_zero (mfact_cast_ne_zero _))).1 h1, map_zero]
end Formalism.CohomologicalDescent.BinaryFormsExample
