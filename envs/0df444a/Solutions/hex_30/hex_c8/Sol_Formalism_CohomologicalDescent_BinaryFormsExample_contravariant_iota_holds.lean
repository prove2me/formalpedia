-- Prove2me | solution 1 for Formalism.CohomologicalDescent.BinaryFormsExample.contravariant_iota_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T15:49:48.394716+00:00
-- url     : https://prove2.me/submissions/2a0a249d-27ef-466d-9707-47d7b46d4c3b

import Definitions.hex_23.hex_34.Def_Formalism_PieriBlockIdeals_LemmaDSkeletonUnit
import Definitions.hex_ef.hex_1b.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_Symmetrization
import Definitions.hex_61.hex_ef.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_DividedPowerZeroZeroVector
import Definitions.hex_f0.hex_bc.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_BinaryFormsExample
import Theorems.hex_61.hex_18.Thm_Formalism_CohomologicalDescent_BinaryFormsExample_contravariant_word_holds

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
theorem _root_.solution : ContraIota := by
  intro k V P R _ _ _ _ _ _ _ S B h n m u v
  obtain ⟨h1, h2⟩ := (contravariant_word_holds k V P R S B h n u v).2 m
  obtain ⟨-, h4⟩ := (contravariant_word_holds k V P R S B h n v u).2 m
  unfold HidaSetting.iota
  constructor
  · rw [map_smul, LinearMap.smul_apply, map_smul, h1]
  · rw [map_smul, map_smul, LinearMap.smul_apply, h4]
end Formalism.CohomologicalDescent.BinaryFormsExample
