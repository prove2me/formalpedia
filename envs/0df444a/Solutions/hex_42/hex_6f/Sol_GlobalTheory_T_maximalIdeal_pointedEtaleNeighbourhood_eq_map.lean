-- Prove2me | solution 1 for GlobalTheory.T.maximalIdeal_pointedEtaleNeighbourhood_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:50.668044+00:00
-- url     : https://prove2.me/submissions/987d5b0e-b29d-47e3-8e9d-ac22b0a38677

import Mathlib
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMap
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_a8.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaximalIdealPointedEtaleNeighbourhoodEqMapStatement
import Theorems.hex_d9.hex_b7.Thm_GlobalTheory_Henselisation_EtNbhd_maximalIdeal_B_eq_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing GlobalTheory.Henselisation
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R), maximalIdeal i.B = (maximalIdeal R).map (algebraMap R i.B) := by
  first | exact @GlobalTheory.Henselisation.EtNbhd.maximalIdeal_B_eq_map | exact GlobalTheory.Henselisation.EtNbhd.maximalIdeal_B_eq_map | (intros; apply GlobalTheory.Henselisation.EtNbhd.maximalIdeal_B_eq_map <;> assumption)
end _root_.GlobalTheory.T
