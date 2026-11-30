-- Prove2me | solution 1 for GlobalTheory.T.exists_sub_mem_maximalIdeal_pointedEtaleNeighbourhood
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:48:10.801249+00:00
-- url     : https://prove2.me/submissions/d08544b5-6157-45cc-8cfc-bbd37df35c2a

import Mathlib
import Definitions.hex_7e.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealPointedEtaleNeighbourhoo
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_f8.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubMemMaximalIdealPointedEtaleNeighbourhooStatement
import Theorems.hex_92.hex_ae.Thm_GlobalTheory_Henselisation_EtNbhd_exists_sub_mem_maximalIdeal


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) (b : i.B), ∃ r : R, b - algebraMap R i.B r ∈ maximalIdeal i.B := by
  first | exact @GlobalTheory.Henselisation.EtNbhd.exists_sub_mem_maximalIdeal | exact GlobalTheory.Henselisation.EtNbhd.exists_sub_mem_maximalIdeal | (intros; apply GlobalTheory.Henselisation.EtNbhd.exists_sub_mem_maximalIdeal <;> assumption)
end _root_.GlobalTheory.T
