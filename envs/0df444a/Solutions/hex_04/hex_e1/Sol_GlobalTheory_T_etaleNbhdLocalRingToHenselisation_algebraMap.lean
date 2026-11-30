-- Prove2me | solution 1 for GlobalTheory.T.etaleNbhdLocalRingToHenselisation_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:50:53.465615+00:00
-- url     : https://prove2.me/submissions/a0ac26f0-02a1-48ef-9fa5-45234ec6470f

import Mathlib
import Definitions.hex_8a.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMap
import Mathlib
import Definitions.hex_f4.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InstPreorder
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleNbhdLocalRingToHenselisationAlgebraMapStatement
import Theorems.hex_5b.hex_de.Thm_GlobalTheory_Henselisation_Hens_of_algebraMap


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
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsLocalRing R] (i : EtNbhd R) (r : R), Hens.of i (algebraMap R i.B r) = algebraMap R (Hens R) r := by
  first | exact @GlobalTheory.Henselisation.Hens.of_algebraMap | exact GlobalTheory.Henselisation.Hens.of_algebraMap | (intros; apply GlobalTheory.Henselisation.Hens.of_algebraMap <;> assumption)
end _root_.GlobalTheory.T
