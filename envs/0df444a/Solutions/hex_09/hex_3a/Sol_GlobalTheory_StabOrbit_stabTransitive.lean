-- Prove2me | solution 1 for GlobalTheory.StabOrbit.stabTransitive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T19:41:19.573482+00:00
-- url     : https://prove2.me/submissions/9b0dc7b2-0f02-49f8-b0b0-b0be09606088

import Mathlib
import Definitions.hex_b4.hex_73.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_StabilizerLattices
import Definitions.hex_b6.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualStabilizer
import Definitions.hex_02.hex_69.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabTransitiveOfLemmas
import Definitions.hex_24.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SelfDualLatticesUnramifiedPlaceNoHypothesisStatement
import Definitions.hex_e2.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_StabSelfDualLatticeTransitiveOnLength
import Theorems.hex_c6.hex_40.Thm_GlobalTheory_Proof_SelfDualStabilizer_stabTransitive_iff
import Theorems.hex_07.hex_ce.Thm_GlobalTheory_StabOrbit_stabTransitive_of_lemmas
import Theorems.hex_c7.hex_d2.Thm_GlobalTheory_T_selfDual_lattices_unramified_place_no_hypothesis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.StabOrbit
namespace GlobalTheory.StabOrbit
theorem _root_.solution : GlobalTheory.IndefiniteRowSideFullHecke.SelfDualLatticeStabilizers.StabTransitive :=
  GlobalTheory.Proof.SelfDualStabilizer.stabTransitive_iff.1 (stabTransitive_of_lemmas GlobalTheory.T.selfDual_lattices_unramified_place_no_hypothesis)
end GlobalTheory.StabOrbit
