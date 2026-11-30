-- Prove2me | solution 1 for GlobalTheory.PtFib.card_stab_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:30:28.078635+00:00
-- url     : https://prove2.me/submissions/fd1835d7-7bcd-470f-95c8-afa6da6e4500

import Mathlib
import Definitions.hex_9c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemStabilizerIff
import Definitions.hex_de.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinsumOrbitsInvStabilizerCardMass
import Definitions.hex_79.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLieBundleIntersection

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical
open GlobalTheory GlobalTheory.PtFib
open MulAction GlobalTheory.MassConj
variable {H X : Type} [Group H] [MulAction H X]
namespace GlobalTheory.PtFib
theorem _root_.solution (t : H) (p : ConjPair H X) :
    Nat.card (stabilizer H (t • p)) = Nat.card (stabilizer H p) :=
  (Nat.card_congr (stabilizerEquivStabilizer (rfl : t • p = t • p)).toEquiv).symm
end GlobalTheory.PtFib
