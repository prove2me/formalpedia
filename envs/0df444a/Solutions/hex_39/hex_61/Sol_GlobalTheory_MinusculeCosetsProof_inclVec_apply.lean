-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.inclVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:09.341515+00:00
-- url     : https://prove2.me/submissions/5148faf4-d730-4689-b521-91e93ccdfed8

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
namespace GlobalTheory.MinusculeCosetsProof
theorem _root_.solution (v : Fin n → O) (i : Fin n) : inclVec O F n v i = algebraMap O F (v i) := rfl
end GlobalTheory.MinusculeCosetsProof
