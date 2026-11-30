-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.inclVec_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:03:23.904494+00:00
-- url     : https://prove2.me/submissions/2d7e2614-16ce-4507-978e-a4b359422de2

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
import Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
import Theorems.hex_39.hex_61.Thm_GlobalTheory_MinusculeCosetsProof_inclVec_apply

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
theorem _root_.solution (A : Matrix (Fin n) (Fin n) O) (v : Fin n → O) :
    inclVec O F n (A *ᵥ v) = A.map (algebraMap O F) *ᵥ inclVec O F n v := by
  funext i
  simp [inclVec_apply, Matrix.mulVec, dotProduct, map_sum]
end GlobalTheory.MinusculeCosetsProof
