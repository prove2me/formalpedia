-- Prove2me | solution 1 for GlobalTheory.MinusculeCosetsProof.exists_of_mem_doubleCosetK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:53:03.843445+00:00
-- url     : https://prove2.me/submissions/7942a34f-7386-42b1-87ae-62e41cf7040a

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
theorem _root_.solution {t g : GL (Fin n) F} (hg : g ∈ doubleCosetK O t) :
    ∃ k : GL (Fin n) O,
      latticeOf O g = latticeOf O (Matrix.GeneralLinearGroup.map (algebraMap O F) k * t) := by
  obtain ⟨_, ⟨k, rfl⟩, k₂, hk₂, rfl⟩ := hg
  exact ⟨k, latticeOf_mul O _ _ hk₂⟩
end GlobalTheory.MinusculeCosetsProof
