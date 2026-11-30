-- Prove2me | Definitions.hex_65.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsOfMemDoubleCosetK
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T04:51:39.554381+00:00
-- url     : https://prove2.me/theorems/65d005f3-2243-41f4-85b6-d627d380907c
-- title:
--   Exists Of Mem Double Coset K
-- statement:
--   Definitions and structural lemmas for Exists Of Mem Double Coset K, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsOfMemDoubleCosetK.lean

import Mathlib
import Definitions.hex_a0.hex_7c.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_LatticeCosetUniformizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace GlobalTheory.MinusculeCosetsProof
open Matrix IsLocalRing GlobalTheory.IndefiniteRowSideFullHecke.LatticeCosetUniformizer
section General
variable {O F : Type} [CommRing O] [Field F] [Algebra O F] {n : ℕ}
def intLattice (F : Type) [Field F] [Algebra O F] (A : Matrix (Fin n) (Fin n) O) :
    Submodule O (Fin n → F) :=
  LinearMap.range ((inclVec O F n).comp A.mulVecLin)
variable [IsLocalRing O]
end General
end GlobalTheory.MinusculeCosetsProof


