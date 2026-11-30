-- Prove2me | Definitions.hex_1f.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_Hilbert90TensorPadicUnramifiedExtension
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-30T15:50:09.872101+00:00
-- url     : https://prove2.me/theorems/1f29966e-f3af-5494-ac9c-4f7af6a4481e
-- title:
--   Hilbert90 Tensor Padic Unramified Extension
-- statement:
--   Definitions and structural lemmas for Hilbert90 Tensor Padic Unramified Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/Hilbert90TensorPadicUnramifiedExtension.lean

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_08.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemilinearFixedSpan
import Definitions.hex_87.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobQFixedMemRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
namespace GlobalTheory.LKMid
section HilbertNinety
variable (p : ℕ) [Fact p.Prime]
variable (B : Type) [CommRing B] [Algebra ℚ_[p] B]
end HilbertNinety
end GlobalTheory.LKMid
namespace GlobalTheory.LKMid
end GlobalTheory.LKMid


