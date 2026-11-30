-- Prove2me | Definitions.hex_c1.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
-- name    : Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NormDiscriminantSuperlatticeOddIndexEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T21:10:25.201816+00:00
-- url     : https://prove2.me/theorems/c1d8a830-31de-4be7-9fdd-28c202ed3d13
-- title:
--   Norm Discriminant Superlattice Odd Index Eq
-- statement:
--   Definitions and structural lemmas for Norm Discriminant Superlattice Odd Index Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/NormDiscriminantSuperlatticeOddIndexEq.lean

import Mathlib
import Definitions.hex_08.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LatIntZero
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulPowTwoLeTripleProdOfGe
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WeierstrassPSuperlatticeHalfPeriodProdStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.MomOne GlobalTheory.MomN PowerSeries
open scoped ComplexConjugate
namespace GlobalTheory.MomDisc
variable {q : ℕ} [Fact q.Prime]
end GlobalTheory.MomDisc


