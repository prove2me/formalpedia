-- Prove2me | Definitions.hex_2d.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HformSingleApply
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T10:51:47.615245+00:00
-- url     : https://prove2.me/theorems/2d23449a-00f5-595a-b1ad-3825fd1b7b5f
-- title:
--   Hform Single Apply
-- statement:
--   Definitions and structural lemmas for Hform Single Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HformSingleApply.lean

import Definitions.hex_e3.hex_17.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TwistChoiceExample
import Definitions.hex_8b.hex_fd.Def_Formalism_LocalToGlobal_IndefiniteReal_CxLemmas
import Definitions.hex_a8.hex_1c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
namespace GlobalTheory.DualFinitelyGenerated
variable {K : Type} [Field K] [NumberField K] [StarRing K] {d : ℕ}
end GlobalTheory.DualFinitelyGenerated


