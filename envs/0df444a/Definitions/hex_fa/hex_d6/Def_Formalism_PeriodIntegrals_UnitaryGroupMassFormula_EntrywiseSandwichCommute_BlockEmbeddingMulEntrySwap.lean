-- Prove2me | Definitions.hex_fa.hex_d6.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EntrywiseSandwichCommute_BlockEmbeddingMulEntrySwap
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_EntrywiseSandwichCommute_BlockEmbeddingMulEntrySwap
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T20:38:28.18289+00:00
-- url     : https://prove2.me/theorems/fad60765-b764-4ad5-80fd-aca371f6b1e0
-- title:
--   Block Embedding Mul Entry Swap
-- statement:
--   Definitions and structural lemmas for Block Embedding Mul Entry Swap, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/EntrywiseSandwichCommute/BlockEmbeddingMulEntrySwap.lean

import Mathlib
import Definitions.hex_fb.hex_3d.Def_Formalism_PeriodIntegrals_RTTIndependence
import Definitions.hex_16.hex_41.Def_Formalism_YangianSpanCharacter_YangianRTTProofs_RttRelation
import Definitions.hex_01.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FirstEmbeddingOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace PI.QmSandwichWork
open Matrix Formalism.YangianSpanCharacter.T Formalism.FourierDecayAlt.P.W
variable {A : Type} [Ring A] [Algebra ℂ A]
end PI.QmSandwichWork


