-- Prove2me | Definitions.hex_42.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCmAdeleTensorEquivMixedFinite
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsCmAdeleTensorEquivMixedFinite
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T17:41:18.906363+00:00
-- url     : https://prove2.me/theorems/424baf79-d626-5d37-abf8-69e4736ea5c8
-- title:
--   Exists Cm Adele Tensor Equiv Mixed Finite
-- statement:
--   Definitions and structural lemmas for Exists Cm Adele Tensor Equiv Mixed Finite, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/ExistsCmAdeleTensorEquivMixedFinite.lean

import Mathlib
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_b4.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsTensorFiniteAdeleEquiv
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_c2.hex_00.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInfiniteAdeleTensorEquivMixedSpaceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain NumberField.mixedEmbedding Complex Classical
open scoped TensorProduct ContDiff nonZeroDivisors
namespace GlobalTheory.AdeleCM
end GlobalTheory.AdeleCM


