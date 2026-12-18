-- Prove2me | Definitions.hex_2a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDecompositionSubgroupIff
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemDecompositionSubgroupIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T10:10:42.932866+00:00
-- url     : https://prove2.me/theorems/2a570079-9ca1-5ddc-941d-e0735fcacf0d
-- title:
--   Mem Decomposition Subgroup Iff
-- statement:
--   Definitions and structural lemmas for Mem Decomposition Subgroup Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MemDecompositionSubgroupIff.lean

import Mathlib
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Statement
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_11.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CmSubfieldsCompositumClosed
import Definitions.hex_05.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ValuationPlacesCompatibleTower
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual
open scoped Pointwise
namespace GlobalTheory.QuadSplit
end GlobalTheory.QuadSplit


