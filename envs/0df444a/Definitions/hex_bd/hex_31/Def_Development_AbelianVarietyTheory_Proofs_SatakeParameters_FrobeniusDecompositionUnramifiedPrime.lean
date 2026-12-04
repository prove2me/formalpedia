-- Prove2me | Definitions.hex_bd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrime
-- name    : Development_AbelianVarietyTheory_Proofs_SatakeParameters_FrobeniusDecompositionUnramifiedPrime
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T22:31:08.392962+00:00
-- url     : https://prove2.me/theorems/bd311497-d973-5ac3-bdc4-d88226b962fe
-- title:
--   Frobenius Decomposition Unramified Prime
-- statement:
--   Definitions and structural lemmas for Frobenius Decomposition Unramified Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FrobeniusDecompositionUnramifiedPrime.lean

import Mathlib
import Definitions.hex_f4.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GlobSpecOfExists
import Definitions.hex_a9.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCompleteDvrPrimitiveRoot
import Definitions.hex_4c.hex_bf.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Decomp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.L2.Col Formalism.BasicNotions
open scoped Pointwise
namespace GlobalTheory.UnramifiedFrobenius
end GlobalTheory.UnramifiedFrobenius


