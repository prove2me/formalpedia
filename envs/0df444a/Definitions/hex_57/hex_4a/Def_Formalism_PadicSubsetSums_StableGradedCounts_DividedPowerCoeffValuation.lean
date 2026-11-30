-- Prove2me | Definitions.hex_57.hex_4a.Def_Formalism_PadicSubsetSums_StableGradedCounts_DividedPowerCoeffValuation
-- name    : Formalism_PadicSubsetSums_StableGradedCounts_DividedPowerCoeffValuation
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T04:42:37.893053+00:00
-- url     : https://prove2.me/theorems/574af20b-4da3-5dec-bce7-4297dc45f8f9
-- title:
--   Divided Power Coeff Valuation
-- statement:
--   Definitions and structural lemmas for Divided Power Coeff Valuation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PadicSubsetSums/StableGradedCounts/DividedPowerCoeffValuation.lean

import Definitions.hex_0e.hex_cb.Def_Formalism_PadicSubsetSums_CentralIdempotents_GL2UnipotentBruhatDecomposition
import Definitions.hex_4e.hex_66.Def_Formalism_PadicSubsetSums_StableGradedCounts_FrobeniusDifferenceDividedPower
import Definitions.hex_62.hex_b0.Def_Formalism_PadicSubsetSums_StableGradedCounts_LiftingTheExponent
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_d9.hex_cd.Def_Formalism_PadicSubsetSums_StableGradedCounts_PadicValCardGL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.IrreducibleCountingLemmas.WindowSums
open Polynomial TensorProduct
section Frame
open scoped Matrix
variable {O A : Type} [CommRing O] [CommRing A] [Algebra O A]
end Frame
end Formalism.IrreducibleCountingLemmas.WindowSums


