-- Prove2me | Definitions.hex_39.hex_f3.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
-- name    : Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedSlopeExcessDecomposition
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-22T18:01:27.235802+00:00
-- url     : https://prove2.me/theorems/39f3ae21-3b08-4fb7-88fb-d2610d127657
-- title:
--   Weighted Slope Excess Decomposition
-- statement:
--   Definitions and structural lemmas for Weighted Slope Excess Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SizeWindowBrackets/ChainSlopeWindows/WeightedSlopeExcessDecomposition.lean

import Definitions.hex_0c.hex_13.Def_Formalism_SizeWindowBrackets_ClaimGaFree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.LFunctionChainParameters.UnitWeightPartition
open Finset
variable {ι κ : Type*} [DecidableEq ι]
end Formalism.LFunctionChainParameters.UnitWeightPartition


