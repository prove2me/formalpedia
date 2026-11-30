-- Prove2me | Definitions.hex_96.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrime
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryMulIntegralAtSplitPrime
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T16:35:24.629501+00:00
-- url     : https://prove2.me/theorems/9662532c-046f-5936-9e69-07b6c6d43a10
-- title:
--   Exists Unitary Mul Integral At Split Prime
-- statement:
--   Definitions and structural lemmas for Exists Unitary Mul Integral At Split Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsUnitaryMulIntegralAtSplitPrime.lean

import Mathlib
import Definitions.hex_a3.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_StrongApproximationUnitaryCongruence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped BigOperators
namespace GlobalTheory.UnIntApprox
open Filter Topology
end GlobalTheory.UnIntApprox


