-- Prove2me | Definitions.hex_ce.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedEntriesBoundedSiegelReduced
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedEntriesBoundedSiegelReduced
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T03:14:20.015217+00:00
-- url     : https://prove2.me/theorems/ce877820-8d78-5870-9199-454093f3f11c
-- title:
--   Balanced Entries Bounded Siegel Reduced
-- statement:
--   Definitions and structural lemmas for Balanced Entries Bounded Siegel Reduced, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/BalancedEntriesBoundedSiegelReduced.lean

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_71.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelUnipotentInverseEntriesBoundedStatement
import Definitions.hex_a1.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BalancedIntMatrixTriangularGramAdjointWeightedSqStatement
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelDomainLowerBlockEqZeroOfLargeGapStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.RedTh NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
namespace GlobalTheory.RedTh
end GlobalTheory.RedTh


