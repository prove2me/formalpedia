-- Prove2me | Definitions.hex_cb.hex_fb.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_DixmierMalliavin_DixmierMalliavinFactorisationHolds
-- name    : CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_DixmierMalliavin_DixmierMalliavinFactorisationHolds
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T03:22:44.126487+00:00
-- url     : https://prove2.me/theorems/cbfb4187-46cd-55ad-9e89-bf285cbcabd2
-- title:
--   Dixmier Malliavin Factorisation Holds
-- statement:
--   Definitions and structural lemmas for Dixmier Malliavin Factorisation Holds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/PadicUnitaryWeights/DixmierMalliavin/DixmierMalliavinFactorisationHolds.lean

import Definitions.hex_b3.hex_13.Def_CompanionTheory_AutomorphicTheory_PadicUnitaryWeights_DixmierMalliavin_DecompDirection
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_50.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ClosedMatrixSubgroupTheorem
import Definitions.hex_65.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlueSmoothOfCompactSupportStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace CompanionTheory.DM
open GroundTheory.Automorphic GroundTheory.Automorphic.IsExpLieAlgebra GlobalTheory.Orb
open scoped Manifold ContDiff Topology
open NormedSpace Set MeasureTheory Filter
variable {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸]
end CompanionTheory.DM


