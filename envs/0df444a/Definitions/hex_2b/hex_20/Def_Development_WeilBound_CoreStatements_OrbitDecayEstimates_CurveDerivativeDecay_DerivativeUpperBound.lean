-- Prove2me | Definitions.hex_2b.hex_20.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_DerivativeUpperBound
-- name    : Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_DerivativeUpperBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-04T13:40:32.904484+00:00
-- url     : https://prove2.me/theorems/2b20ca19-1a47-5f08-a62a-6015c3a30314
-- title:
--   Derivative Upper Bound
-- statement:
--   Definitions and structural lemmas for Derivative Upper Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/DerivativeUpperBound.lean

import Definitions.hex_f5.hex_bb.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_HIntegrability
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset MeasureTheory Formalism.REAL Formalism.MainNotions.S Filter Topology GlobalTheory.CompanionTheory.PairingAnalysis
open scoped InnerProductSpace ENNReal
namespace CompanionTheory.Lime.T3
open ReciprocityTheory.ChartRestriction.DS (smD smE actM)
end CompanionTheory.Lime.T3


