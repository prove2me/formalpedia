-- Prove2me | Definitions.hex_ab.hex_b4.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
-- name    : Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_OneLeHsG
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T08:43:41.580574+00:00
-- url     : https://prove2.me/theorems/abb49f92-8892-4ec9-b571-69adb4da7b27
-- title:
--   One Le Hs G
-- statement:
--   Definitions and structural lemmas for One Le Hs G, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/OrbitDecayEstimates/CurveDerivativeDecay/OneLeHsG.lean

import Definitions.hex_09.hex_7e.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FrobeniusBoundOfMulNearOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Metric Formalism.REAL
open scoped ENNReal
noncomputable section
namespace CompanionTheory.Lime.T3
section frob
open scoped Matrix.Norms.Frobenius
end frob
def nearSet {n : ℕ} (ε : Fin n → Bool) (δ : ℝ) : Set (UJ ε) := {k | hs (coeMatrixAlt ε k - 1) ≤ δ ^ 2}
end CompanionTheory.Lime.T3


