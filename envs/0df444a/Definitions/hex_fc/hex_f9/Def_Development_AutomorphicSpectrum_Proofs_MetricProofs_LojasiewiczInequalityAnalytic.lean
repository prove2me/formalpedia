-- Prove2me | Definitions.hex_fc.hex_f9.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_LojasiewiczInequalityAnalytic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T09:11:14.273083+00:00
-- url     : https://prove2.me/theorems/fcf9e234-4713-4cc5-b38a-9fd4dd666fbf
-- title:
--   Lojasiewicz Inequality Analytic
-- statement:
--   Definitions and structural lemmas for Lojasiewicz Inequality Analytic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/LojasiewiczInequalityAnalytic.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology Metric
noncomputable section
namespace GlobalTheory.CompanionTheory.Loj
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
def dirDeriv (v : E) (h : E → ℂ) : E → ℂ := fun y => fderiv ℂ h y v
end GlobalTheory.CompanionTheory.Loj


