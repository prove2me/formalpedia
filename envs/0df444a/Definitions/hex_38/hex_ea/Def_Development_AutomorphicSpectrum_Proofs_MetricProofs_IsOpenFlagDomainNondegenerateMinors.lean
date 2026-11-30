-- Prove2me | Definitions.hex_38.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinors
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T09:00:54.29791+00:00
-- url     : https://prove2.me/theorems/38eab1a5-9e89-4fb3-83db-493837fea3e9
-- title:
--   Is Open Flag Domain Nondegenerate Minors
-- statement:
--   Definitions and structural lemmas for Is Open Flag Domain Nondegenerate Minors, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/IsOpenFlagDomainNondegenerateMinors.lean

import Mathlib
import Definitions.hex_4b.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_InFlagDomainOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB
open Matrix
open scoped ComplexOrder
namespace GramSchmidtFlag
variable {N : ℕ}
def elem (k : Fin N) (w : Fin N → ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun a b => (if a = b then 1 else 0) + (if a = k then w b else 0)
end GramSchmidtFlag
end GlobalTheory.CompanionTheory.Ar.PB


