-- Prove2me | Definitions.hex_e6.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIntegralUnramified
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CosetIntegralUnramified
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T19:14:50.749807+00:00
-- url     : https://prove2.me/theorems/e685a0a8-1f8f-4270-822c-6877278673f4
-- title:
--   Coset Integral Unramified
-- statement:
--   Definitions and structural lemmas for Coset Integral Unramified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CosetIntegralUnramified.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set
open scoped ENNReal NNReal
namespace GlobalTheory.CompanionTheory.CosetSum
variable {G : Type} [AddCommGroup G] [MeasurableSpace G] [MeasurableAdd G]
def fib (H : AddSubgroup G) (c : G ⧸ H) : Set G := (QuotientAddGroup.mk : G → G ⧸ H) ⁻¹' {c}
end GlobalTheory.CompanionTheory.CosetSum


