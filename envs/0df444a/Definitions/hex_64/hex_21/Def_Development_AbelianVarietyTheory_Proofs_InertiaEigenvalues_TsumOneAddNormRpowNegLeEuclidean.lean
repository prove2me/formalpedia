-- Prove2me | Definitions.hex_64.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TsumOneAddNormRpowNegLeEuclidean
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:45:09.473357+00:00
-- url     : https://prove2.me/theorems/64218618-a4ee-5a83-a2c5-9f03d63cc9a4
-- title:
--   Tsum One Add Norm Rpow Neg Le Euclidean
-- statement:
--   Definitions and structural lemmas for Tsum One Add Norm Rpow Neg Le Euclidean, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/TsumOneAddNormRpowNegLeEuclidean.lean

import Mathlib
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Metric Module
open scoped ENNReal
namespace GlobalTheory.LatticeCount
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
end GlobalTheory.LatticeCount


