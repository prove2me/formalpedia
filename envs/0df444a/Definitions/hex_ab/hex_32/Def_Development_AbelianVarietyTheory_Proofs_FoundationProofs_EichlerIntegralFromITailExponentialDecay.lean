-- Prove2me | Definitions.hex_ab.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromITailExponentialDecay
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_EichlerIntegralFromITailExponentialDecay
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T15:57:08.372488+00:00
-- url     : https://prove2.me/theorems/ab327ed1-2834-589a-8043-f6e66193a98f
-- title:
--   Eichler Integral From ITail Exponential Decay
-- statement:
--   Definitions and structural lemmas for Eichler Integral From ITail Exponential Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/EichlerIntegralFromITailExponentialDecay.lean

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_eb.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CauchyParallelogramUpperHalfPlaneStatement
import Definitions.hex_16.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegrableOnVerticalRayNormIntegralLeStatement
import Definitions.hex_a7.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TopSideIntegralTendstoZeroStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open MeasureTheory Filter Topology Set
namespace GlobalTheory.HeckeFamilyMatrices
end GlobalTheory.HeckeFamilyMatrices


