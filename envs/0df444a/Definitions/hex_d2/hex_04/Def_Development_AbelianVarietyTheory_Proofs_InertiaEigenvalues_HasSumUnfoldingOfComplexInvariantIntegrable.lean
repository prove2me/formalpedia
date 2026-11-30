-- Prove2me | Definitions.hex_d2.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumUnfoldingOfComplexInvariantIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSumUnfoldingOfComplexInvariantIntegrable
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:33:27.614056+00:00
-- url     : https://prove2.me/theorems/d2045d90-51da-5f83-bdef-069f7dc492d1
-- title:
--   Has Sum Unfolding Of Complex Invariant Integrable
-- statement:
--   Definitions and structural lemmas for Has Sum Unfolding Of Complex Invariant Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HasSumUnfoldingOfComplexInvariantIntegrable.lean

import Mathlib
import Definitions.hex_3d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicUnitriangularMulMemUnipotentTimesIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Formalism.UG GlobalTheory.CuspRep MeasureTheory
open scoped ENNReal
namespace GlobalTheory.UnfoldCplx
variable {α ι : Type} [MeasurableSpace α] [Countable ι]
end GlobalTheory.UnfoldCplx


