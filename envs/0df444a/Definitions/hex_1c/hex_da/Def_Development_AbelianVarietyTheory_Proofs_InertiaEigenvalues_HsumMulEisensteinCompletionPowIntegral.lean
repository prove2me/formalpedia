-- Prove2me | Definitions.hex_1c.hex_da.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HsumMulEisensteinCompletionPowIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HsumMulEisensteinCompletionPowIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T11:18:05.875736+00:00
-- url     : https://prove2.me/theorems/1cda3478-1531-5710-a179-19598b094a86
-- title:
--   Hsum Mul Eisenstein Completion Pow Integral
-- statement:
--   Definitions and structural lemmas for Hsum Mul Eisenstein Completion Pow Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HsumMulEisensteinCompletionPowIntegral.lean

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
namespace GlobalTheory.BKGal.JumpDR
section General
variable {O K : Type} [CommRing O] [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  {l e a : ℕ} [Fact l.Prime] [NormedAlgebra ℚ_[l] K] [NeZero e] [CompleteSpace K] [NeZero a]
  {ι : Type} [Fintype ι] [DecidableEq ι]
end General
end GlobalTheory.BKGal.JumpDR


