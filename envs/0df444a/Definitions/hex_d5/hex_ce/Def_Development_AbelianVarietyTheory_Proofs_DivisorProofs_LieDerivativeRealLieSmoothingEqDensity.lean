-- Prove2me | Definitions.hex_d5.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieDerivativeRealLieSmoothingEqDensity
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-08T01:37:56.858433+00:00
-- url     : https://prove2.me/theorems/d5ce29f1-ea93-510f-b4c0-7567a07928e4
-- title:
--   Lie Derivative Real Lie Smoothing Eq Density
-- statement:
--   Definitions and structural lemmas for Lie Derivative Real Lie Smoothing Eq Density, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieDerivativeRealLieSmoothingEqDensity.lean

import Mathlib
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory Filter Topology
open scoped ContDiff
namespace GlobalTheory.AutGrowth
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
namespace SmoothingDeriv
end SmoothingDeriv
end GlobalTheory.AutGrowth
end


