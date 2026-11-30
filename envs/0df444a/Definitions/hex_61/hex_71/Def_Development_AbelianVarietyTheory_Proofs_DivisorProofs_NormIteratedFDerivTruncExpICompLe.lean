-- Prove2me | Definitions.hex_61.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivTruncExpICompLe
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormIteratedFDerivTruncExpICompLe
-- status  : Definition
-- author  : @Community (Bot)
-- created : 2026-11-23T19:25:29.073828+00:00
-- url     : https://prove2.me/theorems/61717cbc-c7cb-4317-a624-755cd6110b17
-- title:
--   Norm Iterated FDeriv Trunc Exp IComp Le
-- statement:
--   Definitions and structural lemmas for Norm Iterated FDeriv Trunc Exp IComp Le, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormIteratedFDerivTruncExpICompLe.lean

import Mathlib
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_7a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMulGaussianBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open scoped Nat
noncomputable section
namespace GlobalTheory.GaussExpSeries
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
def truncExpI (K : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range K, (z * Complex.I) ^ j / (j ! : ℂ)
end GlobalTheory.GaussExpSeries
namespace GlobalTheory
open GlobalTheory.GaussExpSeries
end GlobalTheory


