-- Prove2me | Definitions.hex_fd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianIteratedFDerivWeightedExpBounded
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaussianIteratedFDerivWeightedExpBounded
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-24T20:28:50.716806+00:00
-- url     : https://prove2.me/theorems/fddcdee3-1ce5-4755-aad5-dfdb3d0fa9dd
-- title:
--   Gaussian Iterated FDeriv Weighted Exp Bounded
-- statement:
--   Definitions and structural lemmas for Gaussian Iterated FDeriv Weighted Exp Bounded, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaussianIteratedFDerivWeightedExpBounded.lean

import Mathlib
import Definitions.hex_76.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PowForm
import Definitions.hex_7a.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolyMulGaussianBounded
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
noncomputable section
namespace GlobalTheory.GaussDerivBound
open scoped Nat
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
end GlobalTheory.GaussDerivBound


