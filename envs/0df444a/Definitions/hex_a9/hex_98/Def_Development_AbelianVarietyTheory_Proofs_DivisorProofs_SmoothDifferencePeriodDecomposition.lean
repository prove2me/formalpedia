-- Prove2me | Definitions.hex_a9.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDifferencePeriodDecomposition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:05.715678+00:00
-- url     : https://prove2.me/theorems/a9985dc1-fe31-4bea-af18-21a6fc231d1e
-- title:
--   Smooth Difference Period Decomposition
-- statement:
--   Definitions and structural lemmas for Smooth Difference Period Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmoothDifferencePeriodDecomposition.lean

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm MeasureTheory
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm.Hadamard
def meanD {V F : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (f : V → F) (p : V × V) : V →L[ℝ] F :=
  ∫ t in Icc (0 : ℝ) 1, fderiv ℝ f (p.1 + t • p.2)
end GlobalTheory.TorsionForm.Hadamard


