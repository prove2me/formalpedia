-- Prove2me | Definitions.hex_74.hex_df.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_HalfPlaneMeasureInvariantProof
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T10:57:50.636247+00:00
-- url     : https://prove2.me/theorems/74df9d99-a225-4017-a0a0-3d444cd90138
-- title:
--   Half Plane Measure Invariant Proof
-- statement:
--   Definitions and structural lemmas for Half Plane Measure Invariant Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/JacquetLanglands/TorusKernels/HalfPlaneMeasureInvariantProof.lean

import Definitions.hex_b5.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ComplexMinusRealLineMeasureCoordinates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal NNReal
namespace UpperTheory.Esk.HalfPlaneMeasureLemmas
open UpperTheory.Esk
def U : Set ℂ := {z | z.im ≠ 0}
def val (z : P) : ℂ := z.1
def mk (z : ℂ) (hz : z.im ≠ 0) : P := ⟨z, hz⟩
def rho (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (1 / z.im ^ 2)
def F (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ := num g z / den g z
def D (g : GL (Fin 2) ℝ) (z : ℂ) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.toSpanSingleton ℂ ((g.val.det : ℂ) / den g z ^ 2)).restrictScalars ℝ
end UpperTheory.Esk.HalfPlaneMeasureLemmas
namespace UpperTheory.Esk
end UpperTheory.Esk


