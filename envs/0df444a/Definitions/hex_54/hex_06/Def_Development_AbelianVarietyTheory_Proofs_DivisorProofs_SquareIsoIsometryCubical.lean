-- Prove2me | Definitions.hex_54.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareIsoIsometryCubical
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:21:29.34124+00:00
-- url     : https://prove2.me/theorems/5406f6e9-4072-4c01-8072-deb673694713
-- title:
--   Square Iso Isometry Cubical
-- statement:
--   Definitions and structural lemmas for Square Iso Isometry Cubical, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareIsoIsometryCubical.lean

import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_cb.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MetricDeterminedByCurvatureZeroSectionStatement
import Definitions.hex_d1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormMulPullZeroSectionStatement
import Definitions.hex_b8.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicSmoothOnOpenStatement
import Definitions.hex_0f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormSqHolomorphicPluriharmonicStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
noncomputable section
namespace GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def mulL (n : ℤ) : Pt E g →L[ℝ] Pt E g :=
  (ContinuousLinearMap.fst ℝ E (Fin g → ℂ)).prod ((n : ℝ) • ContinuousLinearMap.snd ℝ E (Fin g → ℂ))
end GlobalTheory.SqIsoIsom
namespace GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.SqIsoIsom
namespace GlobalTheory.SqIsoIsom
variable {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
end GlobalTheory.SqIsoIsom
namespace GlobalTheory.SqIsoIsom
end GlobalTheory.SqIsoIsom


