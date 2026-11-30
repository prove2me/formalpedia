-- Prove2me | Definitions.hex_89.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAt
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T10:53:20.197377+00:00
-- url     : https://prove2.me/theorems/894e61a4-339b-4ed8-be19-9cf920ead14b
-- title:
--   Cont Diff On Frame At
-- statement:
--   Definitions and structural lemmas for Cont Diff On Frame At, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContDiffOnFrameAt.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_50.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodMapMoebiusDenomUnit
import Definitions.hex_c5.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFormSmoothOnCover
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
open Matrix Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
namespace GlobalTheory.TorsionForm.FrameSmooth
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {B : Set E}
def EntSmooth {ι κ : Type} (f : E → Matrix ι κ ℂ) (B : Set E) : Prop :=
  ∀ i j, ContDiffOn ℝ ∞ (fun b => f b i j) B
end GlobalTheory.TorsionForm.FrameSmooth
namespace GlobalTheory.TorsionForm.Gauge
end GlobalTheory.TorsionForm.Gauge


