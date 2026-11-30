-- Prove2me | Definitions.hex_2e.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseCurvatureTermsSumZero
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T11:07:41.460038+00:00
-- url     : https://prove2.me/theorems/2efb9377-f55f-479b-b4f8-1ed7b31d7976
-- title:
--   Base Curvature Terms Sum Zero
-- statement:
--   Definitions and structural lemmas for Base Curvature Terms Sum Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseCurvatureTermsSumZero.lean

import Mathlib
import Definitions.hex_3c.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicConnectionAddSection
import Definitions.hex_5a.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeWedgeAnticomm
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
open Matrix Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
namespace GlobalTheory.BaseSecondDeriv
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
def dEps (ε : ℂ) (φ : E → ℂ) (b v : E) : ℂ :=
  (1 / 2 : ℂ) * (fderiv ℝ φ b v + ε * fderiv ℝ φ b (Complex.I • v))
end GlobalTheory.BaseSecondDeriv


