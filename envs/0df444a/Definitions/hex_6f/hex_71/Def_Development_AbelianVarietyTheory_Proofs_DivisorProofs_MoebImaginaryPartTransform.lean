-- Prove2me | Definitions.hex_6f.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransform
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MoebImaginaryPartTransform
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-27T10:52:41.319381+00:00
-- url     : https://prove2.me/theorems/6f71c4ec-cb98-4413-beac-d5c3cbe72cf7
-- title:
--   Moeb Imaginary Part Transform
-- statement:
--   Definitions and structural lemmas for Moeb Imaginary Part Transform, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MoebImaginaryPartTransform.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set Filter Topology GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Gauge
open scoped ContDiff
namespace GlobalTheory.SiegelMoeb
abbrev cx {g : ℕ} (M : Matrix (Fin g) (Fin g) ℝ) : Matrix (Fin g) (Fin g) ℂ :=
  M.map (fun t : ℝ => (t : ℂ))
end GlobalTheory.SiegelMoeb


