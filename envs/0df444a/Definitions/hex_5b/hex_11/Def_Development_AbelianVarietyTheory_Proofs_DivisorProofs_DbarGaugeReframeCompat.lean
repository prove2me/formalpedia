-- Prove2me | Definitions.hex_5b.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompat
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarGaugeReframeCompat
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T21:55:58.002565+00:00
-- url     : https://prove2.me/theorems/5b117824-8a33-4449-8d0b-4a2dde786959
-- title:
--   Dbar Gauge Reframe Compat
-- statement:
--   Definitions and structural lemmas for Dbar Gauge Reframe Compat, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarGaugeReframeCompat.lean

import Mathlib
import Definitions.hex_d0.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameAtApply
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
import Definitions.hex_87.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReframeVerticalDerivativeStatement
import Definitions.hex_27.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameMapWedgeCompatStatement
import Definitions.hex_3d.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOnFrameAtStatement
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
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.TorsionForm.Gauge
section Helpers
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g : ℕ} {m : ℕ}
end Helpers
end GlobalTheory.TorsionForm.Gauge


