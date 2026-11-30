-- Prove2me | Definitions.hex_f3.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EndLatticeTraceIntegral
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T09:53:59.350875+00:00
-- url     : https://prove2.me/theorems/f3349833-b617-436b-85bf-b6defc693859
-- title:
--   End Lattice Trace Integral
-- statement:
--   Definitions and structural lemmas for End Lattice Trace Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EndLatticeTraceIntegral.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulMemOfIsIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.LieDisc
open NumberField Matrix Polynomial GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
end GlobalTheory.LieDisc


