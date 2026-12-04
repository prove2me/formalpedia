-- Prove2me | solution 1 for GlobalTheory.JSW.SpanModel.mspan_ne_bot
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:42:17.284593+00:00
-- url     : https://prove2.me/submissions/eb6cd776-0ff2-46b2-b3d4-9ebce596f477

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan
import Theorems.hex_89.hex_fb.Thm_GlobalTheory_JSW_SpanModel_smoothSpan_le_mspan
import Theorems.hex_d1.hex_69.Thm_GlobalTheory_JSW_smoothSpan_ne_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.SpanModel
open GlobalTheory.CuspRep GlobalTheory.JSW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution (π : CuspSub E a) : mspan π ≠ ⊥ := by
  exact fun h => smoothSpan_ne_bot π (le_bot_iff.1 (h ▸ smoothSpan_le_mspan π))
