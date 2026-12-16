-- Prove2me | solution 1 for GlobalTheory.MSpanDecay.Good.mem_Sm
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T02:19:00.715041+00:00
-- url     : https://prove2.me/submissions/1ac4a193-5c5b-4809-bf50-8923e85ab99e

import Mathlib
import Definitions.hex_0a.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecaysOfMemSmoothSpan
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_fd.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WordAppendSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix MeasureTheory GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.MSpanDecay
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}
theorem solution {F : GA E a → ℂ} (h : Good F) : F ∈ Sm E a := by
  obtain ⟨h1, _⟩ := h
  exact h1
