-- Prove2me | solution 1 for GlobalTheory.JSW.SpanModel.mspan_left
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T08:04:02.412485+00:00
-- url     : https://prove2.me/submissions/7dac1bd7-3042-4571-9163-0e09fb154007

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_dc.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SmoothSpanLeMspan
import Theorems.hex_e4.hex_e6.Thm_GlobalTheory_JSW_SpanModel_mspan_le_leftInv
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
theorem solution (π : CuspSub E a) {F : GA E a → ℂ} (hF : F ∈ mspan π) (γ : GL (Fin a) E) (g : GA E a) :
    F (ratGL E a γ * g) = F g := by
  exact mspan_le_leftInv π hF γ g
