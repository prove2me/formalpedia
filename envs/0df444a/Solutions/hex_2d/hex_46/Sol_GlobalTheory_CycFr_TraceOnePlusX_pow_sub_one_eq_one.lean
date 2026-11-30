-- Prove2me | solution 1 for GlobalTheory.CycFr.TraceOnePlusX.pow_sub_one_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:51:01.518792+00:00
-- url     : https://prove2.me/submissions/8accadd6-b455-4b27-affa-cb16d5964082

import Mathlib
import Definitions.hex_a5.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OneAddXMulDerivativeBin
import Definitions.hex_af.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AssociatedTraceAndLvlDvd
import Theorems.hex_87.hex_11.Thm_GlobalTheory_CycFr_TraceOnePlusX_toZMod_unit_ne_zero
import Theorems.hex_bd.hex_44.Thm_GlobalTheory_CycFr_TraceOnePlusX_unit_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.CycFr
open GlobalTheory GlobalTheory.CycFr GlobalTheory.CycFr.TraceOnePlusX
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycFr.TraceOnePlusX
theorem _root_.solution (hl : l ≠ 2) (u : ℤ_[l]ˣ) (hu : IsOfFinOrder u) : u ^ (l - 1) = 1 :=
  unit_eq_one hl _ hu.pow (by
    rw [Units.val_pow_eq_pow_val, map_pow]
    exact ZMod.pow_card_sub_one_eq_one (toZMod_unit_ne_zero u))
end GlobalTheory.CycFr.TraceOnePlusX
