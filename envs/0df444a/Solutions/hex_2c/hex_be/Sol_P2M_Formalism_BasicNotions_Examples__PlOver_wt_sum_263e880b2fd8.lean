-- Prove2me | solution 1 for P2M_Formalism_BasicNotions_Examples__PlOver_wt_sum_263e880b2fd8
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T18:41:44.683803+00:00
-- url     : https://prove2.me/submissions/6608e0a8-3f3e-45c3-8006-cce0246b933a

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_4b.hex_58.Def_Formalism_LocalRingCardinality_SpanPowerMembership_PlOver
import Theorems.hex_58.hex_f6.Thm_P2M_Formalism_BasicNotions_Examples__PlOver_sumEF_a8c5fd67c58b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.PlOver
open NumberField IsDedekindDomain
variable (D : D7)
namespace Formalism.BasicNotions.Examples₂.PlOver
theorem _root_.solution (p : ℕ) [Fact p.Prime] :
    ∑ w : {w : D.what₂.places.Pl // D.what₂.places.resChar w = p}, wt D p w.1 = 1 := by
  unfold wt
  rw [← Finset.sum_div]
  have h := sumEF D p
  have h0 : (Module.finrank ℚ D.what₂.LL : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Module.finrank_pos.ne'
  rw [div_eq_one_iff_eq h0, ← h]
  push_cast
  rfl
end Formalism.BasicNotions.Examples₂.PlOver
