-- Prove2me | solution 1 for UpperTheory.Reformulated.B.MonicNormLtOne.mc_norm_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T02:31:52.188825+00:00
-- url     : https://prove2.me/submissions/20777a1d-2996-46ad-a5bb-c18c4223376c

import Mathlib
import Definitions.hex_79.hex_99.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_NormLtOne
import Definitions.hex_a8.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MonicNormLtOne
import Theorems.hex_cc.hex_a4.Thm_UpperTheory_Reformulated_B_NormLtOne_norm_lt_one


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false

namespace UpperTheory.Reformulated.B.MonicNormLtOne
theorem _root_.solution :
    ∀ {l : ℕ} [inst : Fact (Nat.Prime l)] {R : Type}
    [inst_1 : CommRing R] [inst_2 : IsLocalRing R] [inst_3 : Algebra ℤ_[l] R] (y : R →ₐ[ℤ_[l]] PadicAlgCl l),
    ∀ a ∈ IsLocalRing.maximalIdeal R, ‖(y : R → PadicAlgCl l) a‖ < (1 : ℝ) := by
  intro l _ R _ _ _ y a ha
  exact UpperTheory.Reformulated.B.NormLtOne.norm_lt_one (O := ℤ_[l]) y a ha
end UpperTheory.Reformulated.B.MonicNormLtOne
