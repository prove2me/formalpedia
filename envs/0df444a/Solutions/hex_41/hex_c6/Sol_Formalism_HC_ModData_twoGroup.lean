-- Prove2me | solution 1 for Formalism.HC.ModData.twoGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:50:25.161637+00:00
-- url     : https://prove2.me/submissions/785eab07-6230-4cc7-9866-2cd21a226a28

import Definitions.hex_48.hex_f9.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_OfCharFrame
import Definitions.hex_c6.hex_2c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_InertiaGaloisSymmetry_AnyFrame
import Theorems.hex_ef.hex_30.Thm_Formalism_HC_ModData_ord_eq
import Theorems.hex_79.hex_57.Thm_Formalism_FrobeniusOrbits_hostGroup
import Theorems.hex_f2.hex_31.Thm_Formalism_HC_D7_ord_eq
import Theorems.hex_33.hex_0f.Thm_Formalism_HC_EvenData_exact
import Theorems.hex_08.hex_d7.Thm_Formalism_HC_EvenData_ord_eq
import Theorems.hex_1a.hex_3a.Thm_Formalism_HC_Frame_hostGroup


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HC
open Formalism.FrobeniusOrbits
attribute [instance] ModData.grp
open Formalism.HC.ModData
variable (D : ModData)
namespace Formalism.HC.ModData
theorem _root_.solution (h : ∃ j : ℕ, ∀ u, D.ξ u ^ 2 ^ j = 1) : D.frame.TwoGroup := by
  obtain ⟨j, hj⟩ := h
  haveI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hH : Nat.card (HGrp D.e) = 2 ^ D.e := (hostGroup D.e).2.2.2.2.2.2.1
  have hp : IsPGroup 2 D.R := by
    intro x
    refine ⟨D.e + j, ?_⟩
    obtain ⟨_, u, rfl⟩ := x
    apply Subtype.ext
    rw [SubgroupClass.coe_pow]
    refine Prod.ext ?_ ?_
    · rw [Prod.pow_fst]
      show (D.cl u) ^ 2 ^ (D.e + j) = 1
      rw [show 2 ^ (D.e + j) = Nat.card (HGrp D.e) * 2 ^ j by rw [hH, pow_add], pow_mul,
        pow_card_eq_one', one_pow]
    · rw [Prod.pow_snd]
      show (D.ξ u) ^ 2 ^ (D.e + j) = 1
      rw [show 2 ^ (D.e + j) = 2 ^ j * 2 ^ D.e by rw [pow_add, mul_comm], pow_mul, hj, one_pow]
  obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hp
  exact ⟨k, by rw [ord_eq, hk]⟩
end Formalism.HC.ModData
