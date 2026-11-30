-- Prove2me | solution 1 for GlobalTheory.ExtFunctor.wedge_wedge_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:51.208767+00:00
-- url     : https://prove2.me/submissions/cd5425f3-f916-4f7c-b541-80d81b54df18

import Mathlib
import Definitions.hex_eb.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapApply
import Definitions.hex_1c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExtMapComp
import Theorems.hex_db.hex_09.Thm_GlobalTheory_ExtFunctor_sgn_erase_of_lt
import Theorems.hex_c8.hex_63.Thm_GlobalTheory_ExtFunctor_sgn_erase_of_not_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ExtFunctor
variable {m : ℕ}
namespace GlobalTheory.ExtFunctor
theorem _root_.solution (k l : Fin m) (w : Ext m) :
    wedge k (wedge l w) + wedge l (wedge k w) = 0 := by
  funext S
  simp only [wedge, Pi.add_apply, Pi.zero_apply, Finset.mem_erase]
  by_cases hkl : k = l
  · subst hkl; simp
  rcases lt_or_gt_of_ne hkl with h | h
  · by_cases hk : k ∈ S <;> by_cases hl : l ∈ S <;> simp [hk, hl, hkl, Ne.symm hkl]
    rw [Finset.erase_right_comm, sgn_erase_of_lt hk h, sgn_erase_of_not_lt (not_lt.2 h.le)]
    ring
  · by_cases hk : k ∈ S <;> by_cases hl : l ∈ S <;> simp [hk, hl, hkl, Ne.symm hkl]
    rw [Finset.erase_right_comm, sgn_erase_of_lt hl h, sgn_erase_of_not_lt (not_lt.2 h.le)]
    ring
end GlobalTheory.ExtFunctor
