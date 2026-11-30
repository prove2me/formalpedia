-- Prove2me | solution 1 for Formalism.ExponentWindows.finrank_iInf_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T20:35:03.01611+00:00
-- url     : https://prove2.me/submissions/a6dbc272-e91d-4959-a968-2884b3f6f446

import Mathlib
import Definitions.hex_df.hex_09.Def_Formalism_DistinguishedUnitIdeals_UnivPart
import Definitions.hex_3b.hex_31.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_UnivPart
import Theorems.hex_8d.hex_9f.Thm_Formalism_ExponentWindows_finrank_sup_add_finrank_inf
import Theorems.hex_e1.hex_e7.Thm_Formalism_ExponentWindows_finrank_submodule_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.ExponentWindows
open Module
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {ϖ : O} {r : ℕ}
namespace Formalism.ExponentWindows
theorem _root_.solution (m : ℕ) (C : ℕ → Submodule O (Fin r → O)) (Up : Finset ℕ)
    (hC : ∀ s ∈ Up, r ≤ finrank O (C s) + m) :
    r ≤ finrank O ↥(⨅ s ∈ Up, C s) + m * Up.card := by
  revert hC
  refine Finset.induction_on Up ?_ ?_
  · intro _
    have h : (⨅ s ∈ (∅ : Finset ℕ), C s) = ⊤ :=
      eq_top_iff.2 (le_iInf₂ fun s hs => absurd hs (by simp))
    simp only [Finset.card_empty, mul_zero, add_zero]
    (rw [h, finrank_top, Module.finrank_fin_fun]) <;> exact le_rfl
  · intro a s ha ih hC
    have ih' := ih (fun t ht => hC t (Finset.mem_insert_of_mem ht))
    have hCa := hC a (Finset.mem_insert_self a s)
    rw [Finset.iInf_insert]
    have key := finrank_sup_add_finrank_inf (C a) (⨅ t ∈ s, C t)
    have hle := finrank_submodule_le (C a ⊔ ⨅ t ∈ s, C t)
    have e : (insert a s).card = s.card + 1 := by
      first
        | exact Finset.card_insert_of_not_mem ha
        | exact Finset.card_insert_of_notMem ha
    rw [e, Nat.mul_succ]
    first | omega | linarith
end Formalism.ExponentWindows
