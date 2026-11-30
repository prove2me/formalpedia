-- Prove2me | solution 1 for UpperTheory.GalN.V.WinC.exists_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T00:34:28.599047+00:00
-- url     : https://prove2.me/submissions/941eb13a-9176-4a63-ae8d-fdfbcacacd77

import Mathlib
import Definitions.hex_19.hex_21.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_AdmissibleResidues_SumThree

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalN UpperTheory.GalN.V
namespace UpperTheory.GalN.V
namespace WinC
theorem _root_.solution {c s : ℝ} {B : Multiset ℂ} (h : WinC c s B) (hc : 0 < c) (hB : B ≠ 0) : ∃ b ∈ B, ‖b‖ ≤ c := by
  by_contra hcon
  push_neg at hcon
  have key : ∀ C : Multiset ℂ, C ≠ 0 → (∀ b ∈ C, c < ‖b‖) → c ^ C.card < ‖C.prod‖ := by
    intro C
    induction C using Multiset.induction_on with
    | empty =>
      intro h0
      exact absurd rfl h0
    | cons a C ih =>
      intro _ hC
      rw [Multiset.card_cons, Multiset.prod_cons, norm_mul, pow_succ]
      have ha := hC a (by simp)
      by_cases hC0 : C = 0
      · subst hC0
        simpa using ha
      · have hP := ih hC0 (fun b hb => hC b (Multiset.mem_cons_of_mem hb))
        have hcn : 0 < c ^ C.card := pow_pos hc _
        have hm := mul_lt_mul'' hP ha hcn.le hc.le
        linarith [mul_comm ‖C.prod‖ ‖a‖]
  have hlt := key B hB hcon
  rw [h.2] at hlt
  exact lt_irrefl _ hlt
end WinC
end UpperTheory.GalN.V
