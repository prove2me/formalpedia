-- Prove2me | solution 1 for AesGcmDebianAll.Bs.all2_get_bs
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T08:35:32.972284+00:00
-- url     : https://prove2.me/submissions/1f86b3e4-109d-4905-8c05-8f485a609521

import Mathlib.Tactic.IntervalCases
import Definitions.hex_c9.hex_28.Def_AesGcmDebian_Spec

section
-- module Solutions.AesGcmDebianAllBsC.Bsaes.MathGlue
/-! # Small facts used to read the symbolic checks back -/

set_option autoImplicit false

namespace AesGcmDebianAll.Bs

open AesGcmDebian AesGcmDebian.Fips197

theorem all2_get_bs_oai (a b : Nat) (P : Nat → Nat → Prop) [∀ j i, Decidable (P j i)]
    (h : ((List.range a).all fun j => (List.range b).all fun i => decide (P j i)) = true) :
    ∀ j, j < a → ∀ i, i < b → P j i := by
  intro j hj i hi
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq] at h
  exact h j hj i hi

end AesGcmDebianAll.Bs
end

theorem solution : type_of% @AesGcmDebianAll.Bs.all2_get_bs_oai := @AesGcmDebianAll.Bs.all2_get_bs_oai
