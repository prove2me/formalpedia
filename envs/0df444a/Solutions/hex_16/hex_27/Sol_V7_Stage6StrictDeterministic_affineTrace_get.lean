-- Prove2me | solution 1 for V7.Stage6StrictDeterministic.affineTrace_get
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:56:44.578627+00:00
-- url     : https://prove2.me/submissions/8129b27b-2388-457b-8c2e-1f170da52499

import Definitions.hex_a8.hex_62.Def_V7_StrictStatements
import Definitions.hex_08.hex_4c.Def_V7_Proofs_Stage6StrictDeterministic_AffineTrace
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right



set_option autoImplicit true
open V7 V7.Stage6StrictDeterministic
namespace V7.Stage6StrictDeterministic
theorem _root_.solution (method : StrictLocalMethod) (eps : ℝ)
    (n t : ℕ) (ht : t < n) :
    (affineTrace method eps n).get
        ⟨t, by simpa using ht⟩ =
      (strictAffineOracle eps method.x0).observe
        (causalQuery method t (affineTrace method eps t)) := by
  induction n with
  | zero => omega
  | succ n ih =>
      simp only [affineTrace_succ]
      by_cases htn : t < n
      · change (affineTrace method eps n ++
            [(strictAffineOracle eps method.x0).observe
              (causalQuery method n (affineTrace method eps n))])[t]'
                (by simp [affineTrace_length]; omega) = _
        rw [List.getElem_append_left]
        exact ih htn
      · have hteq : t = n := by omega
        subst t
        change (affineTrace method eps n ++
            [(strictAffineOracle eps method.x0).observe
              (causalQuery method n (affineTrace method eps n))])[n]'
                (by simp [affineTrace_length]) = _
        rw [List.getElem_append_right (by simp [affineTrace_length])]
        simp [affineTrace_length]
end V7.Stage6StrictDeterministic
