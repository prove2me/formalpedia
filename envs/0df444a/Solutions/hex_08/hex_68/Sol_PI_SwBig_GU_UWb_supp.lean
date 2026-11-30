-- Prove2me | solution 1 for PI.SwBig.GU.UWb_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:40:01.959837+00:00
-- url     : https://prove2.me/submissions/c4015343-7645-456a-9971-b829c6b9836c

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Definitions.hex_c4.hex_f4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_GaussUniqMain
import Theorems.hex_0c.hex_cc.Thm_PI_SwBig_GU_UWb_col
import Theorems.hex_cc.hex_31.Thm_PI_SwBig_GU_Hpk_eq
import Theorems.hex_f1.hex_34.Thm_PI_SwBig_GU_M_mul_apply
import Theorems.hex_c5.hex_6b.Thm_PI_SwBig_GU_inv_of_UH
import Theorems.hex_c0.hex_c2.Thm_PI_SwBig_GU_lv_le
import Theorems.hex_d6.hex_09.Thm_PI_SwBig_GU_lv_sg
import Theorems.hex_85.hex_c0.Thm_PI_SwBig_GU_mul_M_apply
import Theorems.hex_92.hex_a3.Thm_PI_SwBig_GU_sg_inj
import Theorems.hex_9c.hex_dd.Thm_PI_SwBig_GU_sg_sg
import Theorems.hex_13.hex_4d.Thm_PI_SwBig_GU_sn_mul_self
import Theorems.hex_cd.hex_48.Thm_PI_SwBig_GU_sn_ne_zero
import Theorems.hex_8a.hex_98.Thm_PI_SwBig_GU_sn_sg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open Matrix
namespace PI.SwBig.GU
variable {k r : ℕ}
private theorem eq_of_one_apply_ne_zero {x y : Fin (2 * r + k + 1)} (h : (1 : PI.SwBig.Mat k r) x y ≠ 0) : x = y := by
  by_contra hne
  exact h (Matrix.one_apply_ne hne)
private theorem lv_sg_ne_of_lv_ne {x : Fin (2 * r + k + 1)} (hx : lv k r x ≠ r) :
    lv k r (sg k r x) ≠ r := by
  rw [lv_sg]
  have := lv_le x
  omega
private theorem inv_apply_sg_sg_of_mem_UH {g : PI.SwBig.Mat k r} (hg : g ∈ PI.SwBig.UH (PI.SwBig.Hpk k r))
    (x y : Fin (2 * r + k + 1)) :
    g⁻¹ (sg k r y) (sg k r x) = sn k r y * star (g x y) * sn k r x := by
  rw [(inv_of_UH hg).1, Hpk_eq, mul_M_apply, M_mul_apply]
  simp only [sg_sg, sn_sg, Matrix.conjTranspose_apply]
private theorem inv_apply_eq_one_apply_of_mem_UWb_of_lv_right_ne {m : PI.SwBig.Mat k r} (hm : m ∈ PI.SwBig.UWb k r)
    (x y : Fin (2 * r + k + 1)) (hy : lv k r y ≠ r) : m⁻¹ x y = (1 : PI.SwBig.Mat k r) x y := by
  have hl : m⁻¹ * m = 1 := (inv_of_UH hm.1).2.1
  calc m⁻¹ x y = (m⁻¹ * 1) x y := by rw [Matrix.mul_one]
    _ = (m⁻¹ * m) x y := by
        simp only [Matrix.mul_apply]
        exact Finset.sum_congr rfl (fun j _ => by rw [UWb_col hm j y hy])
    _ = (1 : PI.SwBig.Mat k r) x y := by rw [hl]
private theorem apply_eq_one_apply_of_mem_UWb_of_lv_left_ne {m : PI.SwBig.Mat k r} (hm : m ∈ PI.SwBig.UWb k r)
    (x y : Fin (2 * r + k + 1)) (hx : lv k r x ≠ r) : m x y = (1 : PI.SwBig.Mat k r) x y := by
  have h := inv_apply_sg_sg_of_mem_UH hm.1 x y
  rw [inv_apply_eq_one_apply_of_mem_UWb_of_lv_right_ne hm _ _ (lv_sg_ne_of_lv_ne hx)] at h
  by_cases hxy : x = y
  · subst hxy
    rw [Matrix.one_apply_eq] at h
    have h2 : star (m x x) = 1 := by
      calc star (m x x) = (sn k r x * sn k r x) * star (m x x) := by
            rw [sn_mul_self, one_mul]
        _ = sn k r x * star (m x x) * sn k r x := by ring
        _ = 1 := h.symm
    have h3 := congrArg star h2
    rw [star_star, star_one] at h3
    rw [h3, Matrix.one_apply_eq]
  · have hw : sg k r y ≠ sg k r x := fun e => hxy (sg_inj e).symm
    rw [Matrix.one_apply_ne hw] at h
    rw [Matrix.one_apply_ne hxy]
    rcases mul_eq_zero.1 h.symm with h' | h'
    · rcases mul_eq_zero.1 h' with h'' | h''
      · exact absurd h'' (sn_ne_zero y)
      · exact star_eq_zero.1 h''
    · exact absurd h' (sn_ne_zero x)
end PI.SwBig.GU
end
end

set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
theorem _root_.solution {m : Mat k r} (hm : m ∈ UWb k r) : Supp m (fun a b => a = b) := by
  intro x y hxy
  show lv k r x = lv k r y
  by_cases hx : lv k r x = r
  · by_cases hy : lv k r y = r
    · rw [hx, hy]
    · rw [UWb_col hm x y hy] at hxy
      rw [eq_of_one_apply_ne_zero hxy]
  · rw [apply_eq_one_apply_of_mem_UWb_of_lv_left_ne hm x y hx] at hxy
    rw [eq_of_one_apply_ne_zero hxy]
end PI.SwBig.GU
