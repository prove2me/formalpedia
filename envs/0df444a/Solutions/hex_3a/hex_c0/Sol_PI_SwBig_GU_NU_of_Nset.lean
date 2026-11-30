-- Prove2me | solution 1 for PI.SwBig.GU.NU_of_Nset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:23.253247+00:00
-- url     : https://prove2.me/submissions/2fad6347-aef2-4795-a6b0-e0bc319dde67

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_2d.hex_f3.Thm_PI_SwBig_GU_sg_val
import Theorems.hex_9c.hex_dd.Thm_PI_SwBig_GU_sg_sg
import Theorems.hex_d6.hex_09.Thm_PI_SwBig_GU_lv_sg
import Theorems.hex_f1.hex_34.Thm_PI_SwBig_GU_M_mul_apply
import Theorems.hex_cc.hex_31.Thm_PI_SwBig_GU_Hpk_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
theorem _root_.solution {n : Mat k r} (hn : n ∈ Nset k r) : NU n := by
  obtain ⟨hU, hA, hB⟩ := hn
  have hU' : nᴴ * (M k r (sn k r) * n) = M k r (sn k r) := by
    rw [← Matrix.mul_assoc, ← Hpk_eq]; exact hU
  have colA : ∀ (a z : Fin (2 * r + k + 1)), a.val < r → a.val ≤ z.val →
      n z a = if z = a then 1 else 0 := by
    intro a z ha hz
    have h := hA ⟨a.val, ha⟩ z hz
    have e : eI k r ⟨a.val, ha⟩ = a := Fin.ext rfl
    rwa [e] at h
  have key : ∀ (b : ℕ) (bb : Fin (2 * r + k + 1)), bb.val = b → b < r →
      ∀ y : Fin (2 * r + k + 1), r + k < y.val → lv k r y ≤ 2 * r - b →
      n (sg k r bb) y = (1 : Mat k r) (sg k r bb) y := by
    intro b
    induction b using Nat.strong_induction_on with
    | _ b ih =>
    intro bb hbb hb y hy hly
    have e := congrFun (congrFun hU' bb) y
    rw [Matrix.mul_apply, Finset.sum_eq_single bb] at e
    · rw [conjTranspose_apply, colA bb bb (by omega) le_rfl, if_pos rfl, star_one, one_mul,
        M_mul_apply] at e
      have hs : sn k r (sg k r bb) = 1 := by
        have := bb.isLt
        simp only [sn, sg_val]; split_ifs <;> first | rfl | (exfalso; omega)
      rw [hs, one_mul] at e
      rw [e]
      by_cases hyb : y = sg k r bb
      · subst hyb
        simp [M, sg_sg, hs]
      · have h1 : bb ≠ sg k r y := fun h => hyb (by rw [h, sg_sg])
        have h2 : sg k r bb ≠ y := fun h => hyb h.symm
        rw [Matrix.one_apply_ne h2]
        simp only [M, if_neg h1]
    · intro z _ hz
      rw [conjTranspose_apply, M_mul_apply]
      by_cases hzb : b ≤ z.val
      · rw [colA bb z (by omega) (by omega), if_neg hz, star_zero, zero_mul]
      · have hz' : z.val < b := by omega
        have := ih z.val hz' z rfl (by omega) y hy (by omega)
        rw [this, Matrix.one_apply_ne, mul_zero, mul_zero]
        intro hzy
        have h1 := lv_sg (k := k) (r := r) z
        rw [hzy] at h1
        have h2 : lv k r z = z.val := by unfold lv; rw [if_pos (by omega)]
        omega
    · intro h; exact absurd (Finset.mem_univ _) h
  intro x y hxy
  have hx := x.isLt; have hy := y.isLt
  by_cases h1 : y.val < r
  · have hyx : y.val ≤ x.val := by unfold lv at hxy; split_ifs at hxy <;> omega
    rw [colA y x h1 hyx, Matrix.one_apply]
  · by_cases h2 : y.val ≤ r + k
    · have hrx : r ≤ x.val := by unfold lv at hxy; split_ifs at hxy <;> omega
      rw [hB x y (by omega) h2 hrx, Matrix.one_apply]
    · have hx2 : r + k < x.val := by unfold lv at hxy; split_ifs at hxy <;> omega
      have := key (sg k r x).val (sg k r x) rfl (by rw [sg_val]; split_ifs <;> omega) y (by omega)
        (by rw [sg_val]; unfold lv at hxy ⊢; split_ifs at hxy ⊢ <;> omega)
      rwa [sg_sg] at this
end PI.SwBig.GU
