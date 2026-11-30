-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_exists_form_of_charts_44cf060c9a32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:26:09.476161+00:00
-- url     : https://prove2.me/submissions/9f6484f1-5f18-4f79-8db3-15f24401411b

import Mathlib
import Definitions.hex_0e.hex_19.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsDehomCharpolyForms
import Definitions.hex_aa.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPullFormsGeneric
import Definitions.hex_ba.hex_4e.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PDehomCharpolyForms
import Theorems.hex_cd.hex_c1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_homog_fcb27c3f2d8e
import Theorems.hex_e9.hex_34.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_div_of_isHomogeneous_66bb37b71342
import Theorems.hex_19.hex_eb.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_aeval_homog_e217b6fb2c16
import Theorems.hex_ef.hex_ea.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_ne_zero_of_generic_5326028a3b37
import Theorems.hex_04.hex_d3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_DehomCharpolyForms_isHomogeneous_of_X_pow_mul_2b3f45857e18
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_3a.hex_32.Thm_GroundTheory_Arith_Toric_LowerBound_mul
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero
attribute [local simp] P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
theorem _root_.solution {Ω : Type} [Field Ω] [CharZero Ω] {D : ℕ} {l : Fin (D + 1) → Ω}
    (hgen : ∀ (d : ℕ) (F : MvPolynomial (Fin (D + 1)) ℚ), F.IsHomogeneous d → aeval l F = 0 → F = 0)
    (j : Fin (D + 1)) (d : ℕ) (x : Ω)
    (hx : ∀ k, x * (l j / l k) ^ d ∈ Algebra.adjoin ℚ (Set.range fun i => l i / l k)) :
    ∃ c : MvPolynomial (Fin (D + 1)) ℚ, c.IsHomogeneous d ∧ aeval (fun i => l i / l j) c = x := by
  classical
  have hl := ne_zero_of_generic hgen
  have hG : ∀ k, ∃ G : MvPolynomial (Fin (D + 1)) ℚ, aeval (fun i => l i / l k) G = x * (l j / l k) ^ d := by
    intro k
    have := hx k
    rw [Algebra.adjoin_range_eq_range_aeval] at this
    obtain ⟨G, hG⟩ := this
    exact ⟨G, hG⟩
  choose G hG using hG
  by_cases hD : ∃ k, k ≠ j
  · obtain ⟨k, hkj⟩ := hD
    set Nj := (G j).totalDegree
    set Nk := (G k).totalDegree
    have hFj : aeval l (homog j Nj (G j)) = l j ^ Nj * x := by
      rw [aeval_homog l j (hl j) (G j) le_rfl, hG j, div_self (hl j), one_pow, mul_one]
    have hFk : aeval l (homog k Nk (G k)) = l k ^ Nk * (x * (l j / l k) ^ d) := by
      rw [aeval_homog l k (hl k) (G k) le_rfl, hG k]
    have hEq : homog j Nj (G j) * X j ^ d * X k ^ Nk = homog k Nk (G k) * X k ^ d * X j ^ Nj := by
      refine sub_eq_zero.mp (hgen (Nj + d + Nk) _ ?_ ?_)
      · refine IsHomogeneous.sub (((isHomogeneous_homog j Nj _).mul (isHomogeneous_X_pow j d)).mul
          (isHomogeneous_X_pow k Nk)) ?_
        have := ((isHomogeneous_homog k Nk (G k)).mul (isHomogeneous_X_pow (R := ℚ) k d)).mul
          (isHomogeneous_X_pow (R := ℚ) j Nj)
        rwa [show Nk + d + Nj = Nj + d + Nk by ring] at this
      · simp only [map_sub, map_mul, map_pow, aeval_X, hFj, hFk]
        have h3 : (l j / l k) ^ d * l k ^ d = l j ^ d := by
          rw [div_pow, div_mul_cancel₀ _ (pow_ne_zero _ (hl k))]
        linear_combination (-(l k ^ Nk * x * l j ^ Nj)) * h3
    have hnd : ¬ (X j : MvPolynomial (Fin (D + 1)) ℚ) ∣ X k ^ Nk := fun h =>
      hkj ((X_dvd_X.mp (X_prime.dvd_of_dvd_pow h)).symm)
    have hdvd : (X j : MvPolynomial (Fin (D + 1)) ℚ) ^ Nj ∣ homog j Nj (G j) * X j ^ d :=
      X_prime.pow_dvd_of_dvd_mul_right Nj hnd (by rw [hEq]; exact Dvd.intro_left _ rfl)
    obtain ⟨H, hH⟩ := hdvd
    have hHhom : H.IsHomogeneous d := by
      apply isHomogeneous_of_X_pow_mul (k := j) (a := Nj)
      rw [← hH]
      exact (isHomogeneous_homog j Nj _).mul (isHomogeneous_X_pow j d)
    have hHl : aeval l H = x * l j ^ d := by
      have h1 := congrArg (aeval l) hH
      simp only [map_mul, map_pow, aeval_X, hFj] at h1
      have h2 : l j ^ Nj ≠ 0 := pow_ne_zero _ (hl j)
      apply mul_left_cancel₀ h2
      rw [← h1]
      ring
    refine ⟨H, hHhom, ?_⟩
    rw [aeval_div_of_isHomogeneous l j hHhom, hHl, inv_pow, ← mul_assoc, mul_comm _ x, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (hl j)), mul_one]
  · push Not at hD
    have hx' := hx j
    rw [div_self (hl j), one_pow, mul_one] at hx'
    have hbot : Algebra.adjoin ℚ (Set.range fun i => l i / l j) ≤ ⊥ := by
      refine Algebra.adjoin_le ?_
      rintro _ ⟨i, rfl⟩
      show l i / l j ∈ _
      rw [hD i, div_self (hl j)]
      exact one_mem _
    obtain ⟨q, hq⟩ := Algebra.mem_bot.mp (hbot hx')
    refine ⟨C q * X j ^ d, isHomogeneous_C_mul_X_pow q j d, ?_⟩
    rw [map_mul, aeval_C, map_pow, aeval_X, div_self (hl j), one_pow, mul_one, hq]
end GroundTheory.Heights₂.Heights.HilbertSamuel.DehomCharpolyForms
