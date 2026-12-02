-- Prove2me | solution 1 for Formalism.L2.Pj.I2FramePointLemmas.log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T12:45:06.558257+00:00
-- url     : https://prove2.me/submissions/f0384f43-d00c-436b-8da1-1e227953a9b2

import Definitions.hex_d2.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyHolds
import Definitions.hex_0d.hex_06.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContDiffOfDifferentiableFd
import Definitions.hex_00.hex_b1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_Taylor
import Definitions.hex_a0.hex_1f.Def_Formalism_LocalToGlobal_ProjectiveLattices_ContDiffAtOfDiff
import Theorems.hex_d9.hex_57.Thm_Formalism_L2_Pj_I2FramePointLemmas_dstar_pos

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj Formalism.L2.Pj.I2FramePointLemmas
open ReciprocityTheory.ChartRestriction.G.I2 ReciprocityTheory.ChartRestriction.G.PullbackSections NumberField
open scoped ContDiff
variable {E : Type} [Field E] [NumberField E]
namespace Formalism.L2.Pj.I2FramePointLemmas
theorem _root_.solution (X : PT E) {dg : ℕ} (P : Par X dg) (n : ℕ) (hn : 1 ≤ n) (M : ℕ) (hq : P.q = M ^ 2)
    (tableLineDegreeFive cc PP : ℝ)
    (hP14 : (1 / 2 : ℝ) * ((PT.f E : ℝ) * X.r * n * Real.log P.q +
      n * (Real.log 24 + (dstar (E := E) P.m : ℝ) / 2 * Real.log (2 * (dstar (E := E) P.m : ℝ))) +
      (X.r + 2) * Real.log 2) ≤ tableLineDegreeFive)
    (hPP : 16200 * Real.pi * n * (P.m : ℝ) ^ 4 * (dstar (E := E) P.m : ℝ) ^ 4 ≤ PP)
    (hcc : cc = RR (E := E) * PP * (dg : ℝ) ^ 2 / P.q) :
    dg * Real.log M - Real.log (P.Jbound n) / 2 ≤ tableLineDegreeFive * dg + cc * P.ph := by
  have hd0 : (1 : ℝ) ≤ (dstar (E := E) P.m : ℝ) := by exact_mod_cast dstar_pos X P
  have hd : (0 : ℝ) < 2 * (dstar (E := E) P.m : ℝ) := by linarith
  have hB := Real.rpow_pos_of_pos hd ((dstar (E := E) P.m : ℝ) / 2)
  have h6 : (0 : ℝ) < 6 * (2 * (dstar (E := E) P.m : ℝ)) ^ ((dstar (E := E) P.m : ℝ) / 2) :=
    mul_pos (by norm_num) hB
  have hq1 : (1 : ℝ) ≤ P.q := by exact_mod_cast P.hq
  have hqpos : (0 : ℝ) < P.q := by linarith
  have hlogM : Real.log M = Real.log P.q / 2 := by
    rw [hq]; push_cast; rw [Real.log_pow]; ring
  have hph : 0 ≤ P.ph := by
    unfold Par.ph PT.ph
    split_ifs <;> positivity
  have hA : (4 : ℝ)⁻¹ ^ n ≠ 0 := by positivity
  have hBn : (6 * (2 * (dstar (E := E) P.m : ℝ)) ^ ((dstar (E := E) P.m : ℝ) / 2))⁻¹ ^ n ≠ 0 :=
    pow_ne_zero _ (inv_ne_zero h6.ne')
  have hC : (2 : ℝ)⁻¹ ^ ((X.r + 2) * dg) ≠ 0 := by positivity
  have hJ : Real.log (P.Jbound n) = -(n * Real.log 4) -
      n * (Real.log 6 + (dstar (E := E) P.m : ℝ) / 2 * Real.log (2 * (dstar (E := E) P.m : ℝ))) -
      (((X.r + 2) * dg : ℕ) : ℝ) * Real.log 2 - 2 * Real.pi * n * Cchi (E := E) P.m * P.ph / P.q := by
    unfold Par.Jbound
    rw [Real.log_mul (mul_ne_zero (mul_ne_zero hA hBn) hC) (Real.exp_pos _).ne',
      Real.log_mul (mul_ne_zero hA hBn) hC, Real.log_mul hA hBn, Real.log_exp, Real.log_pow,
      Real.log_pow, Real.log_pow, Real.log_inv, Real.log_inv, Real.log_inv,
      Real.log_mul (by norm_num) hB.ne', Real.log_rpow hd]
    ring
  have hdg : (1 : ℝ) ≤ dg := by exact_mod_cast P.hDF
  have hlogq : 0 ≤ Real.log P.q := Real.log_nonneg hq1
  have hfr : (2 : ℝ) ≤ (PT.f E : ℝ) * X.r := by exact_mod_cast P.hfr
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hfrn : (1 : ℝ) ≤ (PT.f E : ℝ) * X.r * n := by
    have := mul_le_mul hfr hn1 (by norm_num) (by linarith)
    linarith
  have h24 : Real.log 24 = Real.log 4 + Real.log 6 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
  have hl2d : 0 ≤ Real.log (2 * (dstar (E := E) P.m : ℝ)) := Real.log_nonneg (by linarith)
  have hT : 0 ≤ Real.log 24 + (dstar (E := E) P.m : ℝ) / 2 * Real.log (2 * (dstar (E := E) P.m : ℝ)) := by
    have : 0 < Real.log 24 := Real.log_pos (by norm_num)
    have : 0 ≤ (dstar (E := E) P.m : ℝ) / 2 * Real.log (2 * (dstar (E := E) P.m : ℝ)) := by positivity
    linarith
  have hRR : 0 ≤ RR (E := E) := by
    unfold RR
    have := P.hrd
    exact pow_nonneg (by linarith) 7
  have hPP0 : 0 ≤ PP := le_trans (by positivity) hPP
  have hdg2 : (1 : ℝ) ≤ (dg : ℝ) ^ 2 := one_le_pow₀ hdg
  have hk : 2 * Real.pi * n * Cchi (E := E) P.m ≤ 2 * (RR (E := E) * PP * (dg : ℝ) ^ 2) := by
    unfold Cchi
    have e1 : 2 * Real.pi * n * (8100 * (P.m : ℝ) ^ 4 * (dstar (E := E) P.m : ℝ) ^ 4 * RR (E := E)) =
        RR (E := E) * (16200 * Real.pi * n * (P.m : ℝ) ^ 4 * (dstar (E := E) P.m : ℝ) ^ 4) := by ring
    rw [e1]
    have e2 := mul_le_mul_of_nonneg_left hPP hRR
    have e3 : 0 ≤ RR (E := E) * PP := mul_nonneg hRR hPP0
    have e4 := mul_nonneg e3 (by linarith : (0 : ℝ) ≤ 2 * (dg : ℝ) ^ 2 - 1)
    linarith
  have e3 : 2 * Real.pi * n * Cchi (E := E) P.m * P.ph / P.q ≤
      2 * (RR (E := E) * PP * (dg : ℝ) ^ 2 / P.q * P.ph) := by
    rw [show 2 * (RR (E := E) * PP * (dg : ℝ) ^ 2 / P.q * P.ph) =
      2 * (RR (E := E) * PP * (dg : ℝ) ^ 2) * P.ph / P.q by ring]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk hph) hqpos.le
  have e1 : (dg : ℝ) * (Real.log P.q / 2) ≤ (1 / 2) * ((PT.f E : ℝ) * X.r * n * Real.log P.q) * dg := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ dg) hlogq) (sub_nonneg.2 hfrn)
    linarith
  have e2 : (1 / 2 : ℝ) * n * (Real.log 24 + (dstar (E := E) P.m : ℝ) / 2 *
      Real.log (2 * (dstar (E := E) P.m : ℝ))) ≤
      (1 / 2) * (n * (Real.log 24 + (dstar (E := E) P.m : ℝ) / 2 *
        Real.log (2 * (dstar (E := E) P.m : ℝ)))) * dg := by
    have := mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ n) hT) (sub_nonneg.2 hdg)
    linarith
  have e4 := mul_le_mul_of_nonneg_right hP14 (by linarith : (0 : ℝ) ≤ dg)
  rw [hJ, hlogM, hcc]
  push_cast
  rw [h24] at e2 e4
  linarith [e1, e2, e3, e4]
end Formalism.L2.Pj.I2FramePointLemmas
