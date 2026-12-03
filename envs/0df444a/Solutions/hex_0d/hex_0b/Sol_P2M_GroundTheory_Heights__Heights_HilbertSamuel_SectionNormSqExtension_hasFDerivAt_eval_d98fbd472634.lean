-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_hasFDerivAt_eval_d98fbd472634
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T01:24:56.813504+00:00
-- url     : https://prove2.me/submissions/b2f0c1cc-4815-4cfe-861f-c97b93fa262e

import Mathlib
import Definitions.hex_17.hex_1b.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_ExistsFormOfMemChartRingZ
import Definitions.hex_ee.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_EventuallyDifferentiableAt
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
open scoped Topology
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
variable {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (P : MvPolynomial J ℂ) (x : J → ℂ) :
    HasFDerivAt (fun y => eval y P)
      (∑ q, eval x (pderiv q P) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) q) x := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have e : (fun y : J → ℂ => eval y (C a)) = fun _ => a := by funext y; simp
    rw [e]
    refine (hasFDerivAt_const (𝕜 := ℂ) a x).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp
  | add p q hp hq =>
    have e : (fun y : J → ℂ => eval y (p + q)) = fun y => eval y p + eval y q := by funext y; simp
    rw [e]
    refine (hp.add hq).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    simp [add_mul, Finset.sum_add_distrib]
  | mul_X p q0 hp =>
    have hX : HasFDerivAt (fun y : J → ℂ => y q0) (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) q0) x :=
      hasFDerivAt_apply q0 x
    have key : ∀ q, eval x (pderiv q (p * X q0)) =
        eval x (pderiv q p) * x q0 + if q = q0 then eval x p else 0 := by
      intro q
      rw [Derivation.leibniz, pderiv_X]
      by_cases hq : q = q0
      · subst hq
        simp only [Pi.single_eq_same, smul_eq_mul, map_add, map_mul, eval_X, map_one, if_true]
        ring
      · rw [Pi.single_eq_of_ne' hq]
        simp only [smul_eq_mul, map_add, map_mul, eval_X, map_zero, if_neg hq]
        ring
    have e : (fun y : J → ℂ => eval y (p * X q0)) = fun y => eval y p * y q0 := by funext y; simp
    rw [e]
    refine (hp.mul hX).congr_fderiv (ContinuousLinearMap.ext fun w => ?_)
    have lhs : (∑ q, eval x (pderiv q (p * X q0)) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) q) w =
        ∑ q, eval x (pderiv q (p * X q0)) * w q := by simp
    rw [lhs]
    simp only [key, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
      if_true]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply]
    have hs : (∑ q, eval x (pderiv q p) • ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : J => ℂ) q) w =
        ∑ q, eval x (pderiv q p) * w q := by simp
    rw [hs, Finset.mul_sum]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
