-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_levi_log_normSq_b49182e99818
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T02:25:54.091787+00:00
-- url     : https://prove2.me/submissions/f84d86e4-9082-4710-bd93-7c8899e45d81

import Mathlib
import Definitions.hex_61.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqExtension
import Definitions.hex_08.hex_f0.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSectionNormSqLevi
import Definitions.hex_27.hex_c8.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_SectionNormSquares_Pointwise
import Definitions.hex_fc.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PSectionNormSqExtension
import Theorems.hex_0f.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_contDiffAt_fs_5c8002062522
import Theorems.hex_87.hex_89.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_zero_dir_b3d14e40c1c6
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_b1.hex_db.Thm_P2M_GroundTheory_Heights__Heights_CP_liftCLM_apply_9967eb0e0ab3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
import Theorems.hex_ac.hex_ae.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_SectionNormSqExtension_leviForm_const_mul_1fcd4004543d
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
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
theorem _root_.solution (h₃ : LeviCompHol.Statement) (h₄ : LeviFSInvariant.Statement) {J : Type} [Fintype J]
    {f : (J → ℂ) → ℂ} {x : J → ℂ} (hf : AnalyticAt ℂ f x) (hf0 : f x ≠ 0) (w : J → ℂ) :
    leviForm (fun x' => Real.log (‖f x'‖ ^ 2)) x w = 0 := by
  have hg : AnalyticAt ℂ (fun x' (_ : Fin 1) => f x') x := AnalyticAt.pi fun _ => hf
  have ha : (fun (_ : Fin 1) => f x) ≠ 0 := fun h => hf0 (congrFun h 0)
  have h1 := h₃ J (Fin 1) (fun x' (_ : Fin 1) => f x') _ x w hg (contDiffAt_fs ha)
  have h2 := h₄ (Fin 1) (fun _ => f x) (fderiv ℂ (fun x' (_ : Fin 1) => f x') x w) 1
    (-(fderiv ℂ (fun x' (_ : Fin 1) => f x') x w 0 / f x)) ha one_ne_zero
  have hb : (1 : ℂ) • fderiv ℂ (fun x' (_ : Fin 1) => f x') x w +
      (-(fderiv ℂ (fun x' (_ : Fin 1) => f x') x w 0 / f x)) • (fun (_ : Fin 1) => f x) = 0 := by
    funext i
    fin_cases i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply]
    field_simp
    exact sub_self _
  rw [hb, one_smul, leviForm_zero_dir] at h2
  have hC : ContDiffAt ℝ 2 (fun x' => Real.log (∑ j : Fin 1, ‖(fun x' (_ : Fin 1) => f x') x' j‖ ^ 2) / 2) x :=
    (contDiffAt_fs ha).comp x (hg.contDiffAt.restrict_scalars ℝ)
  have h3 : (fun x' => Real.log (‖f x'‖ ^ 2)) =
      fun x' => 2 * (Real.log (∑ j : Fin 1, ‖(fun x' (_ : Fin 1) => f x') x' j‖ ^ 2) / 2) := by
    funext x'
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    ring
  rw [h3, leviForm_const_mul hC 2, h1, ← h2, mul_zero]
end GroundTheory.Heights₂.Heights.HilbertSamuel.SectionNormSqExtension
