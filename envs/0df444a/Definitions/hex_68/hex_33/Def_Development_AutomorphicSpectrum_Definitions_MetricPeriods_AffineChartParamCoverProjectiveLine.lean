-- Prove2me | Definitions.hex_68.hex_33.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
-- name    : Development_AutomorphicSpectrum_Definitions_MetricPeriods_AffineChartParamCoverProjectiveLine
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-02T18:05:08.527192+00:00
-- url     : https://prove2.me/theorems/6833ad97-28f9-5517-948e-46cf7767285a
-- title:
--   Affine Chart Param Cover Projective Line
-- statement:
--   Definitions and structural lemmas for Affine Chart Param Cover Projective Line, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Definitions/MetricPeriods/AffineChartParamCoverProjectiveLine.lean

import Mathlib
import Definitions.hex_38.hex_06.Def_ReciprocityTheory_AnalyticForms_LeviForms_ProjectiveLineLogLogRegularized
import Definitions.hex_7d.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLinePartitionContinuousCoe
import Definitions.hex_07.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_Regularisation_IsOpenKappaOpenNeighbourhood
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Theorems.hex_d0.hex_6b.Thm_ReciprocityTheory_AnForm_A_two_le_inf
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_77.hex_fe.Thm_ReciprocityTheory_AnForm_M_projLine_isHolomorphicSection
import Theorems.hex_30.hex_7a.Thm_ReciprocityTheory_AnForm_M_projLine_isPlurisubharmonic
import Theorems.hex_5f.hex_75.Thm_ReciprocityTheory_AnForm_M_projLine_isSimpleNormalCrossing
import Theorems.hex_67.hex_ae.Thm_ReciprocityTheory_AnForm_M_projLine_isSmoothPotential
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_e4.hex_13.Thm_ReciprocityTheory_AnForm_P_ell_ge
import Theorems.hex_d9.hex_a7.Thm_ReciprocityTheory_AnForm_P_fsGk_one
import Theorems.hex_a0.hex_ea.Thm_ReciprocityTheory_AnForm_P_fsGk_zero
import Theorems.hex_3a.hex_0f.Thm_ReciprocityTheory_AnForm_P_isRegFamilyInhabit
import Theorems.hex_f5.hex_f5.Thm_ReciprocityTheory_AnForm_P_logNormSec_nonpos
import Theorems.hex_e9.hex_e4.Thm_ReciprocityTheory_AnForm_P_one_le_exp_one
import Theorems.hex_1d.hex_19.Thm_ReciprocityTheory_AnForm_P_projectiveLine_isRegFamily
import Theorems.hex_81.hex_c9.Thm_ReciprocityTheory_AnForm_P_projectiveLine_isRegFamilyC2
import Theorems.hex_f7.hex_cb.Thm_ReciprocityTheory_AnForm_P_singWeight
import Theorems.hex_b8.hex_2a.Thm_ReciprocityTheory_AnForm_P_two_le_inf
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_one
attribute [local simp] ReciprocityTheory.AnForm.P.fsGk_zero


set_option autoImplicit false
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.PB.LineModel
open ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P MeasureTheory Matrix
open scoped ComplexOrder
def sysLog : AnSys 1 Unit where
  X := OnePoint ℂ
  A := p1
  Θ := fsPot
  L := fsPot
  s := projectiveLinePairSection
  nb := 1
  m := ![1]
  W := ![{OnePoint.infty}]
  potΘ := projLine_isSmoothPotential
  posΘ := GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.projLine_fubiniStudy_isPosPot
  potL := projLine_isSmoothPotential
  sec := projLine_isHolomorphicSection
  snc := projLine_isSimpleNormalCrossing
  norm_le := logNormSec_nonpos
  th _ := fsPot
  ph _ := llw
  phT _ := llT
  C₅ := 1
  C := 2
  t₀ := T0
  sing _ := singWeight
  reg _ := projectiveLine_isRegFamily
  c2 _ := projectiveLine_isRegFamilyC2
def flagTh (p : Unit × Fin 2) : LocPot (OnePoint ℂ) := if p.2 = 0 then fsPot else LocPot.ofFun fun _ => 0
theorem psh_fs_zero : IsPsh p1 (fsPot + LocPot.ofFun fun _ => 0) := by
  intro x j y hy w
  have := projLine_isPlurisubharmonic x j y ⟨hy.1, hy.2.1⟩ w
  show 0 ≤ levi (fun z => fsPot.φ x ((p1.chart j).symm z) + 0) y w
  simp only [add_zero]
  exact this
theorem sing_flag (p : Unit × Fin 2) : IsSingWeight p1 fsPot projectiveLinePairSection (flagTh p) (fun _ => 0) 0 := by
  unfold flagTh
  split_ifs
  · exact ⟨projLine_isSmoothPotential, fun _ => contDiffOn_const, fun x j y hy w => psh_fs_zero x j y ⟨hy.1, hy.2.1⟩ w,
      fun _ _ => by simp⟩
  · refine ⟨isPotential_ofFun _ _ fun _ => contDiffOn_const, fun _ => contDiffOn_const, fun x j y _ w => ?_,
      fun _ _ => by simp⟩
    show 0 ≤ levi (fun _ => (0 : ℝ) + 0) y w
    simp [levi]
theorem reg_flag (p : Unit × Fin 2) :
    IsRegFamily p1 fsPot fsPot projectiveLinePairSection (flagTh p) (fun _ => 0) (fun _ _ => 0) 1 (Real.exp (-Real.exp 1)) := by
  have h := (isRegFamilyInhabit p1 fsPot fsPot projectiveLinePairSection projLine_isSmoothPotential
    GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.projLine_fubiniStudy_isPosPot logNormSec_nonpos).1
  unfold flagTh
  split_ifs
  · exact h
  · refine ⟨h.1, h.2.1, fun t ht ht0 => ?_⟩
    obtain ⟨a, b, c, d, -, f⟩ := h.2.2 t ht ht0
    refine ⟨a, b, c, d, ?_, f⟩
    have hε : 0 ≤ epsT 1 t := by
      have h1 : Real.exp 1 ≤ Real.log (1 / t) := ell_ge ht ht0
      have h2 : 0 ≤ Real.log (Real.log (1 / t)) := Real.log_nonneg (by linarith [one_le_exp_one])
      unfold epsT
      rw [one_mul]
      exact div_nonneg h2 (by linarith [Real.exp_pos 1])
    intro x j y hy w
    have hyD : y ∈ (p1.chart j).target ∩ (p1.chart j).symm ⁻¹' fsPot.U x := ⟨hy.1, hy.2.2⟩
    have hc : ContDiffAt ℝ 2 (fsPot.φ x ∘ (p1.chart j).symm) y :=
      ((projLine_isSmoothPotential.1 x j).contDiffAt (((p1.chart j).isOpen_inter_preimage_symm
        (fsPot.isOpen_U x)).mem_nhds hyD)).of_le two_le_inf
    show 0 ≤ levi (fun z => (0 : ℝ) + 0 + epsT 1 t * fsPot.φ x ((p1.chart j).symm z)) y w
    rw [levi_add_smul (f := fun _ => (0 : ℝ) + 0) (g := fun z => fsPot.φ x ((p1.chart j).symm z)) (epsT 1 t)
      contDiffAt_const hc w]
    have h0 : levi (fun _ : Fin 1 → ℂ => (0 : ℝ) + 0) y w = 0 := by simp [levi]
    rw [h0, zero_add]
    exact mul_nonneg hε (projLine_isPlurisubharmonic x j y hyD w)
def sysFlag : AnSys 1 (Unit × Fin 2) :=
  { sysLog with
    th := flagTh, ph := fun _ _ => 0, phT := fun _ _ _ => 0, C₅ := 0, C := 1, t₀ := Real.exp (-Real.exp 1)
    sing := sing_flag, reg := reg_flag
    c2 := fun _ => (isRegFamilyInhabit p1 fsPot fsPot projectiveLinePairSection projLine_isSmoothPotential
      GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular.projLine_fubiniStudy_isPosPot logNormSec_nonpos).2 }
def frame (_ : Unit) (y : OnePoint ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; crd0 y, 1]
instance uniqueHead : Unique {a : Fin 2 // (a : ℕ) < 1} where
  default := ⟨0, by decide⟩
  uniq a := Subtype.ext (Fin.ext (by have := a.2; simp; omega))
def disc : Set (OnePoint ℂ) := ((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 1
def discPot (p : Unit × Fin 2) : LocPot (OnePoint ℂ) :=
  LocPot.ofFun fun y => if p.2 = 0 then -(1 / 2) * Real.log (1 - ‖crd0 y‖ ^ 2) else 0
end GlobalTheory.CompanionTheory.Ar.PB.LineModel


