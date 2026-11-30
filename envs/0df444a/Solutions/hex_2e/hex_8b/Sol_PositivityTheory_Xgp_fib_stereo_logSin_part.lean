-- Prove2me | solution 1 for PositivityTheory.Xgp.fib_stereo.logSin_part
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T00:24:26.090126+00:00
-- url     : https://prove2.me/submissions/0fa0417e-aa3f-43e9-a6ac-c84b88b3864d

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_ba.hex_e0.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_LintegralStereo
import Definitions.hex_5e.hex_f5.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XFibStereo
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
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



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.fib_stereo
open MeasureTheory Set
open scoped ENNReal NNReal
namespace PositivityTheory.Xgp.fib_stereo
theorem _root_.solution (a₀ a₁ : ℂ) :
    logSin 1 a₀ a₁ = (1 / 2) * Real.log ((1 - ∑ i, nF a₀ i * nF a₁ i) / 2) := by
  have hN : ∀ u : ℂ, ‖u‖ ^ 2 = u.re ^ 2 + u.im ^ 2 := fun u => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have e1 : ∀ u v : ℂ, herm2 1 ![1, u] ![1, v] = 1 + (starRingEnd ℂ) u * v := by
    intro u v
    simp [herm2, dotProduct, Fin.sum_univ_two]
  have e2 : ∀ u : ℂ, (herm2 1 ![1, u] ![1, u]).re = 1 + (u.re ^ 2 + u.im ^ 2) := by
    intro u
    rw [e1]
    simp [Complex.mul_re]
    ring
  have e3 : ‖herm2 1 ![1, a₀] ![1, a₁]‖ ^ 2 =
      (1 + (a₀.re * a₁.re + a₀.im * a₁.im)) ^ 2 + (a₀.re * a₁.im - a₀.im * a₁.re) ^ 2 := by
    rw [e1, hN]
    simp [Complex.mul_re, Complex.mul_im]
    ring
  have hs : ∑ i, nF a₀ i * nF a₁ i =
      (2 * a₀.re / (1 + ‖a₀‖ ^ 2)) * (2 * a₁.re / (1 + ‖a₁‖ ^ 2)) +
      (2 * a₀.im / (1 + ‖a₀‖ ^ 2)) * (2 * a₁.im / (1 + ‖a₁‖ ^ 2)) +
      ((1 - ‖a₀‖ ^ 2) / (1 + ‖a₀‖ ^ 2)) * ((1 - ‖a₁‖ ^ 2) / (1 + ‖a₁‖ ^ 2)) := by
    rw [Fin.sum_univ_three]
    rfl
  unfold logSin
  rw [e2, e2, e3, hs, hN, hN]
  congr 2
  have p0 : (0 : ℝ) < 1 + (a₀.re ^ 2 + a₀.im ^ 2) := by positivity
  have p1 : (0 : ℝ) < 1 + (a₁.re ^ 2 + a₁.im ^ 2) := by positivity
  field_simp
  ring
end PositivityTheory.Xgp.fib_stereo
