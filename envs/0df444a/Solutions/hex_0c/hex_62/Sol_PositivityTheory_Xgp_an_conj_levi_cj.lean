-- Prove2me | solution 1 for PositivityTheory.Xgp.an_conj.levi_cj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T13:39:39.675148+00:00
-- url     : https://prove2.me/submissions/ee01ef1f-dfbe-495d-a56f-4ac82c5f77ab

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_46.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PullbackStatementHolds
import Definitions.hex_c0.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_HolomorphicConjugatePullback
import Definitions.hex_70.hex_8d.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XAnConj
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.an_conj
open scoped ContDiff
variable {e : ℕ} {X : Type} [TopologicalSpace X]
namespace PositivityTheory.Xgp.an_conj
theorem _root_.solution {g : (Fin e → ℂ) → ℝ} {z : Fin e → ℂ} (hg : ContDiffAt ℝ 2 g (cj e z)) (w : Fin e → ℂ) :
    levi (g ∘ cj e) z w = levi g (cj e z) (cj e w) := by
  have hev : fderiv ℝ (g ∘ cj e) =ᶠ[𝓝 z] fun y => (fderiv ℝ g (cj e y)).comp (cj e) := by
    have h1 : ∀ᶠ y in 𝓝 (cj e z), ContDiffAt ℝ 2 g y := hg.eventually (by simp)
    filter_upwards [(cj e).continuous.continuousAt.eventually h1] with y hy
    rw [fderiv_comp y (hy.differentiableAt (by norm_num)) (cj e).differentiableAt, (cj e).fderiv]
  have hH : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) (cj e z)) (cj e z) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt
  have h2 := ((hH.comp z (cj e).hasFDerivAt).clm_comp (hasFDerivAt_const (cj e) z)).fderiv
  have h3 : ∀ a b, fderiv ℝ (fderiv ℝ (g ∘ cj e)) z a b = fderiv ℝ (fderiv ℝ g) (cj e z) (cj e a) (cj e b) := by
    intro a b
    rw [hev.fderiv_eq]
    erw [h2]
    simp
  have h4 : cj e (Complex.I • w) = -(Complex.I • cj e w) := by
    ext i; simp [cj]
  unfold levi
  rw [h3, h3, h4]
  simp
end PositivityTheory.Xgp.an_conj
