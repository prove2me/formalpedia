-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.PerDiag.exists_cell_coords
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T14:13:52.265382+00:00
-- url     : https://prove2.me/submissions/85783733-eb0f-4569-af00-fb50036fd781

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_07.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsOpenFlagDomainNondegenerateMinorsStatement
import Definitions.hex_f8.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetComparableGramBoundStatement
import Definitions.hex_7a.hex_37.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_GramLogUnitaryTriangularInvarianceStatement
import Definitions.hex_56.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LocalBruhatCellAnalyticCoordinatesStatement
import Definitions.hex_bd.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagPotentialLeviFormCellStatement
import Definitions.hex_9a.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_PeriodChartPotentialLeviForm
import Theorems.hex_f0.hex_05.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_PlurRe_congr
import Theorems.hex_ed.hex_af.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_plurRe_stepCorr
import Theorems.hex_af.hex_96.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_stepPot_unitary_mul
import Theorems.hex_f4.hex_33.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_stepPot_mul_triangular
import Theorems.hex_87.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_inFlagDomain_base
import Theorems.hex_01.hex_cc.Thm_GlobalTheory_CompanionTheory_Ar_PB_PerDiag_continuous_cellMat
import Theorems.hex_95.hex_0a.Thm_GlobalTheory_T_flag_domain_unitary_triangular
import Theorems.hex_08.hex_e7.Thm_GlobalTheory_T_isOpen_flag_domain_nondegenerate_minors
import Theorems.hex_eb.hex_25.Thm_GlobalTheory_T_local_bruhat_cell_analytic_coordinates
import Theorems.hex_af.hex_36.Thm_ReciprocityTheory_AnForm_P_cellMat_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open GlobalTheory.CompanionTheory.Ar.PB.PerDiag
variable {e N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB.PerDiag
theorem _root_.solution {j : ℕ} (hj : j ≤ N) (gc : (Fin e → ℂ) → Matrix (Fin N) (Fin N) ℂ)
    (z0 : Fin e → ℂ) (han : ∀ a b, AnalyticAt ℂ (fun w => gc w a b) z0)
    (hdom : ∀ᶠ w in 𝓝 z0, InFlagDomain N j (gc w)) :
    ∃ z : (Fin e → ℂ) → Pairs N → ℂ, AnalyticAt ℂ z z0 ∧ z z0 = 0 ∧
      (∀ i, PlurRe z0 fun w => stepPot N j i (gc w) - stepPot N j i (cellMat N (z w))) ∧
      ∀ v, fderiv ℂ z z0 v = 0 ↔
        ((gc z0)⁻¹ * Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v).BlockTriangular id := by
  obtain ⟨u, b₀, hu, hb₀, hdet, hub⟩ := GlobalTheory.T.flag_domain_unitary_triangular N j hj (gc z0) hdom.self_of_nhds
  have hgu : IsUnit (gc z0).det := hdom.self_of_nhds.1
  have huu : IsUnit u.det := by
    have : u.det * (gc z0).det = b₀.det := by rw [← Matrix.det_mul, hub]
    rw [← this] at hdet
    exact isUnit_of_mul_isUnit_left hdet
  have han' : ∀ a b, AnalyticAt ℂ (fun w => (u * gc w) a b) z0 := by
    intro a b
    simp only [Matrix.mul_apply]
    exact Finset.analyticAt_fun_sum _ fun c _ => analyticAt_const.fun_mul (han c b)
  obtain ⟨z, b, hz, hb, hz0, hev, hiff⟩ := GlobalTheory.T.local_bruhat_cell_analytic_coordinates e N (fun w => u * gc w) z0 han'
    (by simpa only [hub] using hb₀) (by simpa only [hub] using hdet)
  refine ⟨z, hz, hz0, fun i => ?_, fun v => ?_⟩
  · have hcell : ∀ᶠ w in 𝓝 z0, InFlagDomain N j (cellMat N (z w)) := by
      have hc : ContinuousAt (fun w => cellMat N (z w)) z0 :=
        (continuous_cellMat N).continuousAt.comp hz.continuousAt
      have hm : {g : Matrix (Fin N) (Fin N) ℂ | InFlagDomain N j g} ∈ 𝓝 (cellMat N (z z0)) := by
        rw [hz0, cellMat_zero N]
        exact (GlobalTheory.T.isOpen_flag_domain_nondegenerate_minors N j hj).1.mem_nhds inFlagDomain_base
      exact hc hm
    obtain ⟨ht, hdb, -⟩ := hev.self_of_nhds
    have hd0 : ∀ a, b z0 a a ≠ 0 := by
      intro a h
      rw [Matrix.det_of_upperTriangular ht] at hdb
      exact hdb.ne_zero (Finset.prod_eq_zero (Finset.mem_univ a) h)
    refine (plurRe_stepCorr (fun a => hb a a) hd0 j i).congr ?_
    filter_upwards [hev, hcell] with w ⟨h1, h2, h3⟩ hw
    rw [← stepPot_unitary_mul hu i (gc w), h3, stepPot_mul_triangular hj hw h1 h2 i]
    ring
  · have hD : (Matrix.of fun a b => fderiv ℂ (fun w => (u * gc w) a b) z0 v) =
        u * Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v := by
      ext a b
      have h1 : HasFDerivAt (fun w => ∑ c, u a c * gc w c b)
          (∑ c, u a c • fderiv ℂ (fun w => gc w c b) z0) z0 :=
        HasFDerivAt.fun_sum fun c _ => ((han c b).differentiableAt.hasFDerivAt).const_mul (u a c)
      simp only [Matrix.of_apply, Matrix.mul_apply]
      rw [h1.fderiv]
      simp
    rw [hiff v, hD, Matrix.mul_inv_rev]
    have : (gc z0)⁻¹ * u⁻¹ * (u * Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v) =
        (gc z0)⁻¹ * Matrix.of fun a b => fderiv ℂ (fun w => gc w a b) z0 v := by
      rw [Matrix.mul_assoc, ← Matrix.mul_assoc u⁻¹, Matrix.nonsing_inv_mul _ huu, Matrix.one_mul]
    rw [this]
end GlobalTheory.CompanionTheory.Ar.PB.PerDiag
