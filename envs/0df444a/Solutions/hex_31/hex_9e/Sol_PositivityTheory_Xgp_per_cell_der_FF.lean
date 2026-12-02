-- Prove2me | solution 1 for PositivityTheory.Xgp.per_cell.der_FF
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:01:45.202215+00:00
-- url     : https://prove2.me/submissions/9996236d-e711-4316-abf3-c0400766577e

import Mathlib
import Definitions.hex_8b.hex_9c.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsTwiceDifferentiableAt
import Definitions.hex_19.hex_15.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_CompRightEqZero
import Definitions.hex_32.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_KappaSt
import Definitions.hex_5f.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_StatementsFibreLocal
import Definitions.hex_1b.hex_bf.Def_GroundTheory_HeightsAndTheta_Heights_Antisymmetric_Statements
import Definitions.hex_96.hex_e1.Def_ReciprocityTheory_AnalyticForms_LeviForms_HomDens
import Definitions.hex_11.hex_17.Def_Development_WeilBound_CoreStatements_PluriharmonicCharts_XPerCell
import Theorems.hex_9a.hex_16.Thm_PositivityTheory_Xgp_per_cell_der_cell
import Theorems.hex_82.hex_0d.Thm_PositivityTheory_Xgp_per_cell_low_tri
import Theorems.hex_b5.hex_24.Thm_PositivityTheory_Xgp_per_cell_up_of_tri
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
open PositivityTheory PositivityTheory.Xgp PositivityTheory.Xgp.per_cell
variable {N : ℕ}

theorem solution {b₀ : Matrix (Fin N) (Fin N) ℂ} (hb : b₀.BlockTriangular id) :
    HasFDerivAt FF (LL b₀) (fun a b => b₀ a b) := by
  classical
  unfold FF LL
  apply hasFDerivAt_pi.2
  intro a
  apply hasFDerivAt_pi.2
  intro b
  have hcell (c : Fin N) : HasFDerivAt (fun M => cellMat N (low M) a c)
      ((ent a c).comp low) (fun a b => b₀ a b) := by
    have h : HasFDerivAt (fun z => cellMat N z a c) (ent a c) (low (fun a b => b₀ a b)) := by
      rw [low_tri hb]
      exact der_cell a c
    exact h.comp _ low.hasFDerivAt
  have hup (c : Fin N) := (((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) b).comp
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) c).comp up)).hasFDerivAt
      (x := fun a b => b₀ a b))
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ => (hcell c).mul (hup c)
  simp only [Matrix.mul_apply]
  refine h.congr_fderiv ?_
  rw [low_tri hb, ReciprocityTheory.AnForm.P.cellMat_zero N]
  ext M
  simp [Matrix.one_apply, apply_ite, ite_apply, Finset.sum_add_distrib,
    ContinuousLinearMap.comp_apply, up_of_tri hb, add_comm]
