-- Prove2me | solution 2 for PositivityTheory.Xgp.per_cell.der_FF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:33:45.417141+00:00
-- url     : https://prove2.me/submissions/761451d2-ef23-4da3-81e2-0878fb7ba0cc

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
namespace PositivityTheory.Xgp.per_cell
theorem _root_.solution {b₀ : Matrix (Fin N) (Fin N) ℂ} (hb : b₀.BlockTriangular id) :
    HasFDerivAt FF (LL b₀) (fun a b => b₀ a b) := by
  refine hasFDerivAt_pi.2 fun a => hasFDerivAt_pi.2 fun b => ?_
  simp only [FF, Matrix.mul_apply, Matrix.of_apply]
  have h1 : ∀ c, HasFDerivAt (fun M : Fin N → Fin N → ℂ => cellMat N (low M) a c) ((ent a c).comp low)
      (fun a b => b₀ a b) := fun c => by
    have h := der_cell a c
    rw [← low_tri hb] at h
    exact h.comp _ low.hasFDerivAt
  have h2 : ∀ c, HasFDerivAt (fun M : Fin N → Fin N → ℂ => up M c b)
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) b).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) c).comp up)) (fun a b => b₀ a b) :=
    fun c => ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => ℂ) b).comp
        ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin N => Fin N → ℂ) c).comp up)).hasFDerivAt
  have h := HasFDerivAt.fun_sum (u := Finset.univ) fun c _ => (h1 c).mul (h2 c)
  refine HasFDerivAt.congr_fderiv h (Eq.symm ?_)
  rw [low_tri hb, up_of_tri hb, cellMat_zero N, Finset.sum_add_distrib, add_comm]
  congr 1
  simp [Matrix.one_apply]
end PositivityTheory.Xgp.per_cell
