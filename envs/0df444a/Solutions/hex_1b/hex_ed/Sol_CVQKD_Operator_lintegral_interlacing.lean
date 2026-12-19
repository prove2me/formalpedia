-- Prove2me | solution 1 for CVQKD.Operator.lintegral_interlacing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:41.932017+00:00
-- url     : https://prove2.me/submissions/c7ed15dc-7dc2-49bd-baf4-593c7059a985

import Definitions.hex_ce.hex_0b.Def_CVQKD_Operator_RadialCoordinates
import Definitions.hex_85.hex_25.Def_CVQKD_Resolution_MatrixBallMass

noncomputable section

/-! Focused real eigenvalue coordinates for the complex two-column Gram integral.
The input u is the squared norm of the nonzero first column. The ordered
eigenvalues x>u>y>0 map to the two positive squared column coordinates. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Matrix
open scoped BigOperators ENNReal
open CVQKD
open CVQKD.Operator

theorem solution (G : ℝ × ℝ → ℝ≥0∞) (hG : Measurable G) :
    (∫⁻ u in Ioi (0:ℝ), ∫⁻ p in radialColumnDomain u, G p) =
      ∫⁻ p in radialOrderedChamber, ENNReal.ofReal (p.1-p.2) * G p := by
  let F := fun u : ℝ => fun p : ℝ × ℝ => (radialColumnDomain u).indicator G p
  have hFm : Measurable (Function.uncurry F) :=
    measurable_radialColumnDomain_indicator G hG
  have hFu (u : ℝ) : (∫⁻ p, F u p) = ∫⁻ p in radialColumnDomain u, G p := by
    exact lintegral_indicator (measurableSet_Ioi.prod measurableSet_Ioo) G
  have hzero (u : ℝ) (hu : u ∉ Ioi (0:ℝ)) : (∫⁻ p, F u p) = 0 := by
    have hd : radialColumnDomain u = ∅ := by
      ext p
      simp only [radialColumnDomain, mem_prod, mem_Ioi, mem_Ioo, mem_empty_iff_false,
        iff_false, not_and]
      intro _ hy hyu
      exact hu (hy.trans hyu)
    simp [F, hd]
  have houter : (∫⁻ u in Ioi (0:ℝ), ∫⁻ p, F u p) = ∫⁻ u, ∫⁻ p, F u p := by
    rw [← lintegral_indicator measurableSet_Ioi]
    apply lintegral_congr
    intro u
    by_cases hu : u ∈ Ioi (0:ℝ)
    · exact indicator_of_mem hu _
    · simp [indicator_of_notMem hu, hzero u hu]
  simp_rw [← hFu]
  rw [houter, lintegral_lintegral_swap hFm.aemeasurable,
    ← lintegral_indicator measurableSet_radialOrderedChamber]
  apply lintegral_congr
  intro p
  by_cases hy : 0 < p.2
  · have he : (fun u => F u p) = (Ioo p.2 p.1).indicator (fun _ => G p) := by
      funext u
      simp only [F, indicator, radialColumnDomain, mem_prod, mem_Ioi, mem_Ioo]
      congr 1
      exact propext (by tauto)
    rw [he, lintegral_indicator measurableSet_Ioo, lintegral_const,
      Measure.restrict_apply_univ, Real.volume_Ioo]
    by_cases hxy : p.2 < p.1
    · rw [indicator_of_mem (show p ∈ radialOrderedChamber from ⟨hy,hxy⟩)]
      exact mul_comm _ _
    · rw [indicator_of_notMem (show p ∉ radialOrderedChamber from fun h => hxy h.2)]
      rw [ENNReal.ofReal_eq_zero.mpr (sub_nonpos.mpr (le_of_not_gt hxy)), mul_zero]
  · have he : (fun u => F u p) = 0 := by
      funext u
      exact indicator_of_notMem (fun h => hy h.2.1) _
    rw [he]
    change (∫⁻ _ : ℝ, 0) = _
    rw [lintegral_zero]
    exact (indicator_of_notMem (fun h => hy h.1) _).symm
