-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FourB_MAComparison_hyp_inhabited_2120da5aee3e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T08:05:37.388869+00:00
-- url     : https://prove2.me/submissions/21f0f652-c9e7-45dc-a356-67f7f8173cca

import Mathlib
import Definitions.hex_9f.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_IsSemipositiveOn
import Definitions.hex_da.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovGeometry_AMassStA
import Definitions.hex_3b.hex_f5.Def_GroundTheory_HeightsAndTheta_Heights_LocalDensities_LeviFormGbPotOne
import Theorems.hex_ae.hex_4a.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FourB_gbPot_contDiff_2c49dcd22e3f
import Theorems.hex_81.hex_a8.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_FourB_leviForm_gbPot_one_f3b2116693be
import Theorems.hex_89.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbG_pos
import Theorems.hex_19.hex_24.Thm_ReciprocityTheory_ChartRestriction_G_ArakelovGeometry_gbPot_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FourB
open MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo
open scoped ENNReal ComplexOrder
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FourB
namespace MAComparison
theorem _root_.solution :
    MAComparison.Hyp (Set.univ : Set (Fin 1 → ℂ)) 0 ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbPot 0 := by
  have hcont : Continuous (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbPot (D := 1)) := gbPot_contDiff.continuous
  refine ⟨isOpen_univ, contDiff_const.contDiffOn, gbPot_contDiff.contDiffOn,
    contDiff_const.contDiffOn, ?_, ?_, ?_⟩
  · intro z _ w
    rw [zero_add, leviForm_gbPot_one]
    positivity
  · intro z _ w
    simp [leviForm]
  · intro k
    have hset : {z | z ∈ (Set.univ : Set (Fin 1 → ℂ)) ∧ -k ≤ (0 : (Fin 1 → ℂ) → ℝ) z -
        ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbPot z} = {z | ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbPot z ≤ k} := by
      ext z; simp only [Set.mem_ofPred_eq, Set.mem_univ, true_and, Pi.zero_apply, zero_sub]
      constructor <;> intro h <;> linarith
    rw [hset]
    refine Metric.isCompact_of_isClosed_isBounded (isClosed_le hcont continuous_const) ?_
    refine (Metric.isBounded_closedBall (x := (0 : Fin 1 → ℂ)) (r := Real.exp k)).subset ?_
    intro z hz
    simp only [Set.mem_ofPred_eq] at hz
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg (Real.exp_pos k).le).2 fun i => ?_
    have hG := ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbG_pos z
    have hlog : Real.log (ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbG z) ≤ 2 * k := by
      rw [ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbPot_eq] at hz; linarith
    have hle : ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbG z ≤ Real.exp (2 * k) := (Real.log_le_iff_le_exp hG).1 hlog
    have hi : ‖z i‖ ^ 2 ≤ ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbG z := by
      unfold ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.gbG
      have := Finset.single_le_sum (f := fun j => ‖z j‖ ^ 2) (fun j _ => by positivity)
        (Finset.mem_univ i)
      linarith
    have he : Real.exp (2 * k) = Real.exp k ^ 2 := by rw [← Real.exp_nat_mul]; ring_nf
    have h2 : ‖z i‖ ^ 2 ≤ Real.exp k ^ 2 := by linarith
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (Real.exp_pos k).le two_ne_zero).1 h2
end MAComparison
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.FourB
