-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_contDiffAt_oscChartPot_d5fec198c4b5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:07:29.151507+00:00
-- url     : https://prove2.me/submissions/64ae902f-93f5-4ee5-aa28-ea33b227fe74

import Mathlib
import Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a8.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_POscLineDensity
import Theorems.hex_31.hex_ff.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_oscChartPot_eq_3718cb62f3b0
import Theorems.hex_f0.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_Taut_contDiffAt_oscW_54f405c55a36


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open InnerProductSpace Laplacian ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
open GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
theorem _root_.solution {x : ℂ} (hx : x ≠ 0) : ContDiffAt ℝ 2 OscLine.oscChartPot x := by
  have hfun : OscLine.oscChartPot = fun x : ℂ => Real.log (Real.sqrt (Real.exp (2 * Taut.oscW x)) /
      Real.sqrt (1 + Real.exp (2 * Taut.oscW x) * ‖x‖ ^ 2)) := funext oscChartPot_eq
  rw [hfun]
  have hW : ContDiffAt ℝ 2 Taut.oscW x :=
    (Taut.contDiffAt_oscW hx).of_le (WithTop.coe_le_coe.2 le_top)
  have hρ : ContDiffAt ℝ 2 (fun x : ℂ => Real.exp (2 * Taut.oscW x)) x :=
    (contDiffAt_const.mul hW).exp
  have hn : ContDiffAt ℝ 2 (fun x : ℂ => ‖x‖ ^ 2) x := (contDiff_norm_sq ℝ).contDiffAt
  have hb : ContDiffAt ℝ 2 (fun x : ℂ => 1 + Real.exp (2 * Taut.oscW x) * ‖x‖ ^ 2) x :=
    contDiffAt_const.add (hρ.mul hn)
  have hbpos : 0 < 1 + Real.exp (2 * Taut.oscW x) * ‖x‖ ^ 2 := by positivity
  have hs1 := hρ.sqrt (Real.exp_pos _).ne'
  have hs2 := hb.sqrt hbpos.ne'
  refine (hs1.div hs2 (Real.sqrt_pos.2 hbpos).ne').log ?_
  exact (div_pos (Real.sqrt_pos.2 (Real.exp_pos _)) (Real.sqrt_pos.2 hbpos)).ne'
end GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
