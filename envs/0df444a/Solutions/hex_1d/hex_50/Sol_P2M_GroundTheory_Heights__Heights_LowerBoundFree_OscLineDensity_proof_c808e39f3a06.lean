-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_proof_c808e39f3a06
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:44:36.752559+00:00
-- url     : https://prove2.me/submissions/4b3e4b57-3b19-4421-b3bd-a605986af97e

import Mathlib
import Definitions.hex_90.hex_8d.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsOscLineDensity
import Definitions.hex_66.hex_42.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_StatementsLaplacianHoloComp
import Definitions.hex_9b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFS
import Definitions.hex_a8.hex_df.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_POscLineDensity
import Theorems.hex_4a.hex_4e.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_maDensity_comp_eval_ee9a3e7a2ee6
import Theorems.hex_14.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_contDiffAt_oscChartPot_d5fec198c4b5
import Theorems.hex_ea.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_OscLineDensity_log_oscMuNorm_line_0bf557804a98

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
theorem _root_.solution (h : LaplacianHoloComp.Statement) : OscLineDensity.Statement := by
  intro A B y hd h0 h1
  set t0 := y 0 with ht0
  set z0 : ℂ → ℂ := fun t => A 0 + B 0 * t with hz0
  set xf : ℂ → ℂ := fun t => (A 1 + B 1 * t) / (A 0 + B 0 * t) with hxf
  set g : ℂ → ℝ := fun t => Real.log (OscLine.oscMuNorm (fun p => A p.2 + B p.2 * t)) with hg
  have hden : maDensity (fun _ y' => Real.log (OscLine.oscMuNorm (fun p => A p.2 + B p.2 * y' 0))) y =
      Δ g t0 / (2 * Real.pi) := maDensity_comp_eval g y
  rw [hden]

  have hz0an : AnalyticAt ℂ z0 t0 := analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hz1an : AnalyticAt ℂ (fun t : ℂ => A 1 + B 1 * t) t0 :=
    analyticAt_const.add (analyticAt_const.mul analyticAt_id)
  have hxan : AnalyticAt ℂ xf t0 := hz1an.div hz0an h0
  have hx0 : xf t0 ≠ 0 := div_ne_zero h1 h0

  have hev : ∀ᶠ t in 𝓝 t0, z0 t ≠ 0 := hz0an.continuousAt.eventually_ne h0
  have hgeq : g =ᶠ[𝓝 t0] (OscLine.oscChartPot ∘ xf) - (fun t => Real.log ‖z0 t‖) := by
    filter_upwards [hev] with t ht
    exact log_oscMuNorm_line A B ht
  have hφ : ContDiffAt ℝ 2 OscLine.oscChartPot (xf t0) := contDiffAt_oscChartPot hx0
  have hcomp : ContDiffAt ℝ 2 (OscLine.oscChartPot ∘ xf) t0 :=
    hφ.comp t0 (hxan.contDiffAt.restrict_scalars ℝ)
  have hharm : HarmonicAt (fun t => Real.log ‖z0 t‖) t0 := hz0an.harmonicAt_log_norm h0
  have hΔg : Δ g t0 = ‖deriv xf t0‖ ^ 2 * Δ OscLine.oscChartPot (xf t0) := by
    rw [(laplacian_congr_nhds hgeq).eq_of_nhds, hcomp.laplacian_sub hharm.1, hharm.2.eq_of_nhds,
      Pi.zero_apply, sub_zero]
    exact h _ _ _ hφ hxan

  have hdx : HasDerivAt xf ((B 1 * 1 * (A 0 + B 0 * t0) - (A 1 + B 1 * t0) * (B 0 * 1)) /
      (A 0 + B 0 * t0) ^ 2) t0 :=
    (((hasDerivAt_id t0).const_mul (B 1)).const_add (A 1)).div
      (((hasDerivAt_id t0).const_mul (B 0)).const_add (A 0)) h0
  have hderiv : deriv xf t0 = (A 0 * B 1 - A 1 * B 0) / (A 0 + B 0 * t0) ^ 2 := by
    rw [hdx.deriv]
    congr 1
    ring
  rw [hΔg, hderiv, norm_div, norm_pow]
  have hn0 : 0 < ‖A 0 + B 0 * t0‖ := norm_pos_iff.mpr h0
  have := Real.pi_pos
  field_simp
  ring
end GroundTheory.Heights₂.Heights.LowerBoundFree.OscLineDensity
