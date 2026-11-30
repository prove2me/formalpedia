-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurveForm_proof_be86a3fbaa2f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T02:27:37.131142+00:00
-- url     : https://prove2.me/submissions/e493cafa-c0fc-45e1-92ca-000ba08043f2

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_4b.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_PBarCurveForm
import Theorems.hex_0e.hex_75.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_normSqSum_one_36fc5092a34b
import Theorems.hex_3e.hex_44.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_BarCurve_wirtinger_wirtingerBar_pot_a07e8f93f6d8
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
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.FlagBundles
open scoped ComplexConjugate Topology
open GroundTheory.Heights₂.Heights
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
namespace BarCurveForm
theorem _root_.solution : BarCurveForm.Statement := by
  intro z hz
  have hz' : normSqSum (fun _ : Fin 1 => z) < 1 := by
    rw [BarCurve.normSqSum_one]
    have := norm_nonneg z
    nlinarith
  have hfun : (fun u : Fin 1 → ℂ => ((-(1 / 2 * Real.log (1 - ‖u 0‖ ^ 2)) : ℝ) : ℂ)) =
      fun v => ((-(1 / 2 * Real.log (1 - normSqSum v)) : ℝ) : ℂ) := by
    funext v; rw [BarCurve.normSqSum_one]
  have hkey : ddcDensity (fun w => -((1 / 2) * Real.log (1 - ‖w‖ ^ 2))) z =
      Real.pi⁻¹ / (1 - ‖z‖ ^ 2) ^ 2 := by
    simp only [ddcDensity]
    rw [hfun, BarCurve.wirtinger_wirtingerBar_pot _ hz', Complex.ofReal_re,
      BarCurve.normSqSum_one]
    have hpi := Real.pi_ne_zero
    have ht : (1 - ‖z‖ ^ 2) ≠ 0 := by
      have := norm_nonneg z
      nlinarith
    field_simp
  refine ⟨hkey, ?_⟩
  rw [hkey]
  have ht : 0 < 1 - ‖z‖ ^ 2 := by
    have := norm_nonneg z
    nlinarith
  positivity
end BarCurveForm
end GroundTheory.Heights₂.Heights.FlagBundles
