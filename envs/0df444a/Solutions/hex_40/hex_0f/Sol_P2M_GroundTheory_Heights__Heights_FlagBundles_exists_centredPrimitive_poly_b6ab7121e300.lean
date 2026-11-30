-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_FlagBundles_exists_centredPrimitive_poly_b6ab7121e300
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T17:23:47.805502+00:00
-- url     : https://prove2.me/submissions/318ebcf0-2081-48a7-bf8c-8f29a3ecbec1

import Mathlib
import Definitions.hex_e4.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_Statements
import Definitions.hex_24.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_FlagBundles_ZonalPairingCalculus
import Theorems.hex_cb.hex_3d.Thm_P2M_GroundTheory_Heights__Heights_FlagBundles_exists_polynomial_antiderivative_73d7311d4aed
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
open Polynomial MeasureTheory Set
noncomputable section
namespace GroundTheory.Heights₂.Heights.FlagBundles
theorem _root_.solution (F : ℝ[X]) :
    ∃ G : ℝ[X], (∀ c, centredPrimitive F c = G.eval c) ∧
      derivative G = F - C (uniformMean F.eval) ∧ G.eval (-1) = 0 ∧ G.eval 1 = 0 := by
  obtain ⟨q, hq⟩ := exists_polynomial_antiderivative (F - C (uniformMean F.eval))
  have hprim : ∀ c, centredPrimitive F c = q.eval c - q.eval (-1) := by
    intro c
    unfold centredPrimitive
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt]
    · intro x _
      have := q.hasDerivAt x
      rwa [hq, eval_sub, eval_C] at this
    · exact (F.continuous.sub continuous_const).intervalIntegrable _ _
  refine ⟨q - C (q.eval (-1)), fun c => by rw [hprim]; simp, by simp [hq], by simp, ?_⟩
  have h1 := hprim 1
  unfold centredPrimitive at h1
  rw [intervalIntegral.integral_sub (F.continuous.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const] at h1
  simp only [eval_sub, eval_C]
  rw [← h1]
  unfold uniformMean
  simp only [smul_eq_mul]
  ring
end GroundTheory.Heights₂.Heights.FlagBundles
