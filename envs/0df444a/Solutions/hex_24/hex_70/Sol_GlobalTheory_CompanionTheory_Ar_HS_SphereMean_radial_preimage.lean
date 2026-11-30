-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HS.SphereMean.radial_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:50:49.090131+00:00
-- url     : https://prove2.me/submissions/234f4641-4159-4bb5-8f4d-0fa353931dd5

import Mathlib
import Definitions.hex_23.hex_ec.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LogMeanShares_LogMeanStatements_HSClaim
import Definitions.hex_8b.hex_a6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OnbMat
import Definitions.hex_bd.hex_c7.Def_Development_AutomorphicSpectrum_Statements_MetricStatements_RankBound
import Definitions.hex_fb.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SphereMeanEqMahler
import Theorems.hex_b4.hex_9c.Thm_GlobalTheory_CompanionTheory_Ar_HS_SphereMean_radial_coe_of_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.HS NumberField MeasureTheory Matrix GroundTheory.Heights₂.Heights
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HS GlobalTheory.CompanionTheory.Ar.HS.SphereMean
open Metric Set
open scoped ENNReal Pointwise
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
namespace GlobalTheory.CompanionTheory.Ar.HS.SphereMean
theorem _root_.solution (p : sphere (0 : E) 1) (s : Set (sphere (0 : E) 1)) :
    (radial p ⁻¹' s ∩ ball 0 1) \ {0} = Ioo (0 : ℝ) 1 • ((↑) '' s : Set E) := by
  ext x
  simp only [Set.mem_sdiff, Set.mem_inter_iff, Set.mem_preimage, Metric.mem_ball, dist_zero_right,
    Set.mem_singleton_iff, Set.mem_smul, Set.mem_Ioo, Set.mem_image]
  constructor
  · rintro ⟨⟨hs, hb⟩, h0⟩
    refine ⟨‖x‖, ⟨norm_pos_iff.2 h0, hb⟩, ‖x‖⁻¹ • x, ⟨radial p x, hs, radial_coe_of_ne p h0⟩, ?_⟩
    rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.2 h0), one_smul]
  · rintro ⟨r, ⟨hr0, hr1⟩, y, ⟨q, hq, rfl⟩, rfl⟩
    have hq1 : ‖(q : E)‖ = 1 := norm_eq_of_mem_sphere q
    have hne : r • (q : E) ≠ 0 := by
      refine smul_ne_zero hr0.ne' ?_
      intro h
      rw [h, norm_zero] at hq1
      exact zero_ne_one hq1
    refine ⟨⟨?_, ?_⟩, hne⟩
    · have hrad : radial p (r • (q : E)) = q := by
        apply Subtype.ext
        rw [radial_coe_of_ne p hne, norm_smul, hq1, mul_one, Real.norm_eq_abs, abs_of_pos hr0,
          smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      rw [hrad]
      exact hq
    · rw [norm_smul, hq1, mul_one, Real.norm_eq_abs, abs_of_pos hr0]
      exact hr1
end GlobalTheory.CompanionTheory.Ar.HS.SphereMean
