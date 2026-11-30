-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.lintegral_setLIntegral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:58:21.212397+00:00
-- url     : https://prove2.me/submissions/0057e3af-7162-4343-aee4-fff62dd79281

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Theorems.hex_f2.hex_c3.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_setLIntegral_comp_mul
import Theorems.hex_c0.hex_1a.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_lintegral_weight_mul
import Theorems.hex_6a.hex_15.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_lintegral_indicator_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (h : Hyp ν u L D Λ E S) {H : G → ℝ≥0∞} (hH : Measurable H)
    (hΛ : ∀ p ∈ Λ, ∀ g, H (p * g) = H g) :
    ∫⁻ X in D, ∫⁻ g in E, H (u X * g) ∂μ ∂ν = ν D * ∫⁻ g in E, H g ∂μ := by
  simp_rw [h.setLIntegral_comp_mul]
  rw [h.lintegral_indicator_mul hH, h.lintegral_weight_mul hH hΛ]
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
