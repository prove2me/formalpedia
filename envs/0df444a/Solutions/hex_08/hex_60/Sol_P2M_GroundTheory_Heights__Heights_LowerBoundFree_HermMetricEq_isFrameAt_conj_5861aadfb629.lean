-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_conj_5861aadfb629
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:37.477456+00:00
-- url     : https://prove2.me/submissions/59f38bf9-a19d-4b53-9496-2f626ea86e10

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Theorems.hex_36.hex_85.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_conj_24677f909d20
import Theorems.hex_82.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_conj_f2e9458579b3
import Theorems.hex_c8.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
import Theorems.hex_51.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_one_661faae583ac
attribute [local simp] P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjLine_y_zero_4f3b615e7508



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {W : ChartBundle ℤ (segreCoord y) N E} {b : Fin N → E}
    (hb : IndefiniteRowSideFullHecke.LowerBoundFree.IsFrameAt y W z b) :
    IndefiniteRowSideFullHecke.LowerBoundFree.IsFrameAt y W (fun p => starRingEnd ℂ (z p)) b := by
  refine ⟨fun q => isLocSection_conj (hb.1 q), fun e he => ?_⟩
  have he' : IndefiniteRowSideFullHecke.LowerBoundFree.IsLocSection y W z e := by
    have h := isLocSection_conj he
    simp only [RCLike.conj_conj] at h
    exact h
  obtain ⟨a, ha, hae⟩ := hb.2 e he'
  exact ⟨a, fun q => regularAt_conj (ha q), hae⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
