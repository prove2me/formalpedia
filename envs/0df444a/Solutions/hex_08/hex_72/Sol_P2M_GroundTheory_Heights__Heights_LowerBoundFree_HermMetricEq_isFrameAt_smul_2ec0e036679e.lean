-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isFrameAt_smul_2ec0e036679e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:38.474343+00:00
-- url     : https://prove2.me/submissions/72ec48bf-01ec-4521-b900-91e2f807c659

import Mathlib
import Definitions.hex_af.hex_28.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_CoordinateIdeals
import Definitions.hex_26.hex_f2.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_IsMultiHomogChartMonomial
import Definitions.hex_a9.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_EventuallyInFrameDomain
import Theorems.hex_de.hex_e8.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_regularAt_smul_756b24a33ce3
import Theorems.hex_f0.hex_27.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_HermMetricEq_isLocSection_smul_4180ad8c7c6a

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo Filter Topology
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
  {y : (Σ k, ι k) → Ω} {z : (Σ k, ι k) → ℂ}
open GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
variable {E : Type} [AddCommGroup E] [Module Ω E] {N : ℕ}
namespace GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
theorem _root_.solution {W : ChartBundle ℤ (segreCoord y) N E} {b : Fin N → E} (s : K → ℂ)
    (hs : ∀ k, s k ≠ 0) (hb : IndefiniteRowSideFullHecke.LowerBoundFree.IsFrameAt y W z b) :
    IndefiniteRowSideFullHecke.LowerBoundFree.IsFrameAt y W (fun p => s p.1 * z p) b := by
  refine ⟨fun q => isLocSection_smul s hs rfl (hb.1 q), fun e he => ?_⟩
  have he' : IndefiniteRowSideFullHecke.LowerBoundFree.IsLocSection y W z e :=
    isLocSection_smul (fun k => (s k)⁻¹) (fun k => inv_ne_zero (hs k))
      (funext fun p => (inv_mul_cancel_left₀ (hs p.1) (z p)).symm) he
  obtain ⟨a, ha, hae⟩ := hb.2 e he'
  exact ⟨a, fun q => regularAt_smul s hs (ha q), hae⟩
end GroundTheory.Heights₂.Heights.LowerBoundFree.HermMetricEq
