-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_pow_mul_mem_5bf1ddd11a32
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:54:56.47927+00:00
-- url     : https://prove2.me/submissions/0fae2c4d-7b48-4b61-b2f3-50276028e4be

import Mathlib
import Definitions.hex_c4.hex_1f.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_StatementsHodgeFibreSteps
import Definitions.hex_a4.hex_74.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_PHodgeFrameTransition
import Theorems.hex_37.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_HodgeFrameTransition_exists_value_of_mem_chartRing_67ab45d8e1f5
import Theorems.hex_c6.hex_98.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_exists_value_of_mem_chartRing_b156b3eda6c3
import Theorems.hex_15.hex_2d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_inv_35d403b074ab
import Theorems.hex_87.hex_66.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_mul_7ea2eb35845c
import Theorems.hex_70.hex_0d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_LowerBoundFree_LineFlag_isValueAt_pow_2ba9d424e05d
import Theorems.hex_8c.hex_b1.Thm_P2M_GroundTheory_Heights__Heights_LowerBoundFree_isValueAt_zero_4d4e53901f14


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
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped Matrix
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.HodgeFrameTransition
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.HodgeFrameTransition
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : (k : K) → ι k} {z : (Σ k, ι k) → ℂ}
    (hzP : z ∈ mcPts (mCoordIdeal y)) (hyc : segreCoord y c ≠ 0) (hz : ∀ k, z ⟨k, c k⟩ ≠ 0) {g a : Ω}
    (hg : IsUnitAt y g z) {n : ℕ} (ha : g ^ n * a ∈ chartRing ℤ (segreCoord y) c) :
    ∃ v, IsValueAt y a z v := by
  obtain ⟨w, hw⟩ := exists_value_of_mem_chartRing hyc hz ha
  obtain ⟨u, hu, hu0⟩ := hg
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hu0 (isValueAt_zero hzP hu)
  refine ⟨u⁻¹ ^ n * w, ?_⟩
  have := LineFlag.isValueAt_mul (LineFlag.isValueAt_pow (LineFlag.isValueAt_inv hzP hu hu0) n) hw
  rwa [← mul_assoc, ← mul_pow, inv_mul_cancel₀ hg0, one_pow, one_mul] at this
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.LowerBoundFree.HodgeFrameTransition
