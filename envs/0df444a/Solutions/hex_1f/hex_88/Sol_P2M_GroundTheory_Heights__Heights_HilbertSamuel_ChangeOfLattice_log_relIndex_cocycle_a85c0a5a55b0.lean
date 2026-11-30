-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfLattice_log_relIndex_cocycle_a85c0a5a55b0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:21:48.33358+00:00
-- url     : https://prove2.me/submissions/25869f16-13d9-4a88-87cd-9ed9b767e83b

import Mathlib
import Definitions.hex_4a.hex_21.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsNestedLattice
import Definitions.hex_ab.hex_cb.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry Filter Asymptotics
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
variable {Ω : Type} [Field Ω] [CharZero Ω] {J : Type} [Fintype J]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
theorem _root_.solution {M L L' : AddSubgroup Ω} (hL : M ≤ L) (hL' : M ≤ L')
    (h1 : M.relIndex L ≠ 0) (h2 : M.relIndex L' ≠ 0) :
    Real.log (L.relIndex L') - Real.log (L'.relIndex L) =
      Real.log (M.relIndex L') - Real.log (M.relIndex L) := by
  have e1 := AddSubgroup.relIndex_mul_relIndex M (L ⊓ L') L' (le_inf hL hL') inf_le_right
  have e2 := AddSubgroup.relIndex_mul_relIndex M (L ⊓ L') L (le_inf hL hL') inf_le_left
  rw [AddSubgroup.inf_relIndex_right] at e1
  rw [AddSubgroup.inf_relIndex_left] at e2
  rw [← e1] at h2 ⊢
  rw [← e2] at h1 ⊢
  have ha : (M.relIndex (L ⊓ L') : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (left_ne_zero_of_mul h2)
  have hb : (L.relIndex L' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul h2)
  have hb' : (L'.relIndex L : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (right_ne_zero_of_mul h1)
  push_cast
  rw [Real.log_mul ha hb, Real.log_mul ha hb']
  ring
end GroundTheory.Heights₂.Heights.HilbertSamuel.ChangeOfLattice
