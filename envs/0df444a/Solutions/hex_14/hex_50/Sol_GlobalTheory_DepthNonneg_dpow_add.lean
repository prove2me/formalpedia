-- Prove2me | solution 1 for GlobalTheory.DepthNonneg.dpow_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:22:53.942266+00:00
-- url     : https://prove2.me/submissions/68d268d3-d04f-4b43-9967-874e04a8e459

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_ba.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsExpEqOfSubstLg
import Definitions.hex_32.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralInvariantDerivationLogStatement
import Definitions.hex_d2.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DepthNonnegIntegralOperatorIntegralVectors
import Theorems.hex_3e.hex_a0.Thm_GlobalTheory_FormalSeries_jacobian_X
import Theorems.hex_3d.hex_4e.Thm_GlobalTheory_FormalSeries_jacobian_apply
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.FormalSeries.jacobian_X
attribute [local simp] GlobalTheory.FormalSeries.jacobian_apply



set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthNonneg
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)}
variable [CharZero C]
namespace GlobalTheory.DepthNonneg
theorem _root_.solution {σ : Type} (n : ℕ) (x y : MvPowerSeries σ C) :
    dpow n (x + y) = ∑ m ∈ Finset.range (n + 1), dpow m x * dpow (n - m) y := by
  rw [dpow, add_pow, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  simp only [dpow]
  have h1 : (n.choose m : C) ≠ 0 := by exact_mod_cast (Nat.choose_pos hmn).ne'
  have h2 : (m.factorial : C) ≠ 0 := by exact_mod_cast m.factorial_ne_zero
  have h3 : ((n - m).factorial : C) ≠ 0 := by exact_mod_cast (n - m).factorial_ne_zero
  have hc : ((n.factorial : C))⁻¹ * (n.choose m : C) =
      ((m.factorial : C))⁻¹ * (((n - m).factorial : C))⁻¹ := by
    rw [← Nat.choose_mul_factorial_mul_factorial hmn]
    push_cast
    field_simp
  rw [show ((n.choose m : ℕ) : MvPowerSeries σ C) = MvPowerSeries.C (n.choose m : C) from
    (map_natCast _ _).symm]
  calc _ = MvPowerSeries.C ((n.factorial : C)⁻¹ * (n.choose m : C)) * (x ^ m * y ^ (n - m)) := by
        rw [map_mul]; ring
    _ = _ := by rw [hc, map_mul]; ring
end GlobalTheory.DepthNonneg
