-- Prove2me | solution 1 for GlobalTheory.DepthRadii.const_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T18:33:52.600859+00:00
-- url     : https://prove2.me/submissions/86d35202-ea4a-47ae-9b5c-f6afc49a4ae2

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_7d.hex_2d.Thm_GlobalTheory_DepthRadii_coeff_Phi

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.DepthRadii
noncomputable section
variable {C : Type} [Field C] {d M : ℕ}
variable {p : ℕ} {c : Fin d → ℕ → Fin d → C} {z : Fin d → MvPowerSeries (Fin M) C}
  (hp : 3 ≤ p) (hc0 : ∀ a, c a 0 = Pi.single a 1)
  (hz : ∀ b (α : Fin M →₀ ℕ), Finsupp.degree α ≠ 1 → coeff α (z b) = 0)
include hc0 hz
namespace GlobalTheory.DepthRadii
theorem _root_.solution (t : Fin d → MvPowerSeries (Fin M) C) (b : Fin d) :
    constantCoeff (Phi p c z t b) = 0 := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_Phi hc0]
  simp only [map_zero, Finset.range_zero, Finset.sum_empty, sub_zero]
  exact hz b 0 (by simp)
end GlobalTheory.DepthRadii
