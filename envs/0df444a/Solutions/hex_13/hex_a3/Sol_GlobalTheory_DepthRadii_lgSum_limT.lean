-- Prove2me | solution 1 for GlobalTheory.DepthRadii.lgSum_limT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T00:05:04.700239+00:00
-- url     : https://prove2.me/submissions/e04e357c-c00f-4bad-9ac1-6f519c2d7c47

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_8f.hex_fb.Thm_GlobalTheory_DepthRadii_agree_pow_succ
import Theorems.hex_da.hex_ca.Thm_GlobalTheory_DepthRadii_const_iterT
import Theorems.hex_93.hex_b0.Thm_GlobalTheory_DepthRadii_agree_iterT
import Theorems.hex_ed.hex_c2.Thm_GlobalTheory_DepthRadii_agree_limT
import Theorems.hex_56.hex_c3.Thm_GlobalTheory_DepthRadii_const_limT
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm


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
include hp
namespace GlobalTheory.DepthRadii
theorem _root_.solution (b : Fin d) : lgSum p c (limT p c z) b = z b := by
  ext α

  have hT := agree_limT hp hc0 hz (Finsupp.degree α + 1)
  have hlim0 := const_limT hp hc0 hz
  have hT0 := const_iterT (p := p) hc0 hz (Finsupp.degree α + 1)
  have h1 : coeff α (lgSum p c (limT p c z) b) =
      coeff α (lgSum p c (iterT p c z (Finsupp.degree α + 1)) b) := by
    show ∑ n ∈ Finset.range (Finsupp.degree α + 1), ∑ a, c a n b * coeff α (limT p c z a ^ (p ^ n)) =
      ∑ n ∈ Finset.range (Finsupp.degree α + 1),
        ∑ a, c a n b * coeff α (iterT p c z (Finsupp.degree α + 1) a ^ (p ^ n))
    apply Finset.sum_congr rfl
    intro n _
    apply Finset.sum_congr rfl
    intro a _
    have hpn : p ^ n = (p ^ n - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_pow _ _ (by omega))).symm
    rw [hpn, agree_pow_succ (hlim0 a) (hT0 a) (hT a) _ α (Nat.lt_succ_self _)]
  have h2 : coeff α (Phi p c z (iterT p c z (Finsupp.degree α + 1)) b) =
      coeff α (iterT p c z (Finsupp.degree α + 1) b) :=
    (agree_iterT hp hc0 hz (Finsupp.degree α + 1) b α (Nat.lt_succ_self _)).symm
  simp only [Phi, map_add, map_sub] at h2
  rw [h1]
  linear_combination -h2
end GlobalTheory.DepthRadii
