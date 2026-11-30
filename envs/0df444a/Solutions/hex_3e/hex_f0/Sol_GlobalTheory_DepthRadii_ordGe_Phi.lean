-- Prove2me | solution 1 for GlobalTheory.DepthRadii.ordGe_Phi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:47:12.473748+00:00
-- url     : https://prove2.me/submissions/c170e0c2-1c62-4112-852b-87fec27d57bb

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_86.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSolutionOrdGeRadius
import Theorems.hex_45.hex_53.Thm_GlobalTheory_DepthRadii_ordGe_pow
import Theorems.hex_a0.hex_da.Thm_GlobalTheory_DepthRadii_term_bound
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
variable {C : Type} [Field C] {d M : ℕ}
namespace GlobalTheory.DepthRadii
theorem _root_.solution {v : AddValuation C (WithTop ℝ)} {ρ : Fin M → ℝ} {p : ℕ} (hp : 3 ≤ p)
    {c : Fin d → ℕ → Fin d → C} (hc0 : ∀ a, c a 0 = Pi.single a 1) (dp : Fin d → ℤ)
    (hdp : ∀ a, -1 ≤ dp a)
    (hc : ∀ a (n : ℕ) b, ((-(n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b))
    (hgood : ∀ a, 0 ≤ dp a → c a 1 = 0 ∧
        (∀ (n : ℕ) b, 1 ≤ n → ((1 - (n : ℝ) : ℝ) : WithTop ℝ) ≤ v (c a n b)) ∧
        (∀ b, c a 2 b ≠ 0 → dp a - 1 ≤ dp b))
    {z s : Fin d → MvPowerSeries (Fin M) C} (hzb : ∀ b, OrdGe v ρ (z b) (radius p (dp b)))
    (hs : ∀ b, OrdGe v ρ (s b) (radius p (dp b))) (b : Fin d) :
    OrdGe v ρ (Phi p c z s b) (radius p (dp b)) := by
  intro α
  rw [coeff_Phi hc0]
  apply AddValuation.map_le_sub v (hzb b α)
  apply AddValuation.map_le_sum
  intro n _
  apply AddValuation.map_le_sum
  intro a _
  by_cases hne : c a (n + 1) b = 0
  · rw [hne, zero_mul, AddValuation.map_zero]; exact le_top
  have h1 := term_bound v hp dp c hdp hc hgood a (n + 1) b (by omega) hne
  have h2 := ordGe_pow (hs a) (p ^ (n + 1)) α
  rw [AddValuation.map_mul]
  calc ((radius p (dp b) - ∑ m, ρ m * ((α m : ℕ) : ℝ) : ℝ) : WithTop ℝ)
      = ((radius p (dp b) - (p : ℝ) ^ (n + 1) * radius p (dp a) : ℝ) : WithTop ℝ) +
        ((((p ^ (n + 1) : ℕ) : ℝ) * radius p (dp a) - ∑ m, ρ m * ((α m : ℕ) : ℝ) : ℝ) : WithTop ℝ) := by
        rw [← WithTop.coe_add]; congr 1; push_cast; ring
    _ ≤ _ := add_le_add h1 h2
end GlobalTheory.DepthRadii
