-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation.all_of_periodic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T07:08:35.189246+00:00
-- url     : https://prove2.me/submissions/185cdb3d-3227-4eb3-8cc6-25206fd8379f

import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_80.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ConstBFMul
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.DVR
open ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi IsLocalRing QForm
open ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
namespace ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
theorem _root_.solution {P : ℚ → Prop} (hmono : ∀ r r' : ℚ, r' ≤ r → P r → P r') {d : ℚ} (hd : d ≠ 0)
    (hper : ∀ r, P r ↔ P (r + d)) (r₁ r₂ : ℚ) (h : P r₁) : P r₂ := by
  have he : ∀ r, P r → P (r + |d|) := by
    intro r hr
    rcases lt_or_gt_of_ne hd with hneg | hpos
    · rw [abs_of_neg hneg]
      have h1 : P (r - d) := (hper (r - d)).2 (by rwa [sub_add_cancel])
      simpa [sub_eq_add_neg] using h1
    · rw [abs_of_pos hpos]
      exact (hper r).1 hr
  have hn : ∀ k : ℕ, P (r₁ + k * |d|) := by
    intro k
    induction k with
    | zero => simpa using h
    | succ k ih =>
      have h2 := he _ ih
      convert h2 using 1
      push_cast
      ring
  have hpos : 0 < |d| := abs_pos.2 hd
  obtain ⟨k, hk⟩ := exists_nat_gt ((r₂ - r₁) / |d|)
  rw [div_lt_iff₀ hpos] at hk
  exact hmono _ _ (by linarith) (hn k)
end ReciprocityTheory.ChartRestriction.G.DVR.PeriodicValuation
