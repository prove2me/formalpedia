-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.mul_whisk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T21:38:58.125822+00:00
-- url     : https://prove2.me/submissions/6f02c912-e003-484b-bbed-b880e95997d5

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_ef.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtPull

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {A : Over S} [GrpObj A]
variable {T T' : Over S} (σ : T' ⟶ T)
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution (N : ℕ) : mulT A T' N ≫ (σ ▷ A) = (σ ▷ A) ≫ mulT A T N := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [mulT]
  · first
      | (simp [mulT, comp_pow]; done)
      | (simp [mulT]; done)
      | (simp only [mulT, Category.assoc, whiskerRight_snd, lift_snd]
         induction N with
         | zero => simp
         | succ n ih => simp [pow_succ, comp_mul, ih])
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
