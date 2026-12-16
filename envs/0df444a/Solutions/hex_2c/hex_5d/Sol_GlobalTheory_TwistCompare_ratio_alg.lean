-- Prove2me | solution 1 for GlobalTheory.TwistCompare.ratio_alg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T19:14:13.229857+00:00
-- url     : https://prove2.me/submissions/d8620ed5-ba5e-445f-95a1-ac7fa380be60

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_7f.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueTorusCompat
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_df.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CubTrivDeltaAndEvenUnique
import Definitions.hex_32.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsEvenCubicalTrivialisationLiftNilpotent
import Definitions.hex_ee.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCharacterSymmetricDefectTwiceFieldExt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.TwistCompare
open GlobalTheory GlobalTheory.UU GlobalTheory.CubTrivTorus GlobalTheory.CubeLift
theorem _root_.solution {U : Type} [CommGroup U] {a₁ a₂ a₃ a₄ a₅ a₆ a₇ s₁ s₂ s₃ s₄ s₅ s₆ s₇ g₁ g₂ g₃ g₄ g₅ g₆ g₇ c : U}
    (ha : a₁ * a₂ * a₃ * a₄ = c * a₅ * a₆ * a₇) (hs : s₁ * s₂ * s₃ * s₄ = c * s₅ * s₆ * s₇)
    (r₁ : s₁ = g₁ * a₁) (r₂ : s₂ = g₂ * a₂) (r₃ : s₃ = g₃ * a₃) (r₄ : s₄ = g₄ * a₄)
    (r₅ : s₅ = g₅ * a₅) (r₆ : s₆ = g₆ * a₆) (r₇ : s₇ = g₇ * a₇) :
    g₁ * g₂ * g₃ * g₄ = g₅ * g₆ * g₇ := by
  subst r₁ r₂ r₃ r₄ r₅ r₆ r₇
  have key : g₁ * g₂ * g₃ * g₄ * (c * a₅ * a₆ * a₇) = g₅ * g₆ * g₇ * (c * a₅ * a₆ * a₇) := by
    calc g₁ * g₂ * g₃ * g₄ * (c * a₅ * a₆ * a₇) = g₁ * g₂ * g₃ * g₄ * (a₁ * a₂ * a₃ * a₄) := by rw [ha]
      _ = g₁ * a₁ * (g₂ * a₂) * (g₃ * a₃) * (g₄ * a₄) := by ac_rfl
      _ = c * (g₅ * a₅) * (g₆ * a₆) * (g₇ * a₇) := hs
      _ = g₅ * g₆ * g₇ * (c * a₅ * a₆ * a₇) := by ac_rfl
  exact mul_right_cancel key
