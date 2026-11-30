-- Prove2me | solution 1 for GlobalTheory.ToSplit.exists_unit_descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T16:44:02.898101+00:00
-- url     : https://prove2.me/submissions/0c2e54b6-08ab-4ae9-ba21-97da199a8a22

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_fe.hex_3c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_FamMod
import Definitions.hex_6f.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitTorusPointsMulEquiv
import Definitions.hex_05.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_InvariantFunctionsDescend
import Definitions.hex_f1.hex_44.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineOpenAndBijectiveOfWeightUnits
import Definitions.hex_e5.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsAffineHomOfFlatQuotientOfAffineKernel
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsLocalUnitOfWeight
import Definitions.hex_2c.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsSplitExtDatumOfSplitTorusExtension
import Theorems.hex_92.hex_bb.Thm_GlobalTheory_FunDescent_exists_app_eq
import Theorems.hex_c7.hex_67.Thm_GlobalTheory_FunDescent_isUnit_of_isUnit_app
import Theorems.hex_c1.hex_4c.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_unit_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ToSplit
open ReciprocityTheory.ChartRestriction.G.Geo.Tor
variable {S : Scheme.{0}} {X Y : Over S} (π : Y ⟶ X) [Flat π.left] [Surjective π.left]
  [QuasiCompact π.left]
namespace GlobalTheory.ToSplit
theorem _root_.solution (U : X.left.Opens) (f : Γ(Y.left, π.left ⁻¹ᵁ U)ˣ)
    (hf : ∀ (Z : Over S) (g₁ g₂ : Z ⟶ Y) (z : Z.left), g₁ ≫ π = g₂ ≫ π → π.left (g₁.left z) ∈ U →
      π.left (g₂.left z) ∈ U → gm g₁.left z _ f = gm g₂.left z _ f) :
    ∃ a : Γ(X.left, U)ˣ, pullU π.left U a = f := by
  obtain ⟨a, ha⟩ := FunDescent.exists_app_eq π.left U f.val fun Z g₁ g₂ h₁ h₂ e => by
    let Z' : Over S := Over.mk (g₂ ≫ Y.hom)
    let k₂ : Z' ⟶ Y := Over.homMk g₂ rfl
    let k₁ : Z' ⟶ Y := Over.homMk g₁ (by
      change g₁ ≫ Y.hom = g₂ ≫ Y.hom
      rw [← Over.w π, reassoc_of% e])
    have : res h₁ (pullU g₁ _ f) = res h₂ (pullU g₂ _ f) := unit_ext fun z hz => by
      rw [gm_id_res_pull g₁ z h₁ hz, gm_id_res_pull g₂ z h₂ hz]
      exact hf Z' k₁ k₂ z (Over.OverMorphism.ext e) (h₁ hz) (h₂ hz)
    exact congrArg Units.val this
  have hu : IsUnit a := FunDescent.isUnit_of_isUnit_app π.left U a (ha ▸ f.isUnit)
  exact ⟨hu.unit, Units.ext ha⟩
end GlobalTheory.ToSplit
