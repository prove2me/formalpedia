-- Prove2me | solution 1 for GlobalTheory.PowerPullback.lift_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:09:23.230361+00:00
-- url     : https://prove2.me/submissions/baa7682f-a55b-414a-a237-963f25c00200

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerPullback
namespace GlobalTheory.PowerPullback
theorem _root_.solution {S S' : Scheme.{0}} {C : Over S} {C' : Over S'} {ψ : C'.left ⟶ C.left}
    {ψ₂ : (C' ⊗ C').left ⟶ (C ⊗ C).left} (hsq : IsSquare ψ ψ₂) {T : Over S} {T' : Over S'} (φ : T'.left ⟶ T.left)
    {x y : T ⟶ C} {x' y' : T' ⟶ C'} (hx : x'.left ≫ ψ = φ ≫ x.left) (hy : y'.left ≫ ψ = φ ≫ y.left) :
    (lift x' y').left ≫ ψ₂ = φ ≫ (lift x y).left := by
  obtain ⟨h1, h2⟩ := hsq
  have e1 : (lift x' y').left ≫ ψ₂ ≫ (fst C C).left = x'.left ≫ ψ := by
    rw [h1, ← Category.assoc, ← Over.comp_left, lift_fst]
  have e2 : (lift x' y').left ≫ ψ₂ ≫ (snd C C).left = y'.left ≫ ψ := by
    rw [h2, ← Category.assoc, ← Over.comp_left, lift_snd]
  have e3 : φ ≫ (lift x y).left ≫ (fst C C).left = φ ≫ x.left := by
    rw [← Over.comp_left, lift_fst]
  have e4 : φ ≫ (lift x y).left ≫ (snd C C).left = φ ≫ y.left := by
    rw [← Over.comp_left, lift_snd]
  apply Over.tensorObj_ext
  · rw [Category.assoc, Category.assoc]; exact e1.trans (hx.trans e3.symm)
  · rw [Category.assoc, Category.assoc]; exact e2.trans (hy.trans e4.symm)
end GlobalTheory.PowerPullback
