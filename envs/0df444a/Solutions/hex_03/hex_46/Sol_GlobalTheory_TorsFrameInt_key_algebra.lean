-- Prove2me | solution 1 for GlobalTheory.TorsFrameInt.key_algebra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T05:33:16.924723+00:00
-- url     : https://prove2.me/submissions/14ad24cb-cb2f-4003-974c-11be7eeb275d

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_5d.hex_4a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ToStkAInjective
import Definitions.hex_c8.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsMonHomOfMul
import Definitions.hex_ad.hex_c1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_GenMove
import Definitions.hex_02.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UnitThetaConstantsGenerateIntegralTorsionImports
import Definitions.hex_32.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_ExistsUniqueGeneratorExtendDiscreteValuationRing
import Definitions.hex_21.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsIntegralOfSmoothFieldOfConnectedSpace
import Definitions.hex_21.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemRangeCompIffOfIsClosedImmersion
import Definitions.hex_6e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_TorsionFramePowEqIntegralGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH
open Classical
open ReciprocityTheory.ChartRestriction.G.Out
attribute [local instance] Over.cartesianMonoidalCategory
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.TorsFrameInt
namespace GlobalTheory.TorsFrameInt
theorem _root_.solution {U : Type} [CommGroup U] (N : ℤ) (τ ax ae r l we wx m tx te c ρ : U)
    (h₁ : r * (we * m)⁻¹ = l) (h₂ : ae = r ^ N * r⁻¹) (h₃ : τ ^ N = ax * r)
    (h₄ : ax = wx ^ N * we ^ (-1 : ℤ) * tx) (h₅ : ae = we ^ N * we ^ (-1 : ℤ) * te) (h₆ : c * te = tx * ρ) :
    τ ^ N = (l * wx) ^ N * (m ^ N * c * ρ⁻¹) := by
  apply Additive.ofMul.injective
  replace h₁ := congrArg Additive.ofMul h₁
  replace h₂ := congrArg Additive.ofMul h₂
  replace h₃ := congrArg Additive.ofMul h₃
  replace h₄ := congrArg Additive.ofMul h₄
  replace h₅ := congrArg Additive.ofMul h₅
  replace h₆ := congrArg Additive.ofMul h₆
  simp only [ofMul_mul, ofMul_inv, ofMul_zpow] at h₁ h₂ h₃ h₄ h₅ h₆ ⊢
  linear_combination (norm := module) h₃ + h₄ - h₆ - h₅ + h₂ + N • h₁
end GlobalTheory.TorsFrameInt
