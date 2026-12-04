-- Prove2me | Definitions.hex_de.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
-- name    : Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRealDimOneIsFractionRing
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-03T11:49:42.540614+00:00
-- url     : https://prove2.me/theorems/de40bc45-a46d-57ad-9c46-cfb97a35ed64
-- title:
--   Exists Real Dim One Is Fraction Ring
-- statement:
--   Definitions and structural lemmas for Exists Real Dim One Is Fraction Ring, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/ExistsRealDimOneIsFractionRing.lean

import Mathlib
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_17.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_RigGen
import Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_HypSEisensteinCurve
import Definitions.hex_33.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsThetaSystemOfPolarisedLevel
import Definitions.hex_39.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelHasConstantThetaPt
import Definitions.hex_54.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsLevelStructureOfWeilPairing
import Definitions.hex_f0.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTorsionGeneratorsRational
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
noncomputable section
namespace GlobalTheory.RealInhabitant
open TorsionGenerators NumberField
theorem powers_le (K : Type) [Field K] [NumberField K] : Submonoid.powers (3 : 𝓞 K) ≤ nonZeroDivisors (𝓞 K) :=
  powers_le_nonZeroDivisors_of_noZeroDivisors (by exact_mod_cast (by decide : (3 : ℕ) ≠ 0))
abbrev IntThird (K : Type) [Field K] [NumberField K] : Type :=
  Localization.subalgebra.ofField K (Submonoid.powers (3 : 𝓞 K)) (powers_le K)
end GlobalTheory.RealInhabitant
end


