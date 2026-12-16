-- Prove2me | Definitions.hex_ca.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitThetaConstantsTwoLevelsIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitThetaConstantsTwoLevelsIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T05:51:21.35663+00:00
-- url     : https://prove2.me/theorems/caf41379-c600-5ffb-853d-1b8cee960fdc
-- title:
--   Uniformised Trait Theta Constants Two Levels Integral
-- statement:
--   Definitions and structural lemmas for Uniformised Trait Theta Constants Two Levels Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedTraitThetaConstantsTwoLevelsIntegral.lean

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_7c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionNonzeroUniformisedModelDvrStatement
import Definitions.hex_75.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsIntegralUnitMemberUniformisedTraitStatement
import Definitions.hex_35.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaConstantsTwoLevelsMoveCartesian
import Definitions.hex_f5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantUniqueAndLinearInSection
import Definitions.hex_df.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisationGenericFibreCartesianToModelBundle
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex.OneGen
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SiegTh.CmpUnif
end GlobalTheory.SiegTh.CmpUnif
end


