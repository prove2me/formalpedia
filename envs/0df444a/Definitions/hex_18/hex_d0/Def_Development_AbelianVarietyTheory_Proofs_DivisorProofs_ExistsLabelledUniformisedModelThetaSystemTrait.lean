-- Prove2me | Definitions.hex_18.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelledUniformisedModelThetaSystemTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLabelledUniformisedModelThetaSystemTrait
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T00:47:16.686147+00:00
-- url     : https://prove2.me/theorems/18d0b471-98d8-5508-81c1-e8eeeab7e7bf
-- title:
--   Exists Labelled Uniformised Model Theta System Trait
-- statement:
--   Definitions and structural lemmas for Exists Labelled Uniformised Model Theta System Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLabelledUniformisedModelThetaSystemTrait.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
import Definitions.hex_28.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerTraitUniformisationLatticePowEightStatement
import Definitions.hex_06.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelTorsionLabelsExist
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ea.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadNonnegOfInt
import Definitions.hex_1f.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IdlAlongNeTopOfValOn
import Definitions.hex_1d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTraitFiniteExtensionClassicalPointFactorsStatement
import Definitions.hex_64.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullbackEighthPowerEndomorphismsFieldPointStatement
import Definitions.hex_8d.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiValueFractionRingOfPsiCoordStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


