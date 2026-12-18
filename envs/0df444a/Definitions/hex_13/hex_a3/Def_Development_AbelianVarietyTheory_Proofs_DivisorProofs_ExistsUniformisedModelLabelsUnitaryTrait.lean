-- Prove2me | Definitions.hex_13.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedModelLabelsUnitaryTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedModelLabelsUnitaryTrait
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T01:39:57.82948+00:00
-- url     : https://prove2.me/theorems/13a3def1-06ed-536e-bb9f-0ffdaf389272
-- title:
--   Exists Uniformised Model Labels Unitary Trait
-- statement:
--   Definitions and structural lemmas for Exists Uniformised Model Labels Unitary Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedModelLabelsUnitaryTrait.lean

import Mathlib
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Definitions.hex_06.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelTorsionLabelsExist
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ab.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiValueFractionRingOfPsiCoord
import Definitions.hex_34.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitFiniteExtensionClassicalPointStatement
import Definitions.hex_35.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryTraitPullbackThetaSystemStatement
import Definitions.hex_2d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionLatticeMovesByRingActionCompleteDVRStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.UPoinc.UTraitLab
end GlobalTheory.UPoinc.UTraitLab
namespace GlobalTheory.UPoinc
end GlobalTheory.UPoinc


