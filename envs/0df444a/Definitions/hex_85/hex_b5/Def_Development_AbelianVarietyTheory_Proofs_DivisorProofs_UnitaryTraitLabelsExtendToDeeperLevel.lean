-- Prove2me | Definitions.hex_85.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsExtendToDeeperLevel
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryTraitLabelsExtendToDeeperLevel
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:15:21.860306+00:00
-- url     : https://prove2.me/theorems/85b5abff-225f-5120-8605-6932a9390f8d
-- title:
--   Unitary Trait Labels Extend To Deeper Level
-- statement:
--   Definitions and structural lemmas for Unitary Trait Labels Extend To Deeper Level, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryTraitLabelsExtendToDeeperLevel.lean

import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
import Mathlib
import Definitions.hex_06.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_UniformisedModelTorsionLabelsExist
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_54.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UTorsClosed
import Definitions.hex_ee.hex_fd.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_DeltaIsGreatest
import Definitions.hex_12.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaTorsionPreimageUniformisedModel
import Definitions.hex_3c.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelPointRescaleSameTorsionPoint
import Definitions.hex_7f.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedModelTransportDeeperUnitarySetupStatement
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
open Classical
namespace GlobalTheory.UPoinc.ULift
end GlobalTheory.UPoinc.ULift


