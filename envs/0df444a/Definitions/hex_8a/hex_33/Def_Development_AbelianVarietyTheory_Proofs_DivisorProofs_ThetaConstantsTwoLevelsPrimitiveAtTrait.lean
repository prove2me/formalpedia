-- Prove2me | Definitions.hex_8a.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTwoLevelsPrimitiveAtTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaConstantsTwoLevelsPrimitiveAtTrait
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:45:20.80372+00:00
-- url     : https://prove2.me/theorems/8a332c4a-7d24-5703-a70d-21fc35a02f41
-- title:
--   Theta Constants Two Levels Primitive At Trait
-- statement:
--   Definitions and structural lemmas for Theta Constants Two Levels Primitive At Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaConstantsTwoLevelsPrimitiveAtTrait.lean

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_35.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaConstantsTwoLevelsMoveCartesian
import Definitions.hex_a8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianModelFiniteExtCompleteDVR
import Definitions.hex_fd.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrSplitExt
import Definitions.hex_36.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_LineBundleSymmetryHypothesisBaseChange
import Definitions.hex_68.hex_65.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationExistenceAndTorsionStatements
import Definitions.hex_c5.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSplitSemiAbelianModelAfterExtensionStatement
import Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitThetaConstantsTwoLevelsIntegralStatement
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.SiegCmp
end GlobalTheory.SiegCmp
end


