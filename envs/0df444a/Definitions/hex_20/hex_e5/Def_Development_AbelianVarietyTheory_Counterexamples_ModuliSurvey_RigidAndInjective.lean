-- Prove2me | Definitions.hex_20.hex_e5.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
-- name    : Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_RigidAndInjective
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T21:45:24.152469+00:00
-- url     : https://prove2.me/theorems/20e5dfb6-d251-5a6a-a1c4-9fe11c32831c
-- title:
--   Rigid And Injective
-- statement:
--   Definitions and structural lemmas for Rigid And Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Counterexamples/ModuliSurvey/RigidAndInjective.lean

import Mathlib
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_d5.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenRelNeZero
import Definitions.hex_eb.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_BeTransSymmOfWitData
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsWitDataLevelAgree
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_b8.hex_62.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_QkToAkInjectiveClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.DataRigid
open GlobalTheory.MatchRigid
end GlobalTheory.DataRigid


