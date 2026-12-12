-- Prove2me | Definitions.hex_7b.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamRelationNaturalSmoothLiftMorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrystallineDeRhamRelationNaturalSmoothLiftMorphism
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:45:33.497506+00:00
-- url     : https://prove2.me/theorems/7b124604-2de9-51bd-bf62-4a3d6d1fcdec
-- title:
--   Crystalline De Rham Relation Natural Smooth Lift Morphism
-- statement:
--   Definitions and structural lemmas for Crystalline De Rham Relation Natural Smooth Lift Morphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CrystallineDeRhamRelationNaturalSmoothLiftMorphism.lean

import Mathlib
import Definitions.hex_bb.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivPowerCompatTwoFormDerivativeCompOneForm
import Definitions.hex_11.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedPre
import Definitions.hex_4a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyZeroOneInstances
import Definitions.hex_4a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JoinedMapsAgreeCohomologyTwoInstances
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNatTransLiftsOverAffinePairsStatement
import Definitions.hex_5b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCocyclesDegreeOneDifferCoboundaryStatement
import Definitions.hex_bd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatibleFormsCocyclesDegreeTwoDifferCoboundaryStatement
import Definitions.hex_42.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDegreeOneClassPullbackOfCoboundaryStatement
import Definitions.hex_9c.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamDegreeTwoClassPullbackOfCoboundaryStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry KaehlerDifferential DividedPowers ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.CxCoh GlobalTheory.PDA GlobalTheory.PDForm GlobalTheory.SmoothLift
namespace GlobalTheory.PDForm.LiftNat
end GlobalTheory.PDForm.LiftNat


