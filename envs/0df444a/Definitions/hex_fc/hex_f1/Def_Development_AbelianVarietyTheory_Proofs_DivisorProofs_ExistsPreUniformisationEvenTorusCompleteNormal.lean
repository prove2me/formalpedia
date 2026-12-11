-- Prove2me | Definitions.hex_fc.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreUniformisationEvenTorusCompleteNormal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPreUniformisationEvenTorusCompleteNormal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:34:12.300765+00:00
-- url     : https://prove2.me/theorems/fcf1071b-cfcc-5141-8b92-d2e3647a9dbb
-- title:
--   Exists Pre Uniformisation Even Torus Complete Normal
-- statement:
--   Definitions and structural lemmas for Exists Pre Uniformisation Even Torus Complete Normal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsPreUniformisationEvenTorusCompleteNormal.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_3f.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPreUOfFibres
import Definitions.hex_f9.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGenericSquare
import Definitions.hex_57.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyMumfordTorusQuotientTower
import Definitions.hex_bb.hex_48.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsSemiAbelianOfLevel
import Definitions.hex_77.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformizationLawsAndExpansionStatements
import Definitions.hex_83.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EgaHolds
import Definitions.hex_24.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_UniformisationCompleteDVR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.Mum.PreUnifEven
open GlobalTheory.UU GlobalTheory.LN
end GlobalTheory.Mum.PreUnifEven


