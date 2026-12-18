-- Prove2me | Definitions.hex_4c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifiedOnOpenOfSpecialisesToClassified
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClassifiedOnOpenOfSpecialisesToClassified
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-18T02:56:39.427341+00:00
-- url     : https://prove2.me/theorems/4c1c0c21-cf46-518f-a32a-e23bb925e397
-- title:
--   Classified On Open Of Specialises To Classified
-- statement:
--   Definitions and structural lemmas for Classified On Open Of Specialises To Classified, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ClassifiedOnOpenOfSpecialisesToClassified.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_a1.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PsiUnitOnBasicOpenOfComesFromBaseStatement
import Definitions.hex_95.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTripleMapOfSameUniformisedCoordsStatement
import Definitions.hex_5a.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRelAmpleKTrivOfTrivialisationsGenerateStatement
import Definitions.hex_bf.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryModuliObjectSpreadNormalDomainStatement
import Definitions.hex_9c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericFibreTorsionRationalOfBaseStatement
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
import Definitions.hex_77.hex_37.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LevelQuotientRepresentsReduced
import Definitions.hex_88.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsRatAwayIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
namespace GlobalTheory.ClsOpen
end GlobalTheory.ClsOpen


