-- Prove2me | Definitions.hex_83.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedIdentificationsGenericFibreAgreeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedIdentificationsGenericFibreAgreeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:56:18.934029+00:00
-- url     : https://prove2.me/theorems/83985fb3-f27f-5c36-a015-6f55a6d81e51
-- title:
--   Rigidified Identifications Generic Fibre Agree Statement
-- statement:
--   Definitions and structural lemmas for Rigidified Identifications Generic Fibre Agree Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidifiedIdentificationsGenericFibreAgreeStatement.lean

import Mathlib
import Definitions.hex_f2.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidifiedIdentificationsGenericFibreAgree
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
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


