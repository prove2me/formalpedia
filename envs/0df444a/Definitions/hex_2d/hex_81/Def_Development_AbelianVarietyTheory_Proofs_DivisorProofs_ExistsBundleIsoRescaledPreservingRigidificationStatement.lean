-- Prove2me | Definitions.hex_2d.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleIsoRescaledPreservingRigidificationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleIsoRescaledPreservingRigidificationStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:03:47.750831+00:00
-- url     : https://prove2.me/theorems/2d815a7b-01b2-56f2-a829-350da0d7a540
-- title:
--   Exists Bundle Iso Rescaled Preserving Rigidification Statement
-- statement:
--   Definitions and structural lemmas for Exists Bundle Iso Rescaled Preserving Rigidification Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsBundleIsoRescaledPreservingRigidificationStatement.lean

import Mathlib
import Definitions.hex_de.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBundleIsoRescaledPreservingRigidification
import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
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


