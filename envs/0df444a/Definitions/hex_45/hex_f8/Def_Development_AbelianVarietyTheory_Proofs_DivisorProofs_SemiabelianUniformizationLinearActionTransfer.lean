-- Prove2me | Definitions.hex_45.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianUniformizationLinearActionTransfer
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianUniformizationLinearActionTransfer
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T04:34:45.949785+00:00
-- url     : https://prove2.me/theorems/45f8c83b-36be-50f0-92de-9c4edcf0e7a2
-- title:
--   Semiabelian Uniformization Linear Action Transfer
-- statement:
--   Definitions and structural lemmas for Semiabelian Uniformization Linear Action Transfer, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SemiabelianUniformizationLinearActionTransfer.lean

import Mathlib
import Definitions.hex_bb.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FacAlg
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_42.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationCompleteLocalEvenOnTorusStatement
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinExtCubicalSymmetricEvenFactorStatement
import Definitions.hex_58.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SemiabelianUniformizationLinearActionDescentStatement
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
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
namespace GlobalTheory.Mum.FactorTrait
end GlobalTheory.Mum.FactorTrait


