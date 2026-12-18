-- Prove2me | Definitions.hex_0e.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupAbelianWhereTrivialisationsUnits
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedGroupAbelianWhereTrivialisationsUnits
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T21:16:46.633399+00:00
-- url     : https://prove2.me/theorems/0e8a3c7c-e5ae-56f2-a5ac-9f5a4114546d
-- title:
--   Uniformised Group Abelian Where Trivialisations Units
-- statement:
--   Definitions and structural lemmas for Uniformised Group Abelian Where Trivialisations Units, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedGroupAbelianWhereTrivialisationsUnits.lean

import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniformisationCompleteLocalDomainPrime
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_0e.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionFixedUnramifiedCompleteTraitStatement
import Definitions.hex_97.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedPointMemAbelianLocusOfFixedTorsionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
namespace GlobalTheory.Mum.PsiUnitAb
end GlobalTheory.Mum.PsiUnitAb


