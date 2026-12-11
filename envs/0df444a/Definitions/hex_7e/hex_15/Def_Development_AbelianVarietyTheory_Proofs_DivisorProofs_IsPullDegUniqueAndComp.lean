-- Prove2me | Definitions.hex_7e.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullDegUniqueAndComp
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T17:32:14.873994+00:00
-- url     : https://prove2.me/theorems/7e15d992-d949-5b48-b45b-98980b4324a7
-- title:
--   Is Pull Deg Unique And Comp
-- statement:
--   Definitions and structural lemmas for Is Pull Deg Unique And Comp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsPullDegUniqueAndComp.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_91.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasSemiAbelianUniformisationOfFiniteExtTrans
import Definitions.hex_7b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullDegCancelTowerOfFields
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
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
namespace GlobalTheory.PullDegUniq
open GlobalTheory.ArcPull GlobalTheory.ArcQ
open GlobalTheory.PsiEvenPull (proj)
variable {R R' : Type} [CommRing R] [IsDomain R] [CommRing R'] [IsDomain R']
end GlobalTheory.PullDegUniq
namespace GlobalTheory.Mum
end GlobalTheory.Mum


