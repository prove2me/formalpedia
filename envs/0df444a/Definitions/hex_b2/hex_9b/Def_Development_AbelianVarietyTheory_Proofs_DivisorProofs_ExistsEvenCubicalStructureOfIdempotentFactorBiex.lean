-- Prove2me | Definitions.hex_b2.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalStructureOfIdempotentFactorBiex
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalStructureOfIdempotentFactorBiex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T04:13:50.043045+00:00
-- url     : https://prove2.me/theorems/b29bea40-fce5-5466-a69c-9138676e49a7
-- title:
--   Exists Even Cubical Structure Of Idempotent Factor Biex
-- statement:
--   Definitions and structural lemmas for Exists Even Cubical Structure Of Idempotent Factor Biex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEvenCubicalStructureOfIdempotentFactorBiex.lean

import Mathlib
import Definitions.hex_d9.hex_08.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TateProductRigidificationTrivial
import Definitions.hex_09.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordConstruction_21e99bcdbc2b8b99
import Definitions.hex_3b.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissibleBaseOfCompleteDvr
import Definitions.hex_48.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FormalEnd
import Definitions.hex_7f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionSymmBundleExtensionOnFactorStatement
import Definitions.hex_75.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionIdempotentFactorTraitUnifStatement
import Definitions.hex_5a.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEvenCubicalStructureOfGenericPolarisationEStatement
import Definitions.hex_08.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveModel
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


