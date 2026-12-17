-- Prove2me | Definitions.hex_85.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateMulInvIsNonvanishingLocusSquare
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateMulInvIsNonvanishingLocusSquare
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:58:21.693738+00:00
-- url     : https://prove2.me/theorems/852ace20-f056-5894-914a-d271992323fe
-- title:
--   Translate Mul Inv Is Nonvanishing Locus Square
-- statement:
--   Definitions and structural lemmas for Translate Mul Inv Is Nonvanishing Locus Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TranslateMulInvIsNonvanishingLocusSquare.lean

import Mathlib
import Definitions.hex_ac.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonvanishingLocusPullbackAndVanishIntoLocusStatement
import Definitions.hex_44.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TheoremOfSquareCechPicardTranslatesStatement
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.EndOnTorsion
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.SquareLocus
end GlobalTheory.SquareLocus


