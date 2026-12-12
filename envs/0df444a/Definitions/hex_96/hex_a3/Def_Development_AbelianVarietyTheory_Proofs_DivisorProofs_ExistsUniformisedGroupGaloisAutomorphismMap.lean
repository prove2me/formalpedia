-- Prove2me | Definitions.hex_96.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupGaloisAutomorphismMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisedGroupGaloisAutomorphismMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:39:28.763484+00:00
-- url     : https://prove2.me/theorems/96a3b779-b3b5-5981-9b0d-ce1fc3a5ed64
-- title:
--   Exists Uniformised Group Galois Automorphism Map
-- statement:
--   Definitions and structural lemmas for Exists Uniformised Group Galois Automorphism Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniformisedGroupGaloisAutomorphismMap.lean

import Definitions.hex_ac.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GalMap
import Definitions.hex_8c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationDeterminedByDegenerationDataNormalStatement
import Definitions.hex_8e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSelfPullbackDegenerationDataRingAutOverStatement
import Definitions.hex_73.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniformisationPullbackToPullDegStatement
import Definitions.hex_b7.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPullDegIdentitySelfAdmissibleStatement
import Definitions.hex_29.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackUniformisationCompIdPullbackStatement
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
namespace GlobalTheory.Mum
end GlobalTheory.Mum


