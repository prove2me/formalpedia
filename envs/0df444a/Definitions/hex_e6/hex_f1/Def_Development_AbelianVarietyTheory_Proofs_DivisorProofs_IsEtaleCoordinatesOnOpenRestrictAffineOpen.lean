-- Prove2me | Definitions.hex_e6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCoordinatesOnOpenRestrictAffineOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsEtaleCoordinatesOnOpenRestrictAffineOpen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T11:34:42.192751+00:00
-- url     : https://prove2.me/theorems/e6f14444-d4a2-51bc-a078-92aa33940310
-- title:
--   Is Etale Coordinates On Open Restrict Affine Open
-- statement:
--   Definitions and structural lemmas for Is Etale Coordinates On Open Restrict Affine Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsEtaleCoordinatesOnOpenRestrictAffineOpen.lean

import Mathlib
import Definitions.hex_b5.hex_76.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__KawamataViehweg_a8796e91b38fe205
import Definitions.hex_b8.hex_ba.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsLogCanonicalMultipleCanonical_ba147a4b1805030e
import Definitions.hex_e6.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAffineOpenPreimageOfIsPullback
import Definitions.hex_13.hex_7e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsEtCoord
import Definitions.hex_f6.hex_2d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameDiv
import Definitions.hex_ae.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnitMkOfFormallyUnramified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CechPic GlobalTheory.QCoh GlobalTheory.LogPair
open scoped TensorProduct
namespace GlobalTheory.LogPair
end GlobalTheory.LogPair


