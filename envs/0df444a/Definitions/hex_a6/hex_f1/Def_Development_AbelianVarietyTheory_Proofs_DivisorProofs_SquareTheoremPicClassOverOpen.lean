-- Prove2me | Definitions.hex_a6.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTheoremPicClassOverOpen
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SquareTheoremPicClassOverOpen
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T22:56:30.553108+00:00
-- url     : https://prove2.me/theorems/a6f19de3-39cd-5cc8-8d9d-66e10c75b931
-- title:
--   Square Theorem Pic Class Over Open
-- statement:
--   Definitions and structural lemmas for Square Theorem Pic Class Over Open, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SquareTheoremPicClassOverOpen.lean

import Mathlib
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
namespace GlobalTheory.SquareOpen
end GlobalTheory.SquareOpen


