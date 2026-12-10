-- Prove2me | Definitions.hex_b0.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyOfDisjointOpenPieces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdditiveLineBundleFamilyOfDisjointOpenPieces
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:39:01.686169+00:00
-- url     : https://prove2.me/theorems/b0b73b51-a759-5ffd-9872-3aab5da0360f
-- title:
--   Additive Line Bundle Family Of Disjoint Open Pieces
-- statement:
--   Definitions and structural lemmas for Additive Line Bundle Family Of Disjoint Open Pieces, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdditiveLineBundleFamilyOfDisjointOpenPieces.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_13.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvcCompOfIso
import Definitions.hex_a5.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CechPicardEqZeroOfTrivialOnDisjointCoverStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual GlobalTheory.DualCon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.DualCon.ProdGlue
end GlobalTheory.DualCon.ProdGlue


