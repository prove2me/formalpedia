-- Prove2me | Definitions.hex_89.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfAffineNonzeroLocusAbelianSchemeNoether
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelAmpleOfAffineNonzeroLocusAbelianSchemeNoether
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T01:19:48.752194+00:00
-- url     : https://prove2.me/theorems/893ddab4-d0eb-521e-9df4-41e78380c5f2
-- title:
--   Rel Ample Of Affine Nonzero Locus Abelian Scheme Noether
-- statement:
--   Definitions and structural lemmas for Rel Ample Of Affine Nonzero Locus Abelian Scheme Noether, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RelAmpleOfAffineNonzeroLocusAbelianSchemeNoether.lean

import Mathlib
import Definitions.hex_88.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SameIdIff
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_8e.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_EqOfAgreeOnTorsion
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_9d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BlowupDivisorTrivialOnFibers
import Definitions.hex_88.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteTranslatesCoverGeometricFibreStatement
import Definitions.hex_83.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAmpleLineBundlePullbackOfTranslatesStatement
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
namespace GlobalTheory.AffineLocusAmple
end GlobalTheory.AffineLocusAmple


