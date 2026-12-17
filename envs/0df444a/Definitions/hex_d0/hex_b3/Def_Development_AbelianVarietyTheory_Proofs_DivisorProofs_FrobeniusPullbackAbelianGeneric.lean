-- Prove2me | Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackAbelianGeneric
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPullbackAbelianGeneric
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T11:36:23.389571+00:00
-- url     : https://prove2.me/theorems/d0b3589e-a650-5443-bf9d-631f13e344fa
-- title:
--   Frobenius Pullback Abelian Generic
-- statement:
--   Definitions and structural lemmas for Frobenius Pullback Abelian Generic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusPullbackAbelianGeneric.lean

import Mathlib
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_69.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobPullHomExtAffine
import Definitions.hex_c1.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictsTo
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShortExactMapOfIso
import Definitions.hex_2a.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsKerTorusExtension
import Definitions.hex_81.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericExtendsOverOpenStatement
import Definitions.hex_03.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusFiniteIdentityPointsStatement
import Definitions.hex_8e.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusTwistSmoothCurveStatement
import Definitions.hex_81.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianGenericPullbackStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry GlobalTheory.TwoSeq GlobalTheory.AbDatum
attribute [local instance] Over.cartesianMonoidalCategory
open scoped CategoryTheory.Obj
namespace GlobalTheory.DieuCover
end GlobalTheory.DieuCover


