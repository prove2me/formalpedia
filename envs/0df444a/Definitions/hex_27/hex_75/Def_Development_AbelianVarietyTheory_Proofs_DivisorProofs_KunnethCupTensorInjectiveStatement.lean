-- Prove2me | Definitions.hex_27.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KunnethCupTensorInjectiveStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_KunnethCupTensorInjectiveStatement
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T08:25:32.10377+00:00
-- url     : https://prove2.me/theorems/27754d69-0cb1-5d4a-9d9b-9439f12dee63
-- title:
--   Kunneth Cup Tensor Injective Statement
-- statement:
--   Definitions and structural lemmas for Kunneth Cup Tensor Injective Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KunnethCupTensorInjectiveStatement.lean

import Mathlib
import Definitions.hex_11.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KunnethCupTensorInjective
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_c4.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsInKNeOne
import Definitions.hex_29.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_RelativeAmpleness_RelAmpleAndKTrivIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped TensorProduct CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.AbLaw GlobalTheory.CatCoh GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory


