-- Prove2me | Definitions.hex_7d.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallApplyHodgePrimitiveEqZeroStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallApplyHodgePrimitiveEqZeroStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:23:07.175196+00:00
-- url     : https://prove2.me/theorems/7d44dab4-57a9-5c60-972e-173a445fd3ad
-- title:
--   Eq Zero Of Forall Apply Hodge Primitive Eq Zero Statement
-- statement:
--   Definitions and structural lemmas for Eq Zero Of Forall Apply Hodge Primitive Eq Zero Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfForallApplyHodgePrimitiveEqZeroStatement.lean

import Mathlib
import Definitions.hex_d3.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfForallApplyHodgePrimitiveEqZero
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDatNeZero
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTorsCharZero
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_6c.hex_22.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrysToDRBijective_ca93d872d6a16924
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct WithConv
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap epsR IsTangent IsGrpPullback)
open ReciprocityTheory.ChartRestriction.G.Semi (IsAbelianScheme LB RigLB CubicalStr Theta thφ thε thK x3)
open GlobalTheory GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PtExt
attribute [local instance] Over.cartesianMonoidalCategory


