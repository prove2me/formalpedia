-- Prove2me | Definitions.hex_f1.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionAdditionTwoPointFunctionStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionAdditionTwoPointFunctionStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-11T05:51:06.362839+00:00
-- url     : https://prove2.me/theorems/f1c479f5-42d1-5a62-b8f8-d04d5a8baebf
-- title:
--   Exists Section Addition Two Point Function Statement
-- statement:
--   Definitions and structural lemmas for Exists Section Addition Two Point Function Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSectionAdditionTwoPointFunctionStatement.lean

import Mathlib
import Definitions.hex_82.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSectionAdditionTwoPointFunction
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


