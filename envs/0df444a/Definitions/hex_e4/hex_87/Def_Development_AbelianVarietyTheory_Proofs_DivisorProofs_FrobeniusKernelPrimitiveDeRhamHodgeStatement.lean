-- Prove2me | Definitions.hex_e4.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelPrimitiveDeRhamHodgeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelPrimitiveDeRhamHodgeStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:14:15.760862+00:00
-- url     : https://prove2.me/theorems/e487f43f-17a3-52bb-8605-982c407a0da8
-- title:
--   Frobenius Kernel Primitive De Rham Hodge Statement
-- statement:
--   Definitions and structural lemmas for Frobenius Kernel Primitive De Rham Hodge Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrobeniusKernelPrimitiveDeRhamHodgeStatement.lean

import Mathlib
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusKernelPrimitiveDeRhamHodge
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_9e.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorsionTowersOfDivisibleGroup
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.AbDual
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


