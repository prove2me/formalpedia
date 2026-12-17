-- Prove2me | Definitions.hex_f4.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubleSpaceOfGenericFunctionFieldPair
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDoubleSpaceOfGenericFunctionFieldPair
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T10:35:50.549185+00:00
-- url     : https://prove2.me/theorems/f4106210-9d0a-5ecf-acf4-326f6003454c
-- title:
--   Exists Double Space Of Generic Function Field Pair
-- statement:
--   Definitions and structural lemmas for Exists Double Space Of Generic Function Field Pair, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDoubleSpaceOfGenericFunctionFieldPair.lean

import Mathlib
import Definitions.hex_73.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDominantOfSection
import Definitions.hex_9f.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsReducedClosurePointFibreSquareStatement
import Definitions.hex_c3.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoubleSpaceOfClosedImmersionContainsDiagonalStatement
import Definitions.hex_f9.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericPairSpecializesDiagonalGenericPointStatement
import Definitions.hex_2e.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFunctionFieldMapDoubleSpaceGenericPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.ZH GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric GlobalTheory.FlagPush
open Classical
namespace GlobalTheory.FlagPush
end GlobalTheory.FlagPush


