-- Prove2me | Definitions.hex_28.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelBaseChangeStandardOpenAppInjective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjModelBaseChangeStandardOpenAppInjective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-11T18:23:29.081395+00:00
-- url     : https://prove2.me/theorems/2883eb34-adfb-57a8-9dd2-2a84fcc5b1b3
-- title:
--   Proj Model Base Change Standard Open App Injective
-- statement:
--   Definitions and structural lemmas for Proj Model Base Change Standard Open App Injective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ProjModelBaseChangeStandardOpenAppInjective.lean

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_89.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalFunctionAppOfPreservesGenericPointStatement
import Definitions.hex_25.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionsPreimageAffineBaseChangeEqSumProductsStatement
import Definitions.hex_8a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumTmulEqZeroOfFlatLinearlyDisjointSubringStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
namespace GlobalTheory.Desc.BaseInj
end GlobalTheory.Desc.BaseInj


