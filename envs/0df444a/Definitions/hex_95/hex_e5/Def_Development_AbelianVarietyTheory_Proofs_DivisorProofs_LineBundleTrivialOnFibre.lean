-- Prove2me | Definitions.hex_95.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOnFibre
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineBundleTrivialOnFibre
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T17:06:56.738147+00:00
-- url     : https://prove2.me/theorems/95e5bd62-4cd4-56c6-a7ef-e44952c461d7
-- title:
--   Line Bundle Trivial On Fibre
-- statement:
--   Definitions and structural lemmas for Line Bundle Trivial On Fibre, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LineBundleTrivialOnFibre.lean

import Mathlib
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_67.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Clauses
import Definitions.hex_b7.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_KernelTrivialOfEveryPointCovered
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.KTrivJacobson
end GlobalTheory.KTrivJacobson


