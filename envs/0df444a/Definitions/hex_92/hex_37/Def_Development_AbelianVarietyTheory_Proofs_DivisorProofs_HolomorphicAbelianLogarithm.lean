-- Prove2me | Definitions.hex_92.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T05:05:40.997278+00:00
-- url     : https://prove2.me/theorems/9237f243-a464-5dfa-8da5-602169df969e
-- title:
--   Holomorphic Abelian Logarithm
-- statement:
--   Definitions and structural lemmas for Holomorphic Abelian Logarithm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicAbelianLogarithm.lean

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_c2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TorsionEqAndWeilIsOfIsHolTo
import Definitions.hex_f4.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicSectionContinuousLimitStatement
import Definitions.hex_36.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductAbelianContinuousCoordsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory CartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB
open scoped ContDiff
open scoped CategoryTheory.Obj MonObj
namespace GlobalTheory.RiemannConst
end GlobalTheory.RiemannConst


