-- Prove2me | Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientOfGaloisStableFiniteSubgroup
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientOfGaloisStableFiniteSubgroup
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T20:48:55.447894+00:00
-- url     : https://prove2.me/theorems/2290a1c0-4463-5105-8782-8ae2eb03226d
-- title:
--   Exists Quotient Of Galois Stable Finite Subgroup
-- statement:
--   Definitions and structural lemmas for Exists Quotient Of Galois Stable Finite Subgroup, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsQuotientOfGaloisStableFiniteSubgroup.lean

import Mathlib
import Definitions.hex_10.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsDimEqOne
import Definitions.hex_02.hex_27.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsReducedAlgebraOfSmoothOfIsNoetherianRing
import Definitions.hex_4e.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsogenyDegreeEqCardKernelOfKilledByInvertible
import Definitions.hex_7e.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorThroughIsogenyOfKillsKernel
import Definitions.hex_b4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsQuotientAbelianVarietyByFiniteSubgroupStatement
import Definitions.hex_bc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteEtaleSubgroupSchemeOfGaloisStablePoiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.HTLat GlobalTheory.Published.AbVarRed GlobalTheory.CechPic GlobalTheory.AV GlobalTheory.AV.AbVar
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.AV.Quot
end GlobalTheory.AV.Quot
namespace GlobalTheory.AV.AbVar
end GlobalTheory.AV.AbVar


