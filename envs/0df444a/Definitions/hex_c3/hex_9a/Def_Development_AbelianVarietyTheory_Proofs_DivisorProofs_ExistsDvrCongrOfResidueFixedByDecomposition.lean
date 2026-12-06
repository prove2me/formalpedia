-- Prove2me | Definitions.hex_c3.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCongrOfResidueFixedByDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDvrCongrOfResidueFixedByDecomposition
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T20:13:49.912324+00:00
-- url     : https://prove2.me/theorems/c39a4b00-9220-5592-a8a0-e52793c84955
-- title:
--   Exists Dvr Congr Of Residue Fixed By Decomposition
-- statement:
--   Definitions and structural lemmas for Exists Dvr Congr Of Residue Fixed By Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsDvrCongrOfResidueFixedByDecomposition.lean

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_a8.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralQuotientOfValuationSubringAboveDvrStatement
import Definitions.hex_63.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResidueNormalOfProfiniteInvariantsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.ResidueFixed
end GlobalTheory.ResidueFixed


