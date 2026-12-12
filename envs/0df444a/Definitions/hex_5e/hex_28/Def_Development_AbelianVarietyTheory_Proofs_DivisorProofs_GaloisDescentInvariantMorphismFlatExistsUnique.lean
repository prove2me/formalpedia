-- Prove2me | Definitions.hex_5e.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentInvariantMorphismFlatExistsUnique
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentInvariantMorphismFlatExistsUnique
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:13:46.509702+00:00
-- url     : https://prove2.me/theorems/5e28392a-d019-5fcf-9697-5d989906aaef
-- title:
--   Galois Descent Invariant Morphism Flat Exists Unique
-- statement:
--   Definitions and structural lemmas for Galois Descent Invariant Morphism Flat Exists Unique, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisDescentInvariantMorphismFlatExistsUnique.lean

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_43.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantFunctionsFlatBaseChangeStatement
import Definitions.hex_b3.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_IsIsoNormalizationPullbackOfToIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
namespace GlobalTheory.GalDescent
end GlobalTheory.GalDescent


