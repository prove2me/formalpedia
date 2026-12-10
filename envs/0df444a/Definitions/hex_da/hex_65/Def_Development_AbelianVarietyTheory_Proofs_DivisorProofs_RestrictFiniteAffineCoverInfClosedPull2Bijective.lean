-- Prove2me | Definitions.hex_da.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictFiniteAffineCoverInfClosedPull2Bijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictFiniteAffineCoverInfClosedPull2Bijective
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-10T06:17:37.275486+00:00
-- url     : https://prove2.me/theorems/da65f7b1-e14c-5b72-8772-b42e556ecd3e
-- title:
--   Restrict Finite Affine Cover Inf Closed Pull2 Bijective
-- statement:
--   Definitions and structural lemmas for Restrict Finite Affine Cover Inf Closed Pull2 Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictFiniteAffineCoverInfClosedPull2Bijective.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a1.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperCohomologyRestrictAdjointBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry KaehlerDifferential MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.AbCoh
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
namespace GlobalTheory.AbCohCover
end GlobalTheory.AbCohCover


