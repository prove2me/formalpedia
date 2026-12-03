-- Prove2me | Definitions.hex_07.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCompatibleFamilyToIntersectionsBijective
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictCompatibleFamilyToIntersectionsBijective
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T09:06:07.81816+00:00
-- url     : https://prove2.me/theorems/07ac4808-0c05-55df-a6e8-26e33d53a1ca
-- title:
--   Restrict Compatible Family To Intersections Bijective
-- statement:
--   Definitions and structural lemmas for Restrict Compatible Family To Intersections Bijective, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrictCompatibleFamilyToIntersectionsBijective.lean

import Mathlib
import Definitions.hex_d2.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_Divisors_AxesVanishingStructureSheafDegOne
import Definitions.hex_33.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_IsScalarTowerOfAlgebraMapEq
import Definitions.hex_d9.hex_02.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbelianHodgeDeRham_0e03413a4fcf6a02
import Definitions.hex_a6.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardNonempty
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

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
open GlobalTheory.CechPoset
set_option autoImplicit false
noncomputable section
open Opposite
namespace GlobalTheory.CechPoset
section Bij
variable {R : Type} [CommRing R] {X : Scheme.{0}}
variable {κ : Type} [LinearOrder κ]
end Bij
end GlobalTheory.CechPoset


