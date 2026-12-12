-- Prove2me | Definitions.hex_1e.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamil
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackThetaFamilyGaloisTwistFixesIntegralFamil
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T13:03:19.957789+00:00
-- url     : https://prove2.me/theorems/1e2cd6ca-2f88-5ef0-9c8d-88c18a5ed753
-- title:
--   Pullback Theta Family Galois Twist Fixes Integral Famil
-- statement:
--   Definitions and structural lemmas for Pullback Theta Family Galois Twist Fixes Integral Famil, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PullbackThetaFamilyGaloisTwistFixesIntegralFamil.lean

import Mathlib
import Definitions.hex_14.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenCastIsGen
import Definitions.hex_66.hex_cb.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_SectionScalarValuation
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
open GlobalTheory.Mum GlobalTheory.Mum.Conj
namespace GlobalTheory.Mum.Conj
open GlobalTheory.FieldBaseChange ReciprocityTheory.ChartRestriction.G.DVR
end GlobalTheory.Mum.Conj


