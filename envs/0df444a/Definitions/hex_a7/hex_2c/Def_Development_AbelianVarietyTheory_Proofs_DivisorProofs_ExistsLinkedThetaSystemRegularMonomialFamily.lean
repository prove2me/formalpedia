-- Prove2me | Definitions.hex_a7.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinkedThetaSystemRegularMonomialFamily
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinkedThetaSystemRegularMonomialFamily
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-18T02:13:51.566761+00:00
-- url     : https://prove2.me/theorems/a72c14b4-b77b-5801-bb3a-7846f7a19570
-- title:
--   Exists Linked Theta System Regular Monomial Family
-- statement:
--   Definitions and structural lemmas for Exists Linked Theta System Regular Monomial Family, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLinkedThetaSystemRegularMonomialFamily.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_18.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLiftGenericFibre
import Definitions.hex_24.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteCoverLinkedThetaSystemsStatement
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc GlobalTheory.UPoinc GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.USep
namespace GlobalTheory.GSep
end GlobalTheory.GSep


