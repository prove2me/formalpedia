-- Prove2me | Definitions.hex_d4.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRingValuePointLiesOverUnitaryModuli
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRingValuePointLiesOverUnitaryModuli
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-19T11:29:40.035172+00:00
-- url     : https://prove2.me/theorems/d471f118-5063-576d-871e-5a9bcae1cd1a
-- title:
--   Theta Ring Value Point Lies Over Unitary Moduli
-- statement:
--   Definitions and structural lemmas for Theta Ring Value Point Lies Over Unitary Moduli, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaRingValuePointLiesOverUnitaryModuli.lean

import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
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
noncomputable section
namespace GlobalTheory.GSep
end GlobalTheory.GSep


