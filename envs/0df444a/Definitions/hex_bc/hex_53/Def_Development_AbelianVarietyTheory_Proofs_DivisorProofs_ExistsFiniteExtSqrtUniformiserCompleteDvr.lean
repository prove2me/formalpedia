-- Prove2me | Definitions.hex_bc.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtSqrtUniformiserCompleteDvr
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtSqrtUniformiserCompleteDvr
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:50:18.956111+00:00
-- url     : https://prove2.me/theorems/bc53ef2d-1fc3-50d9-b121-1f5d3ef7b3c0
-- title:
--   Exists Finite Ext Sqrt Uniformiser Complete Dvr
-- statement:
--   Definitions and structural lemmas for Exists Finite Ext Sqrt Uniformiser Complete Dvr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteExtSqrtUniformiserCompleteDvr.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_b2.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralClosureCompleteNormalFiniteExtensi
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
namespace GlobalTheory.USep
end GlobalTheory.USep


