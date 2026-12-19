-- Prove2me | Definitions.hex_e5.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberOfUnitaryMonomialUniformisation
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaMemberOfUnitaryMonomialUniformisation
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-19T11:33:05.833123+00:00
-- url     : https://prove2.me/theorems/e5fdae92-af5c-5012-b195-8640a6c0162c
-- title:
--   Theta Member Of Unitary Monomial Uniformisation
-- statement:
--   Definitions and structural lemmas for Theta Member Of Unitary Monomial Uniformisation, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaMemberOfUnitaryMonomialUniformisation.lean

import Mathlib
import Definitions.hex_31.hex_3a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTraitsOnOfHasTraitsP
import Definitions.hex_8f.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SpecializesGenericImage
import Definitions.hex_d2.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaRingValuePointLiesOverUnitaryModuliStatement
import Definitions.hex_ab.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryUniformisationGenericFibreIsPullbackStatement
import Definitions.hex_9f.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateActionUniformisationCharactersStatement
import Definitions.hex_5b.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryUniformisationBaseChangeInjectiveStatement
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


