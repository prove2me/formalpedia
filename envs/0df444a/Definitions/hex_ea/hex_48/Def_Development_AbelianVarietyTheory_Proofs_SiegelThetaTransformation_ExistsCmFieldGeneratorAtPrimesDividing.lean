-- Prove2me | Definitions.hex_ea.hex_48.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCmFieldGeneratorAtPrimesDividing
-- name    : Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCmFieldGeneratorAtPrimesDividing
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:22:15.483057+00:00
-- url     : https://prove2.me/theorems/ea48b261-2462-571d-bd73-6821f9f156c0
-- title:
--   Exists Cm Field Generator At Primes Dividing
-- statement:
--   Definitions and structural lemmas for Exists Cm Field Generator At Primes Dividing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsCmFieldGeneratorAtPrimesDividing.lean

import Mathlib
import Definitions.hex_9a.hex_38.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsStabForm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
namespace GlobalTheory.Dict
end GlobalTheory.Dict


