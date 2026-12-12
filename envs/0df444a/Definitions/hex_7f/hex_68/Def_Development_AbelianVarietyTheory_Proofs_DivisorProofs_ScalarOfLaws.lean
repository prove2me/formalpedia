-- Prove2me | Definitions.hex_7f.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarOfLaws
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScalarOfLaws
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T10:33:43.457986+00:00
-- url     : https://prove2.me/theorems/7f681027-415b-5289-8bd6-01a41ad6cc6a
-- title:
--   Scalar Of Laws
-- statement:
--   Definitions and structural lemmas for Scalar Of Laws, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ScalarOfLaws.lean

import Mathlib
import Definitions.hex_ce.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EvenDefect
import Definitions.hex_a4.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RefinesPolarisedDataRescaleCoboundary
import Definitions.hex_c6.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IsScalarFormTraceForm
import Definitions.hex_8b.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_GtActIffEqGtSmul
import Definitions.hex_42.hex_07.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_NonemptyCubicalPull
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Theorems.hex_28.hex_78.Thm_GlobalTheory_TauTwist_unitAt_injective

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
noncomputable section
namespace GlobalTheory.RescaleForm
open GlobalTheory.TauTwist (unitAt unitAt_injective IsScalarForm)
end GlobalTheory.RescaleForm


