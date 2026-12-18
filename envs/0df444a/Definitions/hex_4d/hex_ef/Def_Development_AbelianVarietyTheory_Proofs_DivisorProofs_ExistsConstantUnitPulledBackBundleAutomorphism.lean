-- Prove2me | Definitions.hex_4d.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantUnitPulledBackBundleAutomorphism
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsConstantUnitPulledBackBundleAutomorphism
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-17T23:59:52.461118+00:00
-- url     : https://prove2.me/theorems/4def396f-9aee-5bc1-8bd5-945b3bb2f1f0
-- title:
--   Exists Constant Unit Pulled Back Bundle Automorphism
-- statement:
--   Definitions and structural lemmas for Exists Constant Unit Pulled Back Bundle Automorphism, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsConstantUnitPulledBackBundleAutomorphism.lean

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open TopologicalSpace
namespace GlobalTheory.PullAutConst
end GlobalTheory.PullAutConst


