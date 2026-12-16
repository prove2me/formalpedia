-- Prove2me | Definitions.hex_9f.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupRescaleIntoLocalRingClassicalTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSetupRescaleIntoLocalRingClassicalTrait
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:54:29.90485+00:00
-- url     : https://prove2.me/theorems/9fe09bfc-eb3e-5eb6-878f-bc6389b02c17
-- title:
--   Theta Setup Rescale Into Local Ring Classical Trait
-- statement:
--   Definitions and structural lemmas for Theta Setup Rescale Into Local Ring Classical Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSetupRescaleIntoLocalRingClassicalTrait.lean

import Mathlib
import Definitions.hex_fa.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaSystemMovedToAffineOpenStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.Poinc.GLiftRechart
end GlobalTheory.Poinc.GLiftRechart


