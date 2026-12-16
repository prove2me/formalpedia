-- Prove2me | Definitions.hex_d9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemRechartAffineOpenAtClassicalTrait
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemRechartAffineOpenAtClassicalTrait
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:53:20.050544+00:00
-- url     : https://prove2.me/theorems/d92f997d-f29f-51f6-a273-80e23810855a
-- title:
--   Theta System Rechart Affine Open At Classical Trait
-- statement:
--   Definitions and structural lemmas for Theta System Rechart Affine Open At Classical Trait, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSystemRechartAffineOpenAtClassicalTrait.lean

import Mathlib
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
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
open GlobalTheory.Points
namespace GlobalTheory.Poinc
end GlobalTheory.Poinc


