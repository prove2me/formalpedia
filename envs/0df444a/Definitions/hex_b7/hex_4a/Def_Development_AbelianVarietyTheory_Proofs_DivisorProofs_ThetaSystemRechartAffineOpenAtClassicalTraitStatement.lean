-- Prove2me | Definitions.hex_b7.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemRechartAffineOpenAtClassicalTraitStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemRechartAffineOpenAtClassicalTraitStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T07:50:31.410009+00:00
-- url     : https://prove2.me/theorems/b74a0d81-2287-5cb1-a329-6fdff5b94bab
-- title:
--   Theta System Rechart Affine Open At Classical Trait Statement
-- statement:
--   Definitions and structural lemmas for Theta System Rechart Affine Open At Classical Trait Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaSystemRechartAffineOpenAtClassicalTraitStatement.lean

import Mathlib
import Definitions.hex_d9.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSystemRechartAffineOpenAtClassicalTrait
import Definitions.hex_b6.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LabRange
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


