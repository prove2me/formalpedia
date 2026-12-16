-- Prove2me | Definitions.hex_ff.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitThetaConstantsTwoLevelsIntegralStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitThetaConstantsTwoLevelsIntegralStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T06:13:12.596182+00:00
-- url     : https://prove2.me/theorems/ff4da126-46ec-5a7e-9833-850c7b694135
-- title:
--   Uniformised Trait Theta Constants Two Levels Integral Statement
-- statement:
--   Definitions and structural lemmas for Uniformised Trait Theta Constants Two Levels Integral Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UniformisedTraitThetaConstantsTwoLevelsIntegralStatement.lean

import Mathlib
import Definitions.hex_ca.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisedTraitThetaConstantsTwoLevelsIntegral
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Ex.OneGen
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


