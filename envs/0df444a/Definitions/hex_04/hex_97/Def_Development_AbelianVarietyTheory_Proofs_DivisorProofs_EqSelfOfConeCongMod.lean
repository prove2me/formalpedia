-- Prove2me | Definitions.hex_04.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfConeCongMod
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSelfOfConeCongMod
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-18T00:15:25.090511+00:00
-- url     : https://prove2.me/theorems/04979eb8-0880-5bfc-a243-5c5f59a8b52a
-- title:
--   Eq Self Of Cone Cong Mod
-- statement:
--   Definitions and structural lemmas for Eq Self Of Cone Cong Mod, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqSelfOfConeCongMod.lean

import Mathlib
import Definitions.hex_05.hex_42.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsPeriodGens
import Definitions.hex_ff.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothConeFaceOfInteriorCommonPoint
import Definitions.hex_be.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsometryEqReflOfCongrModGeThree
import Definitions.hex_99.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnimodMod
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


