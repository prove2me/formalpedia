-- Prove2me | Definitions.hex_96.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPelUniformisationOfNormStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPelUniformisationOfNormStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T04:54:58.302277+00:00
-- url     : https://prove2.me/theorems/9624c369-a308-5085-a4b2-4c0106c79681
-- title:
--   Exists Semi Abelian Pel Uniformisation Of Norm Statement
-- statement:
--   Definitions and structural lemmas for Exists Semi Abelian Pel Uniformisation Of Norm Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsSemiAbelianPelUniformisationOfNormStatement.lean

import Mathlib
import Definitions.hex_87.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSemiAbelianPelUniformisationOfNorm
import Definitions.hex_65.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_USt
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
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory


