-- Prove2me | Definitions.hex_71.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFormBundleMatricesAdjointStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFormBundleMatricesAdjointStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T07:29:05.516382+00:00
-- url     : https://prove2.me/theorems/712925d7-c697-5534-9983-6f3b9bfe675a
-- title:
--   Eighth Power Form Bundle Matrices Adjoint Statement
-- statement:
--   Definitions and structural lemmas for Eighth Power Form Bundle Matrices Adjoint Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EighthPowerFormBundleMatricesAdjointStatement.lean

import Mathlib
import Definitions.hex_1b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EighthPowerFormBundleMatricesAdjoint
import Definitions.hex_cc.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TorMatch
import Definitions.hex_08.hex_aa.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_SeriesFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH
open scoped CategoryTheory.Obj
open GlobalTheory.Poinc GlobalTheory.Poinc.Eq8 Formalism.L2.Pj
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
open Classical


