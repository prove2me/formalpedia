-- Prove2me | Definitions.hex_b6.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanOfUnitarySeparationStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanOfUnitarySeparationStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T05:51:22.693142+00:00
-- url     : https://prove2.me/theorems/b6343a14-d222-58b1-b6f3-54bf31b11125
-- title:
--   Rigid Boundary Charts For Fan Of Unitary Separation Statement
-- statement:
--   Definitions and structural lemmas for Rigid Boundary Charts For Fan Of Unitary Separation Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RigidBoundaryChartsForFanOfUnitarySeparationStatement.lean

import Mathlib
import Definitions.hex_c5.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigidBoundaryChartsForFanOfUnitarySeparation
import Definitions.hex_dc.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FromBaseAlt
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


