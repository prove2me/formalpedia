-- Prove2me | Definitions.hex_bb.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartThetaSystemUnitaryModelStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartThetaSystemUnitaryModelStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T11:26:26.86966+00:00
-- url     : https://prove2.me/theorems/bb03849b-453d-5fed-a7a7-07367abb5e6e
-- title:
--   Exists Affine Chart Theta System Unitary Model Statement
-- statement:
--   Definitions and structural lemmas for Exists Affine Chart Theta System Unitary Model Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAffineChartThetaSystemUnitaryModelStatement.lean

import Mathlib
import Definitions.hex_9f.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAffineChartThetaSystemUnitaryModel
import Definitions.hex_6f.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyUWit
import Definitions.hex_34.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LabRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZH GlobalTheory.Poinc
open scoped CategoryTheory.Obj
open GlobalTheory.UPoinc
attribute [local instance] Over.cartesianMonoidalCategory


