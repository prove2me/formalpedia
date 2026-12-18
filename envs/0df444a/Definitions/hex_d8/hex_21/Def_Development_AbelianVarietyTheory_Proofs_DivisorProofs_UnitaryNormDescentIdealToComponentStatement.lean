-- Prove2me | Definitions.hex_d8.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryNormDescentIdealToComponentStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryNormDescentIdealToComponentStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T01:10:24.413486+00:00
-- url     : https://prove2.me/theorems/d821fa90-5b0e-531a-b298-338de6912661
-- title:
--   Unitary Norm Descent Ideal To Component Statement
-- statement:
--   Definitions and structural lemmas for Unitary Norm Descent Ideal To Component Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryNormDescentIdealToComponentStatement.lean

import Mathlib
import Definitions.hex_a8.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryNormDescentIdealToComponent
import Definitions.hex_91.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UValThruTopOfDisjoint
import Definitions.hex_ab.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferModels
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
open GlobalTheory
open Classical


