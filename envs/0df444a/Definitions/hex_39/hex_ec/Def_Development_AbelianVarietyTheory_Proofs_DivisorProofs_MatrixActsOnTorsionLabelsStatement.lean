-- Prove2me | Definitions.hex_39.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActsOnTorsionLabelsStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActsOnTorsionLabelsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T02:26:09.982086+00:00
-- url     : https://prove2.me/theorems/39ec4013-7d0d-5464-bc59-2a1a00f4c99b
-- title:
--   Matrix Acts On Torsion Labels Statement
-- statement:
--   Definitions and structural lemmas for Matrix Acts On Torsion Labels Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatrixActsOnTorsionLabelsStatement.lean

import Mathlib
import Definitions.hex_b6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatrixActsOnTorsionLabels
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


