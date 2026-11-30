-- Prove2me | Definitions.hex_2c.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEqStatement
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEqStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T14:22:27.376048+00:00
-- url     : https://prove2.me/theorems/2ce6cf8a-5ee8-5fbb-9c3c-21af3f6be7f4
-- title:
--   Tangent Vector Pow Scale Inv Eq Statement
-- statement:
--   Definitions and structural lemmas for Tangent Vector Pow Scale Inv Eq Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/TangentVectorPowScaleInvEqStatement.lean

import Mathlib
import Definitions.hex_86.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TangentVectorPowScaleInvEq
import Definitions.hex_d3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TopLeWchartNsmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames CategoryTheory.MonObj GlobalTheory.AbelianLetters
open scoped LaurentSeries


