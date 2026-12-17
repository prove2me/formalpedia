-- Prove2me | Definitions.hex_d1.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFramesOnSmoothCurvesStatement
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFramesOnSmoothCurvesStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:18:18.00629+00:00
-- url     : https://prove2.me/theorems/d14050b1-b922-5910-bf88-bb01da78161d
-- title:
--   Triangular Frames On Smooth Curves Statement
-- statement:
--   Definitions and structural lemmas for Triangular Frames On Smooth Curves Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularFramesOnSmoothCurvesStatement.lean

import Mathlib
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularFramesOnSmoothCurves
import Definitions.hex_a4.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntEmbCoe
import Definitions.hex_25.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriFrames
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.VB GlobalTheory.LieVB GlobalTheory.CurveRootGeometry
open Formalism.BasicNotions Formalism.MainNotions GlobalTheory.Mean4 GlobalTheory.Mean4O
attribute [local instance] Over.cartesianMonoidalCategory


