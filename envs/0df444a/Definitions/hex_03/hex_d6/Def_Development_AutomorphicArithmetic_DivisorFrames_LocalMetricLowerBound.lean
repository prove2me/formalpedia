-- Prove2me | Definitions.hex_03.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_LocalMetricLowerBound
-- name    : Development_AutomorphicArithmetic_DivisorFrames_LocalMetricLowerBound
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-17T08:00:03.459794+00:00
-- url     : https://prove2.me/theorems/03d6f773-2485-5baa-ba29-28d5bc000cba
-- title:
--   Local Metric Lower Bound
-- statement:
--   Definitions and structural lemmas for Local Metric Lower Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/LocalMetricLowerBound.lean

import Mathlib
import Definitions.hex_0f.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHolAdapted
import Definitions.hex_c3.hex_39.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PosDefUniformBoundsNearPointStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.LieHt GlobalTheory.HeightParts
open CategoryTheory AlgebraicGeometry GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo
open GlobalTheory.MatDeriv GlobalTheory.GradedNorm Matrix
open scoped ComplexOrder
open GlobalTheory.ShFam.Hor GlobalTheory.HermFrame GlobalTheory.Toroidal


