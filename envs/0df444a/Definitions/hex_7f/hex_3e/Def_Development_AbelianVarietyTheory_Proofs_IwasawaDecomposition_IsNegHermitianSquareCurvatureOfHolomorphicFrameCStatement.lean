-- Prove2me | Definitions.hex_7f.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureOfHolomorphicFrameCStatement
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureOfHolomorphicFrameCStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T18:55:45.141545+00:00
-- url     : https://prove2.me/theorems/7f3edf24-b874-5591-905e-aa56cf72865c
-- title:
--   Is Neg Hermitian Square Curvature Of Holomorphic Frame CStatement
-- statement:
--   Definitions and structural lemmas for Is Neg Hermitian Square Curvature Of Holomorphic Frame CStatement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsNegHermitianSquareCurvatureOfHolomorphicFrameCStatement.lean

import Mathlib
import Definitions.hex_6b.hex_db.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegHermitianSquareCurvatureOfHolomorphicFrameC
import Mathlib
import Definitions.hex_8c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsNegSqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MvPolynomial GlobalTheory.GoodMetric GlobalTheory.HermFrame GlobalTheory.PointFormSign
open ReciprocityTheory.L2DbarEstimates (V)
open scoped ComplexOrder Topology


