-- Prove2me | Definitions.hex_a4.hex_dc.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
-- name    : Development_WeilBound_ThetaLifts_Reductions_WeilPairs_HermitianFormRealCoordinateMatrixHermitianDetNeZ
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T16:42:21.690128+00:00
-- url     : https://prove2.me/theorems/a4dcc580-0d74-5253-9aa3-9f22ef84443a
-- title:
--   Hermitian Form Real Coordinate Matrix Hermitian Det Ne Z
-- statement:
--   Definitions and structural lemmas for Hermitian Form Real Coordinate Matrix Hermitian Det Ne Z, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/Reductions/WeilPairs/HermitianFormRealCoordinateMatrixHermitianDetNeZ.lean

import Mathlib
import Definitions.hex_ee.hex_49.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_WeilPairData_ImportsBis
import Definitions.hex_0c.hex_d5.Def_Development_WeilBound_ThetaLifts_Reductions_WeilPairs_ContinuousTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix BoundedContinuousFunction ContDiff
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.IndefR.DatumF MeasureTheory Matrix GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.RealWeil GlobalTheory.RealWeilF
open Classical
open PositivityTheory.ThKW.RealC


