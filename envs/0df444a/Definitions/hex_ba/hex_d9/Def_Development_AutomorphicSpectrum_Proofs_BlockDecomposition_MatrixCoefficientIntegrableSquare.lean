-- Prove2me | Definitions.hex_ba.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquare
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntegrableSquare
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-04T12:33:16.811502+00:00
-- url     : https://prove2.me/theorems/bad9aeb6-82f4-5c6d-9102-84b7384dc811
-- title:
--   Matrix Coefficient Integrable Square
-- statement:
--   Definitions and structural lemmas for Matrix Coefficient Integrable Square, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatrixCoefficientIntegrableSquare.lean

import Mathlib
import Definitions.hex_f0.hex_82.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_IsNormEmbId
import Definitions.hex_9a.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormSqIntegralSmulLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods Filter Topology
open scoped InnerProductSpace
namespace GlobalTheory.CompanionTheory.GodementCoeff
variable {Γ : Type} [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [LocallyCompactSpace Γ]
  [SecondCountableTopology Γ] [MeasurableSpace Γ] [BorelSpace Γ] (ν : Measure Γ) [ν.IsHaarMeasure]
  [ν.IsMulRightInvariant] {B : Type} [NormedAddCommGroup B] [InnerProductSpace ℂ B] [CompleteSpace B]
end GlobalTheory.CompanionTheory.GodementCoeff
end


