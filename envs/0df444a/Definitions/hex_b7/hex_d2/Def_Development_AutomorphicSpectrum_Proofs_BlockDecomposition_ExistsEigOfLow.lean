-- Prove2me | Definitions.hex_b7.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigOfLow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsEigOfLow
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-04T20:18:15.046567+00:00
-- url     : https://prove2.me/theorems/b7d2b603-a788-51fc-b196-8a6bffbc8423
-- title:
--   Exists Eig Of Low
-- statement:
--   Definitions and structural lemmas for Exists Eig Of Low, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsEigOfLow.lean

import Mathlib
import Definitions.hex_7d.hex_83.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_SchurEigenProjections_EigA
import Definitions.hex_ee.hex_da.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulInner
import Definitions.hex_eb.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientOrthogonalityRelationStatement
import Definitions.hex_5c.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeMatrixCoefficientNormStatement
import Definitions.hex_bc.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalDegreeSchurOrthogonalityStatement
import Definitions.hex_3f.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatrixCoefficientIntertwinerAdjointStatement
import Definitions.hex_6b.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CyclicVectorIntertwinerDeterminedStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.CompanionTheory.UnitaryFramesMetricPeriods PositivityTheory.RgHe.A
open scoped InnerProductSpace ComplexConjugate
namespace GlobalTheory.CompanionTheory.RgHeA
end GlobalTheory.CompanionTheory.RgHeA


