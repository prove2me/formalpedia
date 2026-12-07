-- Prove2me | Definitions.hex_38.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsoluteBoundComplex
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T16:01:07.354579+00:00
-- url     : https://prove2.me/theorems/38676888-0ff0-53ac-b1d4-09e650f630bc
-- title:
--   Absolute Bound Complex
-- statement:
--   Definitions and structural lemmas for Absolute Bound Complex, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/AbsoluteBoundComplex.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Definitions.hex_ef.hex_38.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminormStatement
import Definitions.hex_18.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SeminormCompUnitaryLeStatement
import Definitions.hex_07.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormWhittakerGL2LeIntegralStatement
import Definitions.hex_61.hex_43.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralDecayProductLeRatioPowStatement
import Definitions.hex_f6.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Gl2ComplexIwasawaDecompositionStatement
import Definitions.hex_dc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnitsStatement
import Definitions.hex_0c.hex_02.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableUnitNormPowDecayStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.GodementFE
namespace GlobalTheory.CompanionTheory.AbsoluteW2Bounds
end GlobalTheory.CompanionTheory.AbsoluteW2Bounds


