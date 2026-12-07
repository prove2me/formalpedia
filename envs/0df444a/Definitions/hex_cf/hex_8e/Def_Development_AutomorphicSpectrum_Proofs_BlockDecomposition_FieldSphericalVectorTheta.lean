-- Prove2me | Definitions.hex_cf.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldSphericalVectorTheta
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:12:21.38848+00:00
-- url     : https://prove2.me/theorems/cf8ed43c-cd0d-54cb-9356-b9dd0a4dbdda
-- title:
--   Field Spherical Vector Theta
-- statement:
--   Definitions and structural lemmas for Field Spherical Vector Theta, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FieldSphericalVectorTheta.lean

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_39.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FieldInducedMaxCompactVector
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 Ad3.K.QuadraticBaseChangeGL3.Th ComplexConjugate
open GroundTheory.Automorphic.GodementSection (localChar)
open scoped NumberField.AdeleRing ValuativeRel
noncomputable section
namespace GlobalTheory.CompanionTheory.SphFUnr
end GlobalTheory.CompanionTheory.SphFUnr


