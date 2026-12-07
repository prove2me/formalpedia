-- Prove2me | Definitions.hex_45.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedNormalizationLambda
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedNormalizationLambda
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:08.034174+00:00
-- url     : https://prove2.me/theorems/45b4b746-e88c-5e6c-b231-c4de6eb105fa
-- title:
--   Unramified Normalization Lambda
-- statement:
--   Definitions and structural lemmas for Unramified Normalization Lambda, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnramifiedNormalizationLambda.lean

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_7a.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GluePlaces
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
namespace GlobalTheory.CompanionTheory.LamUnr
section
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
end
end GlobalTheory.CompanionTheory.LamUnr


