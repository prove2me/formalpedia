-- Prove2me | Definitions.hex_b2.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedUnramifiedHypothesis
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormalizedUnramifiedHypothesis
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:52:04.791939+00:00
-- url     : https://prove2.me/theorems/b2113d71-71c5-53ad-8ca2-f96b285238d2
-- title:
--   Normalized Unramified Hypothesis
-- statement:
--   Definitions and structural lemmas for Normalized Unramified Hypothesis, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/NormalizedUnramifiedHypothesis.lean

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_77.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilModulusHypothesis
import Definitions.hex_4a.hex_38.Def_GroundTheory_LocalFields_UnramifiedNormSurj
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
namespace GlobalTheory.CompanionTheory.UnitNormUnr
end GlobalTheory.CompanionTheory.UnitNormUnr


