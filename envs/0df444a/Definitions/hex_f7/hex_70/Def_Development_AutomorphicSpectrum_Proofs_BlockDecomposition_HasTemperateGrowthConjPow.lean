-- Prove2me | Definitions.hex_f7.hex_70.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasTemperateGrowthConjPow
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:18.443305+00:00
-- url     : https://prove2.me/theorems/f7700bc0-e4f7-5615-9e3f-9bf11538856a
-- title:
--   Has Temperate Growth Conj Pow
-- statement:
--   Definitions and structural lemmas for Has Temperate Growth Conj Pow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HasTemperateGrowthConjPow.lean

import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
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
namespace GlobalTheory.CompanionTheory.PhiInfIso
noncomputable def gauss2 : SchwartzMap ℂ ℂ :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    (LinearEquiv.smulOfNeZero ℝ ℂ (Real.sqrt 2)
      (Real.sqrt_ne_zero'.mpr (by norm_num))).toContinuousLinearEquiv
    (gaussianSchwartz ℂ)
end GlobalTheory.CompanionTheory.PhiInfIso


