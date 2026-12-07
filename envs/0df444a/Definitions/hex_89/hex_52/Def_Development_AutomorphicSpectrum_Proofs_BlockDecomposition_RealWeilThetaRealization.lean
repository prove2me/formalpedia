-- Prove2me | Definitions.hex_89.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealWeilThetaRealization
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:51:37.592865+00:00
-- url     : https://prove2.me/theorems/89522f1e-a892-5b29-a0c1-e32d99378dc8
-- title:
--   Real Weil Theta Realization
-- statement:
--   Definitions and structural lemmas for Real Weil Theta Realization, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/RealWeilThetaRealization.lean

import Mathlib
import Definitions.hex_7b.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_KFiniteThetaLifts_PureThetaTransfer_REALTH
import Definitions.hex_70.hex_c8.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ImportsSideMore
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
namespace GlobalTheory.CompanionTheory.RealTh
def gE (A B u : ℂ) : ℂ := Complex.exp (-A * (u * conj u) + B * (u + conj u))
def gJ (A : ℂ) (β : ℝ) (m : ℕ) : ℂ := ∫ u : ℂ, conj u ^ m * gE A (Complex.I * β) u
def gA (c d r : ℝ) : ℂ := 2 * Real.pi * ((r : ℂ) ^ 2 - Complex.I * (d : ℂ) / (c : ℂ))
end GlobalTheory.CompanionTheory.RealTh


