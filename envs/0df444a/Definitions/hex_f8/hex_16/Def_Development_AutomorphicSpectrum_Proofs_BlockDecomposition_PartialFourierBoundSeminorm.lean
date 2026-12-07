-- Prove2me | Definitions.hex_f8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PartialFourierBoundSeminorm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:07:11.617018+00:00
-- url     : https://prove2.me/theorems/f816cf09-04c9-51b7-b59c-c833060939de
-- title:
--   Partial Fourier Bound Seminorm
-- statement:
--   Definitions and structural lemmas for Partial Fourier Bound Seminorm, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PartialFourierBoundSeminorm.lean

import Mathlib
import Definitions.hex_5c.hex_cc.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_ComplexMatrixMajorantIntegrable
import Definitions.hex_77.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableMulCIff
import Theorems.hex_6d.hex_78.Thm_GroundTheory_LocalField_IsUnramified_sup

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
namespace GlobalTheory.CompanionTheory.GodementFE.Unif
abbrev Sp := SchwartzMap (Fin 2 → ℂ) ℂ
def P6 : Seminorm ℝ Sp :=
  (Finset.Iic ((6, 0) : ℕ × ℕ)).sup (schwartzSeminormFamily ℝ (Fin 2 → ℂ) ℂ)
def c0 : ℝ := 2 ^ 6 * ∫ u : ℂ, dd u ^ 2
def T2 (e : ℂ) : Sp →L[ℝ] Sp :=
  (LineDeriv.lineDerivOpCLM ℝ Sp (![0, e] : Fin 2 → ℂ)).comp
    (LineDeriv.lineDerivOpCLM ℝ Sp (![0, e] : Fin 2 → ℂ))
end GlobalTheory.CompanionTheory.GodementFE.Unif


