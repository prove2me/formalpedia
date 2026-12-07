-- Prove2me | Definitions.hex_de.hex_66.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableGx
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableGx
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:20:48.271217+00:00
-- url     : https://prove2.me/theorems/de66c4f1-5b00-53f5-8dac-f666944ddf9b
-- title:
--   Measurable Gx
-- statement:
--   Definitions and structural lemmas for Measurable Gx, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableGx.lean

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C
namespace GlobalTheory.CompanionTheory.PuBndC
def rr (h : M22) : ℝ := ‖h 0 0‖ ^ 2 + ‖h 1 0‖ ^ 2
def dd (h : M22) : ℝ := ‖(Matrix.of h).det‖
def yy (h : M22) : ℝ := dd h ^ 2 / rr h ^ 2
def Fh (σ : ℝ) (h : M22) : ℝ :=
  rr h ^ (σ - 2) * dd h ^ (-2 * σ) * (1 + |Real.log (yy h)|) / ((1 + yy h) ^ 2 * (1 + ‖h‖) ^ 6)
def Sx (h : M22) (x : Fin 2 → ℂ) : ℝ :=
  1 + ‖h 0 0 * x 0 + h 0 1 * x 1‖ + ‖h 1 0 * x 0 + h 1 1 * x 1‖
def gx (σ : ℝ) (h : M22) (x : Fin 2 → ℂ) : ℝ := ‖x 1‖ ^ (2 * σ - 2) / Sx h x ^ 6
def Ah (h : M22) : ℝ := (rr h)⁻¹ * (1 + |Real.log (yy h)|) / ((1 + yy h) ^ 2 * (1 + ‖h‖) ^ 6)
end GlobalTheory.CompanionTheory.PuBndC


