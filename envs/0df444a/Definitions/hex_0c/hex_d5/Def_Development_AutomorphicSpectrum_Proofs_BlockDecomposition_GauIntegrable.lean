-- Prove2me | Definitions.hex_0c.hex_d5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GauIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:51.665516+00:00
-- url     : https://prove2.me/theorems/0cd5992d-cdb3-52d9-8269-f659a14f3239
-- title:
--   Gau Integrable
-- statement:
--   Definitions and structural lemmas for Gau Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GauIntegrable.lean

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Complex Ad3 Ad3.LR Ad3.LR.C
namespace GlobalTheory.CompanionTheory.Parseval
def cat (A : M22) (y : Fin 2 → ℝ) : M23 := fun r => ![A r 0, A r 1, y r]
def fz (Φ : Sw) (A : M22) (ξ : Fin 2 → ℝ) : ℂ :=
  ∫ y : Fin 2 → ℝ, Φ (cat A y) * Complex.exp (2 * Real.pi * Complex.I * ((ξ 0 * y 0 + ξ 1 * y 1 : ℝ) : ℂ))
def gz (Φ : Sw) (h : M22) (ζ : ℝ) : ℂ :=
  ∫ z : Fin 2 → ℝ, Φ (Matrix.of.symm (Matrix.of h * blk z)) *
    Complex.exp (2 * Real.pi * Complex.I * ((ζ * z 0 + z 1 : ℝ) : ℂ))
def dualF (h : M22) (ζ : ℝ) : Fin 2 → ℝ :=
  ![(h 1 1 * ζ - h 1 0) / (Matrix.of h).det, (h 0 0 - h 0 1 * ζ) / (Matrix.of h).det]
def gau (ε ζ : ℝ) : ℝ := ε⁻¹ * Real.exp (-Real.pi * ζ ^ 2 / ε ^ 2)
def wt (a l ζ : ℝ) : ℝ := ((1 + |ζ - l| / a) ^ 2)⁻¹
end GlobalTheory.CompanionTheory.Parseval


