-- Prove2me | Definitions.hex_6f.hex_46.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmic
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:53.938046+00:00
-- url     : https://prove2.me/theorems/6f46bd6f-73d6-58f9-8f7a-beaec64d013f
-- title:
--   Weight Differentiable Logarithmic
-- statement:
--   Definitions and structural lemmas for Weight Differentiable Logarithmic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WeightDifferentiableLogarithmic.lean

import Mathlib
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
namespace GlobalTheory.CompanionTheory.DInt2.DerivW
def cf (i j : Fin 2) : M22 →L[ℝ] ℝ :=
  (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i)
def colL (j : Fin 2) : M22 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (cf 0 j) + Complex.I • Complex.ofRealCLM.comp (cf 1 j)
def dc (h : M22) : ℂ := (((Matrix.of h).det : ℝ) : ℂ)
def dL (h : M22) : M22 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    (h 0 0 • cf 1 1 + h 1 1 • cf 0 0 - (h 0 1 • cf 1 0 + h 1 0 • cf 0 1))
def cl (k : ℕ) (h : M22) : ℂ :=
  dc h ^ (((k - 1 : ℕ)) : ℤ) * al h ^ (-(2 * (k : ℤ) - 1)) *
    Complex.exp (2 * Real.pi * Complex.I * (be h * al h ^ (-1 : ℤ)))
end GlobalTheory.CompanionTheory.DInt2.DerivW


