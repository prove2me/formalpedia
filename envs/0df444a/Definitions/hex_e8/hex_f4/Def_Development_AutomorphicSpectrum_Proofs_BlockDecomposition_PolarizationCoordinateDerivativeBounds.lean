-- Prove2me | Definitions.hex_e8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBounds
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T14:11:02.150981+00:00
-- url     : https://prove2.me/theorems/e8f43c45-00c5-53ad-acbf-2f726d121661
-- title:
--   Polarization Coordinate Derivative Bounds
-- statement:
--   Definitions and structural lemmas for Polarization Coordinate Derivative Bounds, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PolarizationCoordinateDerivativeBounds.lean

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
open Ad3.LR Ad3.LR.DTr GlobalTheory.CompanionTheory.DInt2
noncomputable section
namespace GlobalTheory.CompanionTheory.DInt2.Drho
def pr (i j : Fin 2) : M22 →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) j).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) i))
def eps (d : Fin 2) : ℂ := if d = 0 then 1 else Complex.I
def alC : M22 →L[ℝ] ℂ := pr 0 0 + Complex.I • pr 1 0
def rC (c d : Fin 2) : M22 →L[ℝ] ℂ := eps d • pr c 0
def detC (h : M22) : M22 →L[ℝ] ℂ :=
  ((h 0 0 : ℂ) • pr 1 1 + (h 1 1 : ℂ) • pr 0 0) - ((h 0 1 : ℂ) • pr 1 0 + (h 1 0 : ℂ) • pr 0 1)
end GlobalTheory.CompanionTheory.DInt2.Drho


