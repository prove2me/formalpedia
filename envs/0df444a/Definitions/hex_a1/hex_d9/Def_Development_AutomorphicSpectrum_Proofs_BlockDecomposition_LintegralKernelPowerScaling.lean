-- Prove2me | Definitions.hex_a1.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelPowerScaling
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelPowerScaling
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T14:13:07.524664+00:00
-- url     : https://prove2.me/theorems/a1d954be-9261-5285-8ee7-50a4aa5cc0e6
-- title:
--   Lintegral Kernel Power Scaling
-- statement:
--   Definitions and structural lemmas for Lintegral Kernel Power Scaling, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LintegralKernelPowerScaling.lean

import Mathlib
import Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt
def gam (s t : ℝ) : ℝ :=
  if 0 < t then t ^ s * Real.exp (-(2 * Real.pi) * t) else 0
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin.DInt
end


