-- Prove2me | Definitions.hex_c8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSecondGaussDeriv
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:23:23.082429+00:00
-- url     : https://prove2.me/theorems/c8670543-5c0e-54d4-b892-482b321f4d0e
-- title:
--   Continuous Second Gauss Deriv
-- statement:
--   Definitions and structural lemmas for Continuous Second Gauss Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContinuousSecondGaussDeriv.lean

import Mathlib
import Definitions.hex_16.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableBoundedMulWeightFive
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Filter Topology
open Ad3 Ad3.K Ad3.K.LC Ad3.K.LC.C GlobalTheory.CompanionTheory.ParsC
noncomputable section
namespace GlobalTheory.CompanionTheory.ParsC.GaussB
def Kf (w : ℂ) : ℝ := (1 + ‖w‖ ^ 2) * Real.exp (-Real.pi * ‖w‖ ^ 2)
end GlobalTheory.CompanionTheory.ParsC.GaussB


