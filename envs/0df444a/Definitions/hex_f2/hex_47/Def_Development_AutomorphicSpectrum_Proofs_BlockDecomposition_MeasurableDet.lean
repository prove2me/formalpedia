-- Prove2me | Definitions.hex_f2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MeasurableDet
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T08:15:12.410046+00:00
-- url     : https://prove2.me/theorems/f247b1c7-a94d-5748-a290-86fb552c8d2f
-- title:
--   Measurable Det
-- statement:
--   Definitions and structural lemmas for Measurable Det, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MeasurableDet.lean

import Mathlib
import Definitions.hex_1e.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Sec2
import Theorems.hex_ab.hex_22.Thm_GroundTheory_Automorphic_Reduction_HasFiniteContent_vecMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Complex
open Ad3 Ad3.LR Ad3.K.GL2LocalData Ad3.K.GL2LocalData.WR GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst
namespace GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
def gW (J : ℕ) (c : ℝ) (g : M22) : ℝ :=
  |(Matrix.of g).det| ^ c *
    ((2 * nrm (Matrix.of g)) ^ ((J : ℝ) / 2) * Real.exp (-Real.pi * nrm (Matrix.of g)))
def Tv (J : ℕ) (α c : ℝ) (v : Fin 2 → ℝ) : ENNReal :=
  ∫⁻ g : M22, ENNReal.ofReal (nv (Matrix.vecMul v (Matrix.of g)) ^ (-α) * gW J c g)
def dK (β K N d : ℝ) : ℝ :=
  if 0 < d then d ^ β * (d / N) ^ K * Real.exp (-2 * Real.pi * (d / N)) else 0
end GlobalTheory.CompanionTheory.GL2LocalData.RealWhittakerFirst.BndFin
end


