-- Prove2me | Definitions.hex_6d.hex_19.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_RotationScalingMulVecSnd
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_RotationScalingMulVecSnd
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:49.220486+00:00
-- url     : https://prove2.me/theorems/6d19cbd2-136e-5e33-a003-c7d7d18ec617
-- title:
--   Rotation Scaling Mul Vec Snd
-- statement:
--   Definitions and structural lemmas for Rotation Scaling Mul Vec Snd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CuspidalContinuity/ArchimedeanCuspidal/RealLocalIntegrals/RealTemperedBounds/RotationScalingMulVecSnd.lean

import Definitions.hex_f8.hex_f3.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_StepsD
import Mathlib
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Theorems.hex_a0.hex_95.Thm_GroundTheory_Automorphic_Spherical_DomLE_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans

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
namespace Ad3.LR.DK
def al (h : M22) : ℂ := (h 0 0 : ℂ) + (h 1 0 : ℂ) * I
def sq4 (h : M22) : ℝ := ∑ r, ∑ c, h r c ^ 2
def Gc (k : ℕ) (c0 c1 : Fin 2 → ℝ) : ℂ :=
  if 0 < c0 0 * c1 1 - c1 0 * c0 1 then
    (((c0 0 * c1 1 - c1 0 * c0 1 : ℝ)) : ℂ) ^ (k - 2) *
      cexp (2 * Real.pi * I * (((c1 0 : ℂ) + (c1 1 : ℂ) * I) / ((c0 0 : ℂ) + (c0 1 : ℂ) * I)) -
        Real.pi * ((c0 0 ^ 2 + c0 1 ^ 2 + c1 0 ^ 2 + c1 1 ^ 2 : ℝ) : ℂ) -
        Real.pi * (((c0 0 ^ 2 + c0 1 ^ 2) / (c0 0 * c1 1 - c1 0 * c0 1) ^ 2 : ℝ) : ℂ))
  else 0
def Mc (c0 : Fin 2 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ := !![c0 0, -c0 1; c0 1, c0 0]
def Fr (k : ℕ) (s t : ℝ) : ℝ :=
  if 0 < t then (s * t) ^ (k - 2) * s⁻¹ ^ (1 / 2 : ℝ) *
    Real.exp (-2 * Real.pi * t - Real.pi * s - Real.pi * s * t ^ 2 - Real.pi / (s * t ^ 2) - Real.pi / s)
  else 0
def colE : M22 ≃ᵐ (Fin 2 → ℝ) × (Fin 2 → ℝ) :=
  (MeasurableEquiv.piCongrRight (fun _ : Fin 2 => MeasurableEquiv.finTwoArrow)).trans
    (MeasurableEquiv.arrowProdEquivProdArrow ℝ ℝ (Fin 2))
def sI (k : ℕ) (Φ : Sw) (h : M22) : ℂ :=
  Wm k (Matrix.of h)⁻¹ * inn Φ 1 (Matrix.of h) * sg (Matrix.of h).det *
    ((|(Matrix.of h).det| ^ (-(1 : ℝ) / 2) : ℝ) : ℂ)
end Ad3.LR.DK
namespace Ad3.LR
open DK
end Ad3.LR


