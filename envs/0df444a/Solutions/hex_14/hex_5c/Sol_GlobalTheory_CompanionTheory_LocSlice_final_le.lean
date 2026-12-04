-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocSlice.final_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T21:43:01.278406+00:00
-- url     : https://prove2.me/submissions/82c176f3-1a6d-4863-9445-e0c649f56c95

import Mathlib
import Definitions.hex_83.hex_63.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_EigenvalueSeparation_StableEigenspaces_InterpolationL2Bound
import Definitions.hex_4e.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SetLIntegralLeMulFundamentalDomainDiff
import Definitions.hex_0f.hex_cc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceAdelicGeneralLinearGroupNumberField
import Definitions.hex_10.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralCompactLe
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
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
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E.E3
open scoped ENNReal GlobalTheory.CuspRep.CuspidalL2GL
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocSlice
namespace GlobalTheory.CompanionTheory.LocSlice
theorem _root_.solution (Cy c : NNReal) (n n₂ K : ℕ) (R R₂ : ℝ) (hR : 0 ≤ R) (hR₂ : 0 ≤ R₂) (I : ℝ≥0∞) (hI : I ≠ ⊤) :
    (Cy : ℝ≥0∞) * (c * (((n * n₂ : ℕ) : ℝ≥0∞) * (ENNReal.ofReal ((1 + R + R₂) ^ (2 * K)) * I))) ≤
      ENNReal.ofReal ((Cy : ℝ) * c * n₂ * (1 + R₂) ^ (2 * K) * I.toReal * n * (1 + R) ^ (2 * K)) := by
  have e1 : I = ENNReal.ofReal I.toReal := (ENNReal.ofReal_toReal hI).symm
  have e2 : (Cy : ℝ≥0∞) = ENNReal.ofReal Cy := (ENNReal.ofReal_coe_nnreal).symm
  have e3 : (c : ℝ≥0∞) = ENNReal.ofReal c := (ENNReal.ofReal_coe_nnreal).symm
  have e4 : ((n * n₂ : ℕ) : ℝ≥0∞) = ENNReal.ofReal ((n * n₂ : ℕ) : ℝ) := (ENNReal.ofReal_natCast _).symm
  have hI0 : 0 ≤ I.toReal := ENNReal.toReal_nonneg
  have hp : (0 : ℝ) ≤ (1 + R + R₂) ^ (2 * K) := by positivity
  rw [e4, e2, e3]
  nth_rw 1 [e1]
  rw [← ENNReal.ofReal_mul hp, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (1 + R + R₂) ^ (2 * K) ≤ (1 + R) ^ (2 * K) * (1 + R₂) ^ (2 * K) := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (by nlinarith [mul_nonneg hR hR₂]) _
  have h2 : (0 : ℝ) ≤ (Cy : ℝ) * c * (n * n₂) * I.toReal := by positivity
  push_cast
  calc (Cy : ℝ) * (c * (n * n₂ * ((1 + R + R₂) ^ (2 * K) * I.toReal)))
      = ((Cy : ℝ) * c * (n * n₂) * I.toReal) * (1 + R + R₂) ^ (2 * K) := by ring
    _ ≤ ((Cy : ℝ) * c * (n * n₂) * I.toReal) * ((1 + R) ^ (2 * K) * (1 + R₂) ^ (2 * K)) :=
        mul_le_mul_of_nonneg_left h1 h2
    _ = _ := by ring
end GlobalTheory.CompanionTheory.LocSlice
