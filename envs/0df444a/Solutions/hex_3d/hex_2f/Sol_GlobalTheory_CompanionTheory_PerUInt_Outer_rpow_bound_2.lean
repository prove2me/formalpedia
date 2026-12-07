-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.PerUInt.Outer.rpow_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:03:56.917405+00:00
-- url     : https://prove2.me/submissions/6cb3e70f-24cf-4c8b-abcb-e5057afde50c

import Mathlib
import Definitions.hex_f7.hex_2f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_UnipotentTateFunctionalEquation
import Definitions.hex_d3.hex_48.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealGammaLimits_FunctionalEquationGL2GL1Complex
import Definitions.hex_d8.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValMeasurableEmbedding
import Definitions.hex_a9.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsIntegralTranslatesBound
import Definitions.hex_d0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrablePhi
import Definitions.hex_77.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegrableRadialCutoffWeight
import Theorems.hex_d5.hex_b2.Thm_GlobalTheory_CompanionTheory_PerUInt_Outer_rpow_anti

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Set
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUInt GlobalTheory.CompanionTheory.PerUInt.Outer
namespace GlobalTheory.CompanionTheory.PerUInt.Outer
theorem _root_.solution (σ a b : ℝ) (hσ : 0 < σ) (ha : a ≠ 0) (hb : b ≠ 0) :
    (a ^ 2 + b ^ 2) ^ (-1 - σ / 2) * ((a ^ 2 + b ^ 2) / max |a| |b|) ≤
      |a| ^ (-((1 + σ) / 2)) * |b| ^ (-((1 + σ) / 2)) := by
  have hA : 0 < |a| := abs_pos.2 ha
  have hB : 0 < |b| := abs_pos.2 hb
  have hma : |a| ≤ max |a| |b| := le_max_left _ _
  have hmb : |b| ≤ max |a| |b| := le_max_right _ _
  have hc : (max |a| |b|) ^ 2 ≤ a ^ 2 + b ^ 2 := by
    rcases max_choice |a| |b| with h | h
    · rw [h, sq_abs]; nlinarith [sq_nonneg b]
    · rw [h, sq_abs]; nlinarith [sq_nonneg a]
  generalize max |a| |b| = m at hma hmb hc ⊢
  generalize a ^ 2 + b ^ 2 = c at hc ⊢
  have hm : 0 < m := lt_of_lt_of_le hA hma
  have hm2 : 0 < m ^ 2 := pow_pos hm 2
  have hc0 : 0 < c := lt_of_lt_of_le hm2 hc
  have e1 : c ^ (-1 - σ / 2) * (c / m) = c ^ (-(σ / 2)) / m := by
    have h : c ^ (-(σ / 2)) = c ^ (-1 - σ / 2) * c := by
      rw [show -(σ / 2) = (-1 - σ / 2) + 1 by ring, Real.rpow_add hc0, Real.rpow_one]
    rw [h]
    ring
  have e2 : c ^ (-(σ / 2)) ≤ (m ^ 2) ^ (-(σ / 2)) :=
    rpow_anti hm2 hc (by linarith)
  have e3 : (m ^ 2) ^ (-(σ / 2)) / m = m ^ (-((1 + σ) / 2)) * m ^ (-((1 + σ) / 2)) := by
    rw [← Real.rpow_natCast m 2, ← Real.rpow_mul hm.le, ← Real.rpow_add hm,
      ← Real.rpow_sub_one hm.ne']
    congr 1
    push_cast
    ring
  have e4 : m ^ (-((1 + σ) / 2)) ≤ |a| ^ (-((1 + σ) / 2)) :=
    rpow_anti hA hma (by linarith)
  have e5 : m ^ (-((1 + σ) / 2)) ≤ |b| ^ (-((1 + σ) / 2)) :=
    rpow_anti hB hmb (by linarith)
  have hmr : 0 ≤ m ^ (-((1 + σ) / 2)) := Real.rpow_nonneg hm.le _
  calc c ^ (-1 - σ / 2) * (c / m) = c ^ (-(σ / 2)) / m := e1
    _ ≤ (m ^ 2) ^ (-(σ / 2)) / m := div_le_div_of_nonneg_right e2 hm.le
    _ = m ^ (-((1 + σ) / 2)) * m ^ (-((1 + σ) / 2)) := e3
    _ ≤ |a| ^ (-((1 + σ) / 2)) * |b| ^ (-((1 + σ) / 2)) :=
      mul_le_mul e4 e5 hmr (Real.rpow_nonneg hA.le _)
end GlobalTheory.CompanionTheory.PerUInt.Outer
