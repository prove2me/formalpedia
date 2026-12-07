-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PerUC.GxLe.real_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:39:39.804503+00:00
-- url     : https://prove2.me/submissions/c21a29c0-9f2e-4775-99fe-52759ff20023

import Mathlib
import Definitions.hex_ae.hex_88.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_GammaSplitting_UnipotentTateFunctionalEquation
import Definitions.hex_e2.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantScaled
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Definitions.hex_34.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeSumSwap
import Definitions.hex_95.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateLocalL1
import Definitions.hex_63.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AestronglyMeasurableWhittakerDiagUnits
import Definitions.hex_a0.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Ga
import Definitions.hex_17.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MajorantLeConstMulTorus
import Theorems.hex_23.hex_1e.Thm_GlobalTheory_CompanionTheory_PerUC_GxLe_one_var
import Theorems.hex_43.hex_08.Thm_GlobalTheory_CompanionTheory_PerUC_GxLe_alg_id

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PerUC GlobalTheory.CompanionTheory.PerUC.GxLe
namespace GlobalTheory.CompanionTheory.PerUC.GxLe
theorem _root_.solution (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (a Z R A B H : ℝ) (N : ℕ) (hN : 3 ≤ N)
    (ha : 0 < a) (hZ : 0 < Z) (hR1 : a ^ 2 ≤ R) (hR2 : R ≤ 2 * a ^ 2)
    (hA : 0 < A) (hB : 0 < B) (hHnn : 0 ≤ H⁻¹) (hH : H⁻¹ ≤ A⁻¹ * B⁻¹) :
    ((a * Z) ^ 3)⁻¹ * (((a * Z) ^ 2 / R ^ 2) ^ ((1 : ℝ) / 2) *
        (1 + |Real.log ((a * Z) ^ 2 / R ^ 2)|) / (1 + (a * Z) ^ 2 / R ^ 2) ^ N) *
      (a / (a * Z)) ^ (2 * σ - 2) / H ≤
    (51 + 2 / (1 - σ)) * (a ^ (-2 - 2 * σ) * A⁻¹ * B⁻¹ *
      ((Z ^ 2)⁻¹ * min ((Z / a) ^ (1 - σ)) ((a / Z) ^ (1 - σ)))) := by
  have hs0 : 0 < 1 - σ := by linarith
  have hs1 : 1 - σ ≤ 1 := by linarith
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR1
  have hr : 0 < Z / a := div_pos hZ ha
  have hYsq : (a * Z) ^ 2 / R ^ 2 = (a * Z / R) ^ 2 := by rw [div_pow]
  have hT : ((a * Z) ^ 2 / R ^ 2) ^ ((1 : ℝ) / 2) = a * Z / R := by
    rw [hYsq, ← Real.sqrt_eq_rpow, Real.sqrt_sq (by positivity)]
  have hT2 : a * Z / R ≤ Z / a := by
    rw [div_le_div_iff₀ hR0 ha]
    nlinarith [mul_le_mul_of_nonneg_left hR1 hZ.le]
  have hT1 : Z / a / 2 ≤ a * Z / R := by
    rw [div_div, div_le_div_iff₀ (by positivity) hR0]
    nlinarith [mul_le_mul_of_nonneg_left hR2 hZ.le]
  have hY2 : (a * Z) ^ 2 / R ^ 2 ≤ (Z / a) ^ 2 := by
    rw [hYsq]
    exact pow_le_pow_left₀ (by positivity) hT2 2
  have hY1 : (Z / a) ^ 2 / 4 ≤ (a * Z) ^ 2 / R ^ 2 := by
    rw [hYsq]
    calc (Z / a) ^ 2 / 4 = (Z / a / 2) ^ 2 := by ring
      _ ≤ (a * Z / R) ^ 2 := pow_le_pow_left₀ (by positivity) hT1 2
  have hone := one_var (1 - σ) hs0 hs1 (Z / a) ((a * Z) ^ 2 / R ^ 2) N hN hr hY1 hY2
  rw [inv_div] at hone
  have hcol : (a / (a * Z)) ^ (2 * σ - 2) = Z ^ (2 * (1 - σ)) := by
    have : a / (a * Z) = Z⁻¹ := by field_simp
    rw [this, Real.inv_rpow hZ.le, ← Real.rpow_neg hZ.le]
    congr 1
    ring
  have hrp : (Z / a) ^ (2 * (1 - σ)) = Z ^ (2 * (1 - σ)) / a ^ (2 * (1 - σ)) :=
    Real.div_rpow hZ.le ha.le _
  have hap : a ^ (-2 - 2 * σ) = (a ^ 4)⁻¹ * a ^ (2 * (1 - σ)) := by
    have e : (-2 - 2 * σ : ℝ) = -((4 : ℕ) : ℝ) + 2 * (1 - σ) := by push_cast; ring
    rw [e, Real.rpow_add ha, Real.rpow_neg ha.le, Real.rpow_natCast]
  rw [hT, hcol, hap]
  rw [hrp] at hone
  have hP : 0 < a ^ (2 * (1 - σ)) := Real.rpow_pos_of_pos ha _
  have hQ : 0 < Z ^ (2 * (1 - σ)) := Real.rpow_pos_of_pos hZ _
  generalize a ^ (2 * (1 - σ)) = P at *
  generalize Z ^ (2 * (1 - σ)) = Q at *
  generalize hLdef : (1 + |Real.log ((a * Z) ^ 2 / R ^ 2)|) / (1 + (a * Z) ^ 2 / R ^ 2) ^ N = L at *
  have hL0 : 0 ≤ L := by
    rw [← hLdef]
    positivity
  have e1 : ((a * Z) ^ 3)⁻¹ * (a * Z / R * (1 + |Real.log ((a * Z) ^ 2 / R ^ 2)|) /
        (1 + (a * Z) ^ 2 / R ^ 2) ^ N) * Q / H = ((a * Z) ^ 3)⁻¹ * (a * Z / R) * L * Q * H⁻¹ := by
    rw [← hLdef]
    ring
  have hfac : 0 ≤ ((a ^ 4)⁻¹ * P) * A⁻¹ * B⁻¹ * (Z ^ 2)⁻¹ := by positivity
  rw [e1]
  calc ((a * Z) ^ 3)⁻¹ * (a * Z / R) * L * Q * H⁻¹
      ≤ ((a * Z) ^ 3)⁻¹ * (Z / a) * L * Q * (A⁻¹ * B⁻¹) := by
        have : ((a * Z) ^ 3)⁻¹ * (a * Z / R) * L * Q ≤ ((a * Z) ^ 3)⁻¹ * (Z / a) * L * Q := by
          gcongr
        exact mul_le_mul this hH (hHnn) (by positivity)
    _ = ((a ^ 4)⁻¹ * P) * A⁻¹ * B⁻¹ * (Z ^ 2)⁻¹ * (Q / P * L) :=
        alg_id a Z P Q L A⁻¹ B⁻¹ ha.ne' hZ.ne' hP.ne'
    _ ≤ ((a ^ 4)⁻¹ * P) * A⁻¹ * B⁻¹ * (Z ^ 2)⁻¹ *
          ((51 + 2 / (1 - σ)) * min ((Z / a) ^ (1 - σ)) ((a / Z) ^ (1 - σ))) :=
        mul_le_mul_of_nonneg_left hone hfac
    _ = _ := by ring
end GlobalTheory.CompanionTheory.PerUC.GxLe
