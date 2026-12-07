-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_hi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T14:31:45.38959+00:00
-- url     : https://prove2.me/submissions/979e6c08-65b5-41d7-916c-2d834f15283b

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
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
open MeasureTheory Matrix Set GlobalTheory.CompanionTheory.MajC Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MajC GlobalTheory.CompanionTheory.MajC.KernInt
namespace GlobalTheory.CompanionTheory.MajC.KernInt
theorem _root_.solution {s T : ℝ} (hs : 0 < s) (hT : 0 < T) :
    ∫⁻ r in Ioi T, ENNReal.ofReal (r ^ (-s - 1) * T ^ s) = ENNReal.ofReal (1 / s) := by
  have ha : -s - 1 < -1 := by linarith
  have hI : IntegrableOn (fun r : ℝ => r ^ (-s - 1) * T ^ s) (Ioi T) :=
    (integrableOn_Ioi_rpow_of_lt ha hT).mul_const _
  rw [← ofReal_integral_eq_lintegral_ofReal hI ?_]
  · congr 1
    rw [integral_mul_const, integral_Ioi_rpow_of_lt ha hT]
    have h1 : -s - 1 + 1 = -s := by ring
    have hp : T ^ s ≠ 0 := (Real.rpow_pos_of_pos hT s).ne'
    rw [h1, Real.rpow_neg hT.le]
    field_simp
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    have : 0 < r := hT.trans hr
    exact mul_nonneg (Real.rpow_nonneg this.le _) (Real.rpow_nonneg hT.le _)
end GlobalTheory.CompanionTheory.MajC.KernInt
