-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MajC.KernInt.lintegral_prof_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:55:36.429672+00:00
-- url     : https://prove2.me/submissions/57ef3f5f-32df-4c0b-9a7a-01f2ba9893a0

import Mathlib
import Definitions.hex_d2.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Kern
import Definitions.hex_4a.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LintegralKernelUniformBound
import Theorems.hex_cc.hex_2a.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_lo
import Theorems.hex_27.hex_1d.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_lintegral_hi
import Theorems.hex_f1.hex_20.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_prof_le_lo
import Theorems.hex_d8.hex_de.Thm_GlobalTheory_CompanionTheory_MajC_KernInt_prof_le_hi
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
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (prof s T r) ≤ ENNReal.ofReal (2 / s) := by
  rw [← Ioc_union_Ioi_eq_Ioi hT.le, lintegral_union measurableSet_Ioi Ioc_disjoint_Ioi_same]
  have hlo : ∫⁻ r in Ioc (0 : ℝ) T, ENNReal.ofReal (prof s T r) ≤ ENNReal.ofReal (1 / s) := by
    rw [← lintegral_lo hs hT]
    exact setLIntegral_mono' measurableSet_Ioc fun r hr =>
      ENNReal.ofReal_le_ofReal (prof_le_lo hT hr.1)
  have hhi : ∫⁻ r in Ioi T, ENNReal.ofReal (prof s T r) ≤ ENNReal.ofReal (1 / s) := by
    rw [← lintegral_hi hs hT]
    exact setLIntegral_mono' measurableSet_Ioi fun r hr =>
      ENNReal.ofReal_le_ofReal (prof_le_hi hT (hT.trans hr))
  have h2 : ENNReal.ofReal (2 / s) = ENNReal.ofReal (1 / s) + ENNReal.ofReal (1 / s) := by
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [h2]
  exact add_le_add hlo hhi
end GlobalTheory.CompanionTheory.MajC.KernInt
