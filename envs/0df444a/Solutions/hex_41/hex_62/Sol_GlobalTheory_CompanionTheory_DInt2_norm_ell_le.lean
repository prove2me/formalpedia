-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DInt2.norm_ell_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:12.623705+00:00
-- url     : https://prove2.me/submissions/d6148e89-817a-4b16-a966-49f483ae0ecc

import Mathlib
import Definitions.hex_58.hex_2a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealTemperedBounds_TrDefs
import Definitions.hex_f7.hex_65.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_RealLocalIntegrals_RealSharpBounds_HasFDerivAtPm
import Definitions.hex_92.hex_71.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightVectorExplicitFormula
import Definitions.hex_1a.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodUnipotentOfParts
import Definitions.hex_38.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Qf
import Definitions.hex_63.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightDifferentiableLogarithmicStatement
import Definitions.hex_04.hex_34.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PolarizationCoordinateDerivativeBoundsStatement
import Definitions.hex_bb.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeightMajorantBoundStatement
import Definitions.hex_f3.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondWeightIntegralBound
import Theorems.hex_9a.hex_e8.Thm_GlobalTheory_CompanionTheory_DInt2_ell_rpol
import Theorems.hex_ed.hex_dc.Thm_GlobalTheory_CompanionTheory_DInt2_norm_rho_le
import Theorems.hex_2c.hex_73.Thm_GlobalTheory_CompanionTheory_DInt2_norm_tt
import Theorems.hex_96.hex_a8.Thm_GlobalTheory_CompanionTheory_DInt2_uu_pos
import Theorems.hex_3a.hex_e7.Thm_GlobalTheory_CompanionTheory_DInt2_norm_ite_le
import Theorems.hex_f7.hex_93.Thm_GlobalTheory_CompanionTheory_DInt2_norm_const
import Theorems.hex_15.hex_a8.Thm_GlobalTheory_CompanionTheory_DInt2_norm_two_k
import Theorems.hex_e9.hex_00.Thm_GlobalTheory_CompanionTheory_DInt2_norm_weight_exponent_le
import Theorems.hex_1d.hex_f6.Thm_GlobalTheory_CompanionTheory_DInt2_Drho_norm_tt
import Theorems.hex_bb.hex_f1.Thm_GlobalTheory_CompanionTheory_DInt2_WMaj_uu_pos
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
open MeasureTheory Matrix Ad3.LR Ad3.LR.DTr Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DInt2
namespace GlobalTheory.CompanionTheory.DInt2
theorem _root_.solution (k : ℕ) (hk : 3 ≤ k) (v : ℂ) (a b : Fin 2) (h : M22) (hd : 0 < (Matrix.of h).det) :
    ‖ell k h (rpol a b h)‖ ≤ Pc k v * (1 + uu h) := by
  have hu := (uu_pos h hd).le
  rw [ell_rpol k a b h hd]
  have h1 : ‖(if a = b then (k : ℂ) - 1 else 0)‖ ≤ k := (norm_ite_le _ _).trans (norm_weight_exponent_le k hk)
  have h2 : ‖(1 - 2 * (k : ℂ)) * rho a b h‖ ≤ 2 * k := by
    rw [norm_mul, show (1 - 2 * (k : ℂ)) = -(2 * (k : ℂ) - 1) by ring, norm_neg]
    calc _ ≤ (2 * (k : ℝ)) * 1 := mul_le_mul (norm_two_k k hk) (norm_rho_le a b h hd) (norm_nonneg _) (by positivity)
      _ = _ := by ring
  have h3 := norm_const a b (tt h)
  rw [norm_tt h hd] at h3
  refine (norm_add_le _ _).trans ?_
  have := norm_add_le (if a = b then (k : ℂ) - 1 else 0) ((1 - 2 * (k : ℂ)) * rho a b h)
  unfold Pc
  have hv := norm_nonneg v
  have hkk : (0 : ℝ) ≤ k := by positivity
  nlinarith [mul_nonneg hv hu, mul_nonneg hkk hu]
end GlobalTheory.CompanionTheory.DInt2
