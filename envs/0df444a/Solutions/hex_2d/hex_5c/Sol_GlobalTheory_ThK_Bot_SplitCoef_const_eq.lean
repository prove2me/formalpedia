-- Prove2me | solution 1 for GlobalTheory.ThK.Bot.SplitCoef.const_eq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T16:47:19.985566+00:00
-- url     : https://prove2.me/submissions/63dabad9-ad5c-4935-be65-1827bbcec23a

import Mathlib
import Definitions.hex_bb.hex_75.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaOn
import Definitions.hex_ce.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndicatorIntMMemSB
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_33.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzMemL2
import Definitions.hex_ec.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasurableThetaSumOfSchrodinger
import Definitions.hex_1b.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftLeftInvariant
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_ea.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeSelfDualEverywhere
import Definitions.hex_05.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceCharacterComponentSmoothUnitaryConduct
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_4b.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitBasisWittModelLocalStatement
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalUnitaryGroupIsoGLStatement
import Definitions.hex_49.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingIntegralUnramifiedStatement
import Definitions.hex_d4.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SphericalFunctionLatticeSupportStatement
import Definitions.hex_48.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilVacuumLatticeIndicatorStatement
import Definitions.hex_0d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalDoublingZetaValue
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_54.hex_22.Thm_GlobalTheory_SigmaConj_OdeSer_const_eq
import Theorems.hex_cd.hex_35.Thm_GlobalTheory_UnitaryTheta_Constant_const_eq
import Theorems.hex_fe.hex_46.Thm_PI_MultFromLatWork_const_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.Doubling GlobalTheory.ThK.Bot
open Formalism.L2.Host (aboveF)
open Formalism.UG (IsUnifV qV)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Bot GlobalTheory.ThK.Bot.SplitCoef
theorem _root_.solution {z : ℂ} (hz : ‖z‖ = 1) {q : ℝ} (hq : 0 < q) (δ : ℝ) (S P A : ℤ) (h : S - 2 * P = -A) :
    (z ^ S * ((q ^ (δ * (S : ℝ)) : ℝ) : ℂ)) / (z ^ P * ((q ^ (δ * (P : ℝ)) : ℝ) : ℂ)) *
      starRingEnd ℂ (z ^ P * ((q ^ (δ * (P : ℝ)) : ℝ) : ℂ))⁻¹ = z ^ S * ((q ^ (-δ * (A : ℝ)) : ℝ) : ℂ) := by
  have hz0 : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hz; exact zero_ne_one hz
  have hconj : starRingEnd ℂ z = z⁻¹ := by
    rw [Complex.inv_def, Complex.normSq_eq_norm_sq, hz]; simp
  have hA : -δ * (A : ℝ) = δ * S - δ * P - δ * P := by
    have := congrArg (Int.cast : ℤ → ℝ) h; push_cast at this
    rw [show (A : ℝ) = 2 * P - S by linarith]; ring
  have hr : q ^ (-δ * (A : ℝ)) = q ^ (δ * (S : ℝ)) / q ^ (δ * (P : ℝ)) / q ^ (δ * (P : ℝ)) := by
    rw [hA, Real.rpow_sub hq, Real.rpow_sub hq]
  have hqP : (0:ℝ) < q ^ (δ * (P : ℝ)) := Real.rpow_pos_of_pos hq _
  rw [hr, map_inv₀, map_mul, map_zpow₀, hconj, Complex.conj_ofReal]
  push_cast
  have hzP : z ^ P ≠ 0 := zpow_ne_zero _ hz0
  have hqP' : ((q ^ (δ * (P : ℝ)) : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hqP.ne'
  rw [inv_zpow']
  field_simp
  rw [zpow_neg]
  field_simp
