-- Prove2me | solution 1 for Formalism.L2.Th1.B.Van.two_adic_scalar_conditions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T20:12:22.076377+00:00
-- url     : https://prove2.me/submissions/e7612f4d-4e4c-4451-b721-c7a900f761ef

import Definitions.hex_df.hex_89.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_FinalD
import Definitions.hex_ad.hex_88.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_BiextensionFormalMulMul
import Definitions.hex_65.hex_2e.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_CurveJetsUnitBall
import Definitions.hex_e0.hex_82.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementE
import Definitions.hex_9e.hex_04.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_StatementI
import Definitions.hex_c2.hex_a8.Def_Formalism_LocalToGlobal_TorsionIntegrality_FrobeniusFibreCurves_LogarithmicSubstitution_TwoAdicScalarConditions
import Theorems.hex_8a.hex_05.Thm_Formalism_L2_Th1_B_Van_phi_mem_closure
import Theorems.hex_35.hex_b0.Thm_Formalism_L2_Th1_B_Van_phi_mem_of_closed
import Theorems.hex_ba.hex_f1.Thm_Formalism_L2_Th1_B_Van_phi_injective
import Theorems.hex_5e.hex_1e.Thm_Formalism_L2_Th1_B_Van_phi_inv
import Theorems.hex_2f.hex_85.Thm_Formalism_L2_Th1_B_Van_norm_sub_eq_one
import Theorems.hex_1e.hex_5b.Thm_Formalism_L2_Th1_B_Van_endInt_int
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_d2.hex_53.Thm_Formalism_L2_Th1_C_Dict_law_eq
import Theorems.hex_0d.hex_9e.Thm_Formalism_L2_Th1_C_binomClosed
import Theorems.hex_7f.hex_f5.Thm_Formalism_L2_Th1_C_endIntClosed
import Theorems.hex_26.hex_f0.Thm_Formalism_L2_Th1_C_intBinomScalar
import Theorems.hex_8a.hex_20.Thm_Formalism_L2_Th1_C_unitBallClosed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.B Formalism.L2.Th1.B.Van
open Formalism.DworkPowerSeriesWeights (Integral)
open Formalism.InvariantFactorPaths.G7 (Simeq at1 cob d1 swap2 DivAB)
open Formalism.G (unitBall)
open Formalism.L2.Th1.C (IsLogPair mulBy EndInt PhNormAt IsBinomScalar FGInt LG)
namespace Formalism.L2.Th1.B.Van
theorem _root_.solution : TwoAdicScalars := by
  intro K _ _ _ _ F l linv b b' hL hlp hb hb' al albar
  have hcl := Formalism.L2.Th1.C.unitBallClosed K
  have hFG : FGInt (unitBall K) l linv := by
    rw [FGInt, ← Formalism.L2.Th1.C.Dict.law_eq hlp hL.1 hL.2.2.2.2]
    exact hL.2.1
  have hbin : ∀ x : ℤ_[2], IsBinomScalar (unitBall K) (phi K x) :=
    phi_mem_of_closed (Formalism.L2.Th1.C.binomClosed K (unitBall K) hcl)
      (Formalism.L2.Th1.C.intBinomScalar K (unitBall K))
  have hal : al = phi K b := rfl
  have halb : albar = phi K b' := rfl
  have h1b' : ‖(1 : ℤ_[2]) - b'‖ = 1 := norm_sub_eq_one norm_one hb'
  have hbb' : ‖b - b'‖ = 1 := norm_sub_eq_one hb hb'
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact phi_mem_of_closed (Formalism.L2.Th1.C.endIntClosed K (unitBall K) hcl l linv hlp.1)
      (endInt_int (unitBall K) hlp hFG) b
  · exact phi_mem_closure b
  · rw [hal, ← map_zero (phi K)]
    intro h
    have := phi_injective h
    rw [this, norm_zero] at hb
    exact zero_ne_one hb
  · rw [hal, halb]
    intro h
    have := phi_injective h
    rw [this] at hb
    exact hb'.ne hb
  · rw [halb, ← map_one (phi K)]
    intro h
    have := phi_injective h
    rw [this, norm_one] at hb'
    exact lt_irrefl _ hb'
  · have e : al * (al - albar) = phi K (b * (b - b')) := by
      rw [hal, halb, map_mul, map_sub]
    obtain ⟨y, hy⟩ := phi_inv (K := K) (x := b * (b - b')) (by rw [norm_mul, hb, hbb', one_mul])
    rw [e, hy]
    exact hbin y
  · have e : al * (1 - albar) = phi K (b * (1 - b')) := by
      rw [hal, halb, map_mul, map_sub, map_one]
    obtain ⟨y, hy⟩ := phi_inv (K := K) (x := b * (1 - b')) (by rw [norm_mul, hb, h1b', one_mul])
    rw [e, hy]
    exact hbin y
end Formalism.L2.Th1.B.Van
