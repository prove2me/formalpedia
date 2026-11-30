-- Prove2me | solution 1 for GlobalTheory.Honda.EvenType.eig_degree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:39:14.859442+00:00
-- url     : https://prove2.me/submissions/e55845f5-fd0e-4b58-84b6-008ce98de8c8

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_56.hex_bc.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_PairedSquareJets_InverseEndoIntegralHolds
import Definitions.hex_ac.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogAdditiveModPrimeStatement
import Definitions.hex_3e.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaFrobeniusTwistLogEigenModPrimeStatement
import Definitions.hex_85.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LazardBinomialNormUltrametricStatement
import Definitions.hex_35.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsHondaTypeEvenFrobeniusPowers
import Theorems.hex_62.hex_50.Thm_GlobalTheory_Honda_EvenType_norm_sub_le_of
import Theorems.hex_b3.hex_16.Thm_GlobalTheory_Honda_EvenType_norm_coeff_subst_sub
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_02.hex_ee.Thm_Formalism_ELL_FormalGroupQuadraticJets_hb
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_44.hex_7f.Thm_Formalism_FG_KeyVAux_norm_sub_le_of
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_7f.hex_0d.Thm_Formalism_L2_Th1_C_JetSubstitutionLemmas_intMv_of_intPS
import Theorems.hex_e4.hex_39.Thm_Formalism_L2_Th1_C_Pts_constantCoeff_mulBy
import Theorems.hex_a8.hex_96.Thm_Formalism_L2_Th1_C_Pts_intMv_of_intPS
import Theorems.hex_f9.hex_aa.Thm_Formalism_L2_Th1_C_USideB_intMv_of_intPS
import Theorems.hex_04.hex_7d.Thm_Formalism_L2_Th1_G_coeff_one_mulBy
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_f8.hex_52.Thm_Formalism_LT_InverseIntegralClassesKeyFacts_norm_sub_le_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
noncomputable section
open GlobalTheory GlobalTheory.Honda
open GlobalTheory.Honda.EvenType
open Formalism.L2.Th1.C
namespace GlobalTheory.Honda.EvenType
theorem _root_.solution : ∀ (K : Type) [NormedField K] [IsUltrametricDist K] (l : ℕ) (f e : K⟦X⟧), IntLog f e → ∀ w : K, CoefLe 1 (Formalism.L2.Th1.C.mulBy f e w) → ∀ h : K⟦X⟧, CoefLe ‖(l : K)‖ (h.subst (Formalism.L2.Th1.C.mulBy f e w) - C w * h) → ∀ n : ℕ, (∀ m < n, ‖coeff m h‖ ≤ ‖(l : K)‖) → ‖coeff n h * (w ^ n - w)‖ ≤ ‖(l : K)‖ := by
  intro K _ _ l f e hf w hw h hb n hlow
  have hp := hf.1
  have hord : (2 : ℕ∞) ≤ MvPowerSeries.order (mulBy f e w - C w * X : K⟦X⟧) := by
    refine MvPowerSeries.nat_le_order (n := 2) fun d hd => ?_
    obtain ⟨m, rfl⟩ : ∃ m, d = Finsupp.single () m := ⟨d (), by ext; simp⟩
    rw [Finsupp.degree_single] at hd
    show coeff m (mulBy f e w - C w * X) = 0
    interval_cases m
    · simp [Pts.constantCoeff_mulBy hp w]
    · simp [Formalism.L2.Th1.G.coeff_one_mulBy hp w]
  have key := norm_coeff_subst_sub (norm_nonneg (l : K)) (Pts.constantCoeff_mulBy hp w)
    (show constantCoeff (C w * X : K⟦X⟧) = 0 by simp) hord
    (Pts.intMv_of_intPS (R := Formalism.G.unitBall K) hw) h (Finsupp.single () n)
    (by rwa [Finsupp.degree_single])
  rw [Finsupp.degree_single] at key
  replace key : ‖coeff n (h.subst (mulBy f e w) : K⟦X⟧) - coeff n h * coeff n ((C w * X : K⟦X⟧) ^ n)‖ ≤
    ‖(l : K)‖ := key
  rw [mul_pow, ← map_pow, coeff_C_mul, coeff_X_pow, if_pos rfl, mul_one] at key
  have hb' := hb n
  rw [map_sub, coeff_C_mul] at hb'
  convert norm_sub_le_of hb' key using 2
  ring
end GlobalTheory.Honda.EvenType
