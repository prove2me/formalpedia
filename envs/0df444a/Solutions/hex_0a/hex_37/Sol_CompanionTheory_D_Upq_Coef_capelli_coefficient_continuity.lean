-- Prove2me | solution 1 for CompanionTheory.D.Upq.Coef.capelli_coefficient_continuity
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:02:42.650799+00:00
-- url     : https://prove2.me/submissions/c25cbe9d-21eb-46a3-8213-66832aa4ee67

import Mathlib
import Definitions.hex_e0.hex_21.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundOfCompact
import Definitions.hex_47.hex_f9.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AdmissibleSmoothVectors_AdmissibleOfIwasawa
import Definitions.hex_b1.hex_02.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_CoefGen
import Definitions.hex_42.hex_16.Def_CompanionTheory_HarishChandraModules_BesselParameterIntegrals_UniformCoefficientBounds_FromDS
import Theorems.hex_e4.hex_88.Thm_CompanionTheory_D_Upq_Coef_thrStar_le
import Theorems.hex_d7.hex_78.Thm_CompanionTheory_D_Upq_Coef_coef_eq_cf
import Theorems.hex_29.hex_7f.Thm_CompanionTheory_D_Upq_Coef_inCC_cf_of_dec
import Theorems.hex_e7.hex_0d.Thm_Formalism_FourierDecayAlt_P_CutBP_Jmu_lowest_unit_vector_is_K_finite
import Theorems.hex_0b.hex_f6.Thm_Formalism_FourierDecayAlt_Q_QRR_lam
import Theorems.hex_68.hex_b8.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_decSm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Set
open scoped InnerProductSpace
noncomputable section
open CompanionTheory CompanionTheory.D CompanionTheory.D.Upq CompanionTheory.D.Upq.Coef
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.ThreeDimData Formalism.FourierDecayAlt.P.CutBP.Jmu Formalism.FourierDecayAlt.P.CutBP.Jmu.NDG ReciprocityTheory.ChartRestriction.DS
namespace CompanionTheory.D.Upq.Coef
theorem _root_.solution : CoefCC := by
  intro hK k r Wp Wq _ _ _ _ _ _ Bs ε lam h u u' νq νq' A hG
  have hn : (1 : ℝ) ≤ ((2 * r + k + 1 : ℕ) : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast by omega)
  have hh := hG.1.2.2.2.1.2.1
  have ht := thrStar_le (n := 2 * r + k + 1) (by omega) ε
  have hm : thrStar ε + (64 * (2 * r + k + 1) ^ 3 : ℕ) < h := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    linarith
  obtain ⟨C, Ws, -, hC⟩ := DecInf.decSm hG.1.1 hG.1.2.2.1 _ hm (σ := A.σ) hG.1.2.1
  rw [coef_eq_cf]
  exact inCC_cf_of_dec hK hG.1.1 hG.1.2.1 (lowest_unit_vector_is_K_finite hG) _ (fun a ha b hb => ⟨_, fun g hg =>
    (congrArg (· * _) (Real.rpow_natCast _ _)).trans_le (hC b hb a ha g hg)⟩) 5
end CompanionTheory.D.Upq.Coef
