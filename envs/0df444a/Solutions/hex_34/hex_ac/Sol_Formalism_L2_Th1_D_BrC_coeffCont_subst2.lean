-- Prove2me | solution 1 for Formalism.L2.Th1.D.BrC.coeffCont_subst2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T08:42:12.486185+00:00
-- url     : https://prove2.me/submissions/267901cf-72c5-4107-a6de-9b81c4877a0d

import Definitions.hex_49.hex_60.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_BiextensionHypothesesOfLevelOne
import Definitions.hex_76.hex_8c.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_CoboundaryCommutesHomomorphism
import Definitions.hex_02.hex_8d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_StatementC
import Definitions.hex_4a.hex_3c.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_FirstLevelFromUniversal
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_ConstantCoeffVecConsPairEqZero
import Definitions.hex_5f.hex_df.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_BinomialSeriesCoefficients_Closure
import Definitions.hex_25.hex_56.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLevelOfNormHolds
import Theorems.hex_e2.hex_21.Thm_Formalism_L2_Th1_D_BrC_coeff_mul_pow_zero
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_2f.hex_74.Thm_Formalism_FG_InjVAux_Good_pow
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_33.hex_3e.Thm_Formalism_G_LogP_hb0
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_7e.hex_89.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_pow
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_56.hex_2d.Thm_Formalism_LT_CoeffP_Bd_pow
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b8.hex_3d.Thm_Formalism_LT_LTL_Cong_pow
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_11.hex_66.Thm_Formalism_LT_LTL_Near_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.D
open Formalism.DworkPowerSeriesWeights (Integral mvExp)
open Formalism.InvariantFactorPaths.G7 (lgF at1 Simeq DivAB d1 swap2 in3 cob UnrOK IsLawOfLog)
open Formalism.L2.Th1.D.BrC
variable {K : Type} [Field K]
namespace Formalism.L2.Th1.D.BrC
theorem _root_.solution [TopologicalSpace K] [IsTopologicalRing K] {T : Type} [TopologicalSpace T]
    {τ : Type} {a b : T → MvPowerSeries τ K} (ha : C.Clo.CoeffCont a) (hb : C.Clo.CoeffCont b)
    (ha0 : ∀ t, MvPowerSeries.constantCoeff (a t) = 0)
    (hb0 : ∀ t, MvPowerSeries.constantCoeff (b t) = 0) (f : MvPowerSeries (Fin 2) K) :
    C.Clo.CoeffCont fun t => MvPowerSeries.subst ![a t, b t] f := by
  intro n
  have key : ∀ t, MvPowerSeries.coeff n (MvPowerSeries.subst ![a t, b t] f) =
      ∑ d ∈ (Finset.range (n.degree + 1) ×ˢ Finset.range (n.degree + 1)).image
          (fun p : ℕ × ℕ => Finsupp.equivFunOnFinite.symm ![p.1, p.2]),
        MvPowerSeries.coeff d f • MvPowerSeries.coeff n (a t ^ d 0 * b t ^ d 1) := by
    intro t
    have hS : MvPowerSeries.HasSubst ![a t, b t] :=
      MvPowerSeries.hasSubst_of_constantCoeff_zero (fun s => by fin_cases s <;> simp [ha0, hb0])
    rw [MvPowerSeries.coeff_subst hS]
    have hp : ∀ d : Fin 2 →₀ ℕ, (d.prod fun s e => (![a t, b t] s) ^ e) = a t ^ d 0 * b t ^ d 1 := by
      intro d; rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fin.prod_univ_two]; rfl
    simp only [hp]
    apply finsum_eq_sum_of_support_subset
    intro d hd
    rw [Function.mem_support] at hd
    rw [Finset.mem_coe]
    by_contra hne
    apply hd
    have hlt : n.degree < d 0 ∨ n.degree < d 1 := by
      by_contra h'
      push_neg at h'
      exact hne (Finset.mem_image.2 ⟨(d 0, d 1), Finset.mem_product.2
        ⟨Finset.mem_range.2 (Nat.lt_succ_of_le h'.1), Finset.mem_range.2 (Nat.lt_succ_of_le h'.2)⟩,
        by ext i; fin_cases i <;> rfl⟩)
    rw [coeff_mul_pow_zero (ha0 t) (hb0 t) hlt, smul_zero]
  rw [show (fun t => MvPowerSeries.coeff n (MvPowerSeries.subst ![a t, b t] f)) = _ from funext key]
  refine continuous_finset_sum _ fun d _ => ?_
  exact (((ha.pow (d 0)).mul (hb.pow (d 1))) n).const_smul (MvPowerSeries.coeff d f)
end Formalism.L2.Th1.D.BrC
