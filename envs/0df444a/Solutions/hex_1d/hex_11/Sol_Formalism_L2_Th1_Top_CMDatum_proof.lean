-- Prove2me | solution 1 for Formalism.L2.Th1.Top.CMDatum_proof
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:41:22.703455+00:00
-- url     : https://prove2.me/submissions/f798f315-f28e-4b94-b253-8410f3575416

import Definitions.hex_1f.hex_4e.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_GoodModelAll
import Definitions.hex_8e.hex_9d.Def_Formalism_LocalToGlobal_TorsionIntegrality_GaussSumParity_KummerThetaLogarithms_SecondLogDerivativeUnique
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_70.hex_f0.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalD
import Definitions.hex_13.hex_57.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_NormLeOneOfQuad
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_f2.hex_62.Thm_Formalism_L2_Th1_A_IsDer_map_neg
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_bd.hex_87.Thm_Formalism_L2_Th1_A_IsDer_neg
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_0e.hex_7c.Thm_Formalism_L2_Th1_A_shortInv
import Theorems.hex_08.hex_b4.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_cdata
import Theorems.hex_ed.hex_64.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_endoCurve_of_endoZ
import Theorems.hex_b1.hex_da.Thm_Formalism_L2_Th1_D_CurveNormEndomorphisms_isEndoZ_map
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_7e.hex_f3.Thm_Formalism_L2_Th1_E_AnaSys_px_ptOf
import Theorems.hex_da.hex_14.Thm_Formalism_L2_Th1_E_AnaSys_wpBridge
import Theorems.hex_24.hex_ff.Thm_Formalism_L2_Th1_E_ScaledModelNorms_px_ptOf
import Theorems.hex_ab.hex_d4.Thm_Formalism_L2_Th1_E_ScaledModelNorms_py_ptOf
import Theorems.hex_2f.hex_40.Thm_Formalism_L2_Th1_E_ptOfInt
import Theorems.hex_a1.hex_dc.Thm_Formalism_L2_Th1_E_wpBridge
import Theorems.hex_d4.hex_5e.Thm_Formalism_L2_Th1_F_EndoZ_T_neg
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.Top
open Formalism.L2.Th1.CM (HasCMBy omegaK)
open Formalism.L2.Th1.E (IntCurve curveL)
open Formalism.L2.Th1.A (logSer expSer wpReg shortW)
open Formalism.L2.Th1.D (normInt)
open Formalism.G (unitBall)
namespace Formalism.L2.Th1.Top
theorem _root_.solution : CMDatum := by
  intro dK L hmod hCM p _ ι hW m n hN
  have hN0 : normInt dK m n ≠ 0 := by
    intro h
    apply hN
    rw [h]
    exact dvd_zero _
  obtain ⟨S, neg, hcard, hker, hnegP, hE, hprod, hs2C⟩ :=
    Formalism.L2.Th1.D.CurveNormEndomorphisms.cdata L hmod hCM m n hN0
  have hpN : ¬ p ∣ (S.card + 1) := by
    intro h
    apply hN
    rw [← hcard]
    exact_mod_cast h
  have hΔ : (curveL p L ι).Δ ≠ 0 := by
    intro h
    have := hW.2.2.2.2.2
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hb2 : (curveL p L ι).b₂ = 0 := (Formalism.L2.Th1.A.shortInv ℂ_[p] _ _).1
  refine ⟨S, neg, fun P => ι (L.weierstrassP (P : ℂ)),
    fun P => ι (L.derivWeierstrassP (P : ℂ)) / 2, ?_, ?_, ?_, ?_, ?_⟩
  · apply Formalism.L2.Th1.D.CurveNormEndomorphisms.endoCurve_of_endoZ (RingHom.id ℂ_[p]) (curveL p L ι)
      (wF := fun P : S => PowerSeries.map (ι : ℂ →+* ℂ_[p])
        (Formalism.L2.Th1.F.taylor0 (fun z => L.weierstrassP (z + (P : ℂ)))))
    · intro P
      exact (Formalism.L2.Th1.E.ScaledModelNorms.nonsing p L ι hΔ _ (hker P).2).1
    · intro P
      constructor
      · exact congrArg ι (hnegP P).1
      · simp only [WeierstrassCurve.Affine.negY, curveL, shortW]
        rw [(hnegP P).2, map_neg]
        ring
    · have h := Formalism.L2.Th1.D.CurveNormEndomorphisms.isEndoZ_map (ι : ℂ →+* ℂ_[p]) hE
      simp only [PowerSeries.map_id, RingHom.id_apply, hb2, zero_div, add_zero]
      rw [Formalism.L2.Th1.E.wpBridge]
      exact h
  · intro P
    have h := (Formalism.L2.Th1.E.ptOfInt p L ι hW (P : ℂ) (S.card + 1) (Nat.succ_pos _) hpN
      (hker P).1 (hker P).2).1
    rwa [Formalism.L2.Th1.E.ScaledModelNorms.px_ptOf p L ι hΔ _ (hker P).2] at h
  · intro P
    have h := (Formalism.L2.Th1.E.ptOfInt p L ι hW (P : ℂ) (S.card + 1) (Nat.succ_pos _) hpN
      (hker P).1 (hker P).2).2
    rwa [Formalism.L2.Th1.E.ScaledModelNorms.py_ptOf p L ι hΔ _ (hker P).2] at h
  · rw [← map_mul, hprod, Fintype.card_coe]
    simp
  · rw [← map_sub, ← map_mul, ← map_mul, hs2C, map_sum, hb2]
    simp
end Formalism.L2.Th1.Top
