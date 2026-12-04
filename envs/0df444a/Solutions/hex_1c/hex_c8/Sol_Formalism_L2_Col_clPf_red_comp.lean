-- Prove2me | solution 1 for Formalism.L2.Col.clPf_red_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:14:43.704653+00:00
-- url     : https://prove2.me/submissions/ee48fbd9-aacb-4c18-965b-645362b9e859

import Definitions.hex_59.hex_c5.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiA
import Definitions.hex_5d.hex_8d.Def_Formalism_LocalToGlobal_Columns_OcbTIntOfStab
import Definitions.hex_b1.hex_ff.Def_Formalism_LocalToGlobal_Columns_FirstUnfoldingEqZeroOfNotIntegral
import Definitions.hex_e2.hex_ce.Def_Formalism_LocalToGlobal_Columns_ChainLawPhiPf
import Theorems.hex_d1.hex_2d.Thm_Formalism_L2_Col_clPf_entB_compL
import Theorems.hex_e2.hex_a0.Thm_Formalism_L2_Col_clPf_entB_compR
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_24.hex_b8.Thm_Formalism_L2_Col_ciIntAt_sum
import Theorems.hex_0a.hex_52.Thm_Formalism_L2_Col_frameEntry_integral_of_stabilizer
import Theorems.hex_4d.hex_0b.Thm_Formalism_L2_Col_redP_sum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_fe.hex_f2.Thm_Formalism_L2_Th1_A_CubeR_mem_range
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
variable {E K : Type} [Field E] [NumberField E] [StarRing E] [Field K] {P : HeightOneSpectrum (𝓞 E)} {q : ℕ}
namespace Formalism.L2.Col
theorem _root_.solution (hq0 : (q : E) ≠ 0) {k₀ n' c' n c : ℕ} (hk : k₀ ≤ n) (hk' : k₀ ≤ n')
    {γ : Sp E (n + c) ≃ₗ[E] Sp E (n + c)} (hγ : γ ∈ stabL E (n + c) (LocE.lamY P q n c fun i => i + 1))
    {κ : Sp E (n' + c') ≃ₗ[E] Sp E (n' + c')} (hκ : κ ∈ stabL E (n' + c') (LocE.lamY P q n' c' fun i => i + 1))
    {x : HomE E (n' + c') (n + c)}
    (hx : ∀ p p', p < n + c → p' < n' + c' → IntAt P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x p p'))
    {p p' : ℕ} (hp : p < n + c) (hp' : p' < n' + c') :
    IntAt P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap) p p') ∧
      clPfRed P q k₀ c' n' c n (γ.toLinearMap ∘ₗ x ∘ₗ κ.toLinearMap) p p' =
        clPfMul (n + c) (clPfRed P q k₀ c n c n γ.toLinearMap) (clPfMul (n' + c') (clPfRed P q k₀ c' n' c n x)
          (clPfRed P q k₀ c' n' c' n' κ.toLinearMap)) p p' := by
  have hG : ∀ u, u < n + c → IntAt P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) γ.toLinearMap p u) :=
    fun u hu => frameEntry_integral_of_stabilizer hq0 hk hp hu hγ
  have hK : ∀ u v, u < n' + c' → v < n' + c' → IntAt P (LocE.entB q k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) κ.toLinearMap u v) :=
    fun u v hu hv => frameEntry_integral_of_stabilizer hq0 hk' hu hv hκ
  have hin : ∀ u, u < n + c → IntAt P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (x ∘ₗ κ.toLinearMap) u p') ∧
      redP P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (x ∘ₗ κ.toLinearMap) u p') =
        clPfMul (n' + c') (clPfRed P q k₀ c' n' c n x) (clPfRed P q k₀ c' n' c' n' κ.toLinearMap) u p' := by
    intro u hu
    rw [clPf_entB_compR hq0 hk hk' x κ.toLinearMap hu hp']
    have hI : ∀ v ∈ Finset.range (n' + c'), IntAt P (LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) x u v *
        LocE.entB q k₀ c' n' c' n' (fun i => i + 1) (fun i => i + 1) κ.toLinearMap v p') :=
      fun v hv => (hx u v hu (Finset.mem_range.1 hv)).mul (hK v p' (Finset.mem_range.1 hv) hp')
    refine ⟨ciIntAt_sum _ _ hI, ?_⟩
    rw [redP_sum _ _ hI]
    refine Finset.sum_congr rfl fun v hv => ?_
    exact reduction_mul (hx u v hu (Finset.mem_range.1 hv)) (hK v p' (Finset.mem_range.1 hv) hp')
  rw [clPf_entB_compL hq0 hk hk' γ.toLinearMap (x ∘ₗ κ.toLinearMap) hp hp']
  have hI : ∀ u ∈ Finset.range (n + c), IntAt P (LocE.entB q k₀ c n c n (fun i => i + 1) (fun i => i + 1) γ.toLinearMap p u *
      LocE.entB q k₀ c' n' c n (fun i => i + 1) (fun i => i + 1) (x ∘ₗ κ.toLinearMap) u p') :=
    fun u hu => (hG u (Finset.mem_range.1 hu)).mul (hin u (Finset.mem_range.1 hu)).1
  refine ⟨ciIntAt_sum _ _ hI, ?_⟩
  unfold clPfRed
  rw [clPf_entB_compL hq0 hk hk' γ.toLinearMap (x ∘ₗ κ.toLinearMap) hp hp', redP_sum _ _ hI]
  unfold clPfMul
  refine Finset.sum_congr rfl fun u hu => ?_
  rw [reduction_mul (hG u (Finset.mem_range.1 hu)) (hin u (Finset.mem_range.1 hu)).1, (hin u (Finset.mem_range.1 hu)).2]
  rfl
end Formalism.L2.Col
